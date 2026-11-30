-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_budget_two_cubes_chart_2
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T10:47:41.680401+00:00
-- url     : https://prove2.me/submissions/cc2a343d-201e-45e4-9e1b-ed2e38c65162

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
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaCentralCornerChart2

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

def center : Fin 3 → ℚ := ![(1148635/4194304:ℚ), (34357/262144:ℚ), (-382583/4194304:ℚ)]

private def form : CornerChart := cornerChartOf 2 center

private def profiles : List CornerProfile := [
  cornerProfileOf 2 ![(7/20:ℚ), (27/80:ℚ), (3/16:ℚ), (1/8:ℚ)] ![(292143257/1000000000:ℚ), (44136353/125000000:ℚ), (354765919/1000000000:ℚ)],
  cornerProfileOf 2 ![(7/20:ℚ), (21/80:ℚ), (21/80:ℚ), (1/8:ℚ)] ![(327922867/1000000000:ℚ), (327922867/1000000000:ℚ), (172077133/500000000:ℚ)],
  cornerProfileOf 2 ![(7/20:ℚ), (21/80:ℚ), (3/16:ℚ), (1/5:ℚ)] ![(320111897/1000000000:ℚ), (335847377/1000000000:ℚ), (172020363/500000000:ℚ)],
  cornerProfileOf 2 ![(11/40:ℚ), (27/80:ℚ), (21/80:ℚ), (1/8:ℚ)] ![(163156769/500000000:ℚ), (170565973/500000000:ℚ), (83138629/250000000:ℚ)],
  cornerProfileOf 2 ![(11/40:ℚ), (27/80:ℚ), (3/16:ℚ), (1/5:ℚ)] ![(39578947/125000000:ℚ), (346081941/1000000000:ℚ), (337286483/1000000000:ℚ)],
  cornerProfileOf 2 ![(11/40:ℚ), (21/80:ℚ), (21/80:ℚ), (1/5:ℚ)] ![(335014151/1000000000:ℚ), (66343351/200000000:ℚ), (166634547/500000000:ℚ)]
]

private theorem hp : profiles.Forall (fun p => p.Nonneg) := by decide +kernel

private theorem qloPos : 0 < qLo := by norm_num [qLo]

private theorem qhiTwo : qHi < 2 := by norm_num [qHi]

private theorem qBounds : (qLo:ℝ) ≤ criticalQ ∧ criticalQ ≤ (qHi:ℝ) :=
  criticalQ_tight_rational_bounds

private theorem qOne : 1 < criticalQ :=
  (show (1:ℝ) < (qLo:ℝ) by norm_num [qLo]).trans_le qBounds.1

private theorem qTwo : criticalQ ≤ 2 :=
  qBounds.2.trans (by norm_num [qHi])

private def box_root : RayRectangle := RayRectangle.root

private def box_0 : RayRectangle := box_root.half true false

private def box_00 : RayRectangle := box_0.half false false

private def box_000 : RayRectangle := box_00.half false false

private def box_0000 : RayRectangle := box_000.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (1056687/4194304:ℚ) (1124764214187,1124764214207) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (7331921/4194304:ℚ) (24235117618945,24235117619092) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw1,pw2]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (145539/4194304:ℚ) (48580403297,48580403301) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (2242691/4194304:ℚ) (3707351888346,3707351888374) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (6145917/4194304:ℚ) (18322626723972,18322626724050) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw4,pw6]⟩

private def pw7 := cornerPower qLo qHi (1181079/16777216:ℚ) (149081691853,149081691860) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (9569687/16777216:ℚ) (4107248838331,4107248838359) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (23984745/16777216:ℚ) (17620177811544,17620177811614) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw7,pw8,pw9]⟩

private def pw10 := cornerPower qLo qHi (2463513/16777216:ℚ) (478040463253,478040463266) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (5925095/16777216:ℚ) (1921135488096,1921135488121) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (19240729/16777216:ℚ) (12425327578453,12425327578474) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw11,pw12]⟩

private def pw13 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw14 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap0Cap : ℚ := cornerSeparatedError qHi (-1:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentGapBound criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0000 : CornerCheck form profiles criticalQ box_0000 :=
  cornerCheck_leaf box_0000 qloPos qBounds.1 qBounds.2 qOne.le
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_0001 : RayRectangle := box_000.half true true

private def pw15 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw16 := cornerPower qLo qHi (765609/4194304:ℚ) (674936465448,674936465463) (by decide +kernel)

private def pw17 := cornerPower qLo qHi (3428695/4194304:ℚ) (7265517736686,7265517736705) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (4959913/4194304:ℚ) (13043907304023,13043907304049) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw16,pw17,pw16,pw18]⟩

private def pw19 := cornerPower qLo qHi (6108105/16777216:ℚ) (2016031034345,2016031034369) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (10669111/16777216:ℚ) (4879884995414,4879884995440) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (2280503/16777216:ℚ) (422989943339,422989943351) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (14496713/16777216:ℚ) (7932928989591,7932928989607) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw19,pw20,pw21,pw22]⟩

private def gap1Cap : ℚ := pw13.cert.values.hi

private theorem gap1 : MomentGapBound criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentGapBound_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0001 : CornerCheck form profiles criticalQ box_0001 :=
  cornerCheck_leaf box_0001 qloPos qBounds.1 qBounds.2 qOne.le
    pt1 pt4 pt3 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private theorem check_000 : CornerCheck form profiles criticalQ box_000 :=
  cornerCheck_split box_000 true check_0000 check_0001

private def box_001 : RayRectangle := box_00.half false true

private def box_0010 : RayRectangle := box_001.half true false

private def pw23 := cornerPower qLo qHi (932295/8388608:ℚ) (307418044214,307418044224) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (7456313/8388608:ℚ) (8296676823531,8296676823544) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (9320903/8388608:ℚ) (11817910685225,11817910685241) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw23,pw23,pw24,pw25]⟩

private def pw26 := cornerPower qLo qHi (2754591/8388608:ℚ) (1711828236641,1711828236664) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (1439713/8388608:ℚ) (612135481593,612135481608) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (5634017/8388608:ℚ) (5321140953812,5321140953837) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (6948895/8388608:ℚ) (7419780152244,7419780152262) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw26,pw27,pw28,pw29]⟩

private theorem check_0010 : CornerCheck form profiles criticalQ box_0010 :=
  cornerCheck_leaf box_0010 qloPos qBounds.1 qBounds.2 qOne.le
    pt2 pt3 pt6 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def box_001100 : RayRectangle := box_00110.half true false

private def pw30 := cornerPower qLo qHi (4285809/16777216:ℚ) (1149775891459,1149775891479) (by decide +kernel)

private def pw31 := cornerPower qLo qHi (8297103/16777216:ℚ) (3275886943249,3275886943277) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (4102799/16777216:ℚ) (1072936656244,1072936656264) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (16868721/16777216:ℚ) (10086583601588,10086583601591) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw30,pw31,pw32,pw33]⟩

private def pw34 := cornerPower qLo qHi (7972695/33554432:ℚ) (1025071100821,1025071100840) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (8804521/33554432:ℚ) (1199683811072,1199683811092) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (17193129/33554432:ℚ) (3465252314839,3465252314866) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (33138519/33554432:ℚ) (9804254611081,9804254611085) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw34,pw35,pw36,pw37]⟩

private def pw38 := cornerPower qLo qHi (11617287/33554432:ℚ) (1861635596622,1861635596646) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (13548537/33554432:ℚ) (2375476004793,2375476004819) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (28394503/33554432:ℚ) (7674771627538,7674771627555) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw38,pw39,pw39,pw40]⟩

private def pw41 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw42 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap2Cap : ℚ := cornerSeparatedError qHi (-1/2:ℚ) (-1/4:ℚ) pw42.cert.values.hi

private theorem gap2 : MomentGapBound criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentGapBound_rational_separated pw42 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_001100 : CornerCheck form profiles criticalQ box_001100 :=
  cornerCheck_leaf box_001100 qloPos qBounds.1 qBounds.2 qOne.le
    pt3 pt8 pt9 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_001101 : RayRectangle := box_00110.half true true

private def pw43 := cornerPower qLo qHi (15261879/33554432:ℚ) (2868916719286,2868916719313) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (18292553/33554432:ℚ) (3822971869300,3822971869328) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (9903945/33554432:ℚ) (1445647211305,1445647211326) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (23650487/33554432:ℚ) (5744188163511,5744188163535) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw13,pw15,![pw43,pw44,pw45,pw46]⟩

private def gap3Cap : ℚ := pw41.cert.values.hi

private theorem gap3 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentGapBound_rational_uniform pw41 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_001101 : CornerCheck form profiles criticalQ box_001101 :=
  cornerCheck_leaf box_001101 qloPos qBounds.1 qBounds.2 qOne.le
    pt8 pt5 pt10 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private theorem check_00110 : CornerCheck form profiles criticalQ box_00110 :=
  cornerCheck_split box_00110 true check_001100 check_001101

private def box_00111 : RayRectangle := box_0011.half false true

private def box_001110 : RayRectangle := box_00111.half true false

private def pw47 := cornerPower qLo qHi (3665739/8388608:ℚ) (2692532977116,2692532977142) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (2625717/8388608:ℚ) (1586639898564,1586639898587) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (4722869/8388608:ℚ) (4023251800681,4023251800709) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (5762891/8388608:ℚ) (5515344757011,5515344757036) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw15,pw13,![pw47,pw48,pw49,pw50]⟩

private theorem check_001110 : CornerCheck form profiles criticalQ box_001110 :=
  cornerCheck_leaf box_001110 qloPos qBounds.1 qBounds.2 qOne.le
    pt9 pt10 pt7 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_001111 : RayRectangle := box_00111.half true true

private def box_0011110 : RayRectangle := box_001111.half false false

private def box_00111100 : RayRectangle := box_0011110.half true false

private def pw51 := cornerPower qLo qHi (13439583/33554432:ℚ) (2345269770720,2345269770746) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (15920545/33554432:ℚ) (3067622283352,3067622283379) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (11726241/33554432:ℚ) (1889384144343,1889384144367) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (26022495/33554432:ℚ) (6683725755956,6683725755977) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw13,pw41,![pw51,pw52,pw53,pw54]⟩

private def pw55 := cornerPower qLo qHi (26280243/67108864:ℚ) (2262985172874,2262985172900) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (24051405/67108864:ℚ) (1966428705692,1966428705716) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (32440013/67108864:ℚ) (3159578378362,3159578378389) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (51446067/67108864:ℚ) (6562229439634,6562229439655) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw41,pw13,![pw55,pw56,pw57,pw58]⟩

private def pw59 := cornerPower qLo qHi (29924835/67108864:ℚ) (2780208572876,2780208572903) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (28795421/67108864:ℚ) (2615744365508,2615744365535) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (46702051/67108864:ℚ) (5629337271972,5629337271997) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw41,pw41,![pw59,pw60,pw60,pw61]⟩

private def pw62 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw63 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap4Cap : ℚ := cornerSeparatedError qHi (-1/4:ℚ) (-1/8:ℚ) pw63.cert.values.hi

private theorem gap4 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentGapBound_rational_separated pw63 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_00111100 : CornerCheck form profiles criticalQ box_00111100 :=
  cornerCheck_leaf box_00111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt10 pt13 pt14 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_00111101 : RayRectangle := box_0011110.half true true

private def pw64 := cornerPower qLo qHi (33569427/67108864:ℚ) (3335694632818,3335694632846) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (33539437/67108864:ℚ) (3330972651033,3330972651061) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (25150829/67108864:ℚ) (2110791149381,2110791149406) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (41958035/67108864:ℚ) (4750327210002,4750327210028) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw41,pw15,![pw64,pw65,pw66,pw67]⟩

private def gap5Cap : ℚ := pw62.cert.values.hi

private theorem gap5 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentGapBound_rational_uniform pw62 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_00111101 : CornerCheck form profiles criticalQ box_00111101 :=
  cornerCheck_leaf box_00111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt13 pt11 pt15 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private theorem check_0011110 : CornerCheck form profiles criticalQ box_0011110 :=
  cornerCheck_split box_0011110 true check_00111100 check_00111101

private def box_0011111 : RayRectangle := box_001111.half false true

private def box_00111110 : RayRectangle := box_0011111.half true false

private def pw68 := cornerPower qLo qHi (4121313/8388608:ℚ) (3241861873032,3241861873059) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (3218719/8388608:ℚ) (2191012039046,2191012039072) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (4267295/8388608:ℚ) (3425740740117,3425740740145) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (5169889/8388608:ℚ) (4643304045214,4643304045241) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw15,pw41,![pw68,pw69,pw70,pw71]⟩

private theorem check_00111110 : CornerCheck form profiles criticalQ box_00111110 :=
  cornerCheck_leaf box_00111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt14 pt15 pt12 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_00111111 : RayRectangle := box_0011111.half true true

private def box_001111110 : RayRectangle := box_00111111.half false false

private def pw72 := cornerPower qLo qHi (62895339/134217728:ℚ) (3007765286473,3007765286500) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (54545173/134217728:ℚ) (2399908990001,2399908990027) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (62933781/134217728:ℚ) (3010679544961,3010679544988) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (88061163/134217728:ℚ) (5127568837403,5127568837429) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw62,pw41,![pw72,pw73,pw74,pw75]⟩

private def pw76 := cornerPower qLo qHi (70184523/134217728:ℚ) (3578692952891,3578692952919) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (64033205/134217728:ℚ) (3094465841025,3094465841052) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (55644597/134217728:ℚ) (2477029233313,2477029233339) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (78573131/134217728:ℚ) (4279957333204,4279957333231) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw62,pw15,![pw76,pw77,pw78,pw79]⟩

private def pw80 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw81 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap6Cap : ℚ := cornerSeparatedError qHi (-1/8:ℚ) (-1/16:ℚ) pw81.cert.values.hi

private theorem gap6 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentGapBound_rational_separated pw81 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_001111110 : CornerCheck form profiles criticalQ box_001111110 :=
  cornerCheck_leaf box_001111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt15 pt16 pt18 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_001111111 : RayRectangle := box_00111111.half false true

private def box_0011111110 : RayRectangle := box_001111111.half true false

private def pw82 := cornerPower qLo qHi (66539931/134217728:ℚ) (3288654739457,3288654739485) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (59289189/134217728:ℚ) (2739055452066,2739055452092) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (83317147/134217728:ℚ) (4696703119342,4696703119369) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw62,pw62,![pw82,pw83,pw83,pw84]⟩

private def pw85 := cornerPower qLo qHi (1087275/2097152:ℚ) (3530410817483,3530410817511) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (878805/2097152:ℚ) (2519419010983,2519419011010) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (1009877/2097152:ℚ) (3140465580539,3140465580566) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (1218347/2097152:ℚ) (4228365017155,4228365017183) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw15,pw62,![pw85,pw86,pw87,pw88]⟩

private def gap7Cap : ℚ := pw80.cert.values.hi

private theorem gap7 : MomentGapBound criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentGapBound_rational_uniform pw80 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0011111110 : CornerCheck form profiles criticalQ box_0011111110 :=
  cornerCheck_leaf box_0011111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt18 pt20 pt17 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_0011111111 : RayRectangle := box_001111111.half true true

private def box_00111111110 : RayRectangle := box_0011111111.half false false

private def pw89 := cornerPower qLo qHi (136125531/268435456:ℚ) (3408741721080,3408741721108) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (115532709/268435456:ℚ) (2628390438705,2628390438731) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (123921317/268435456:ℚ) (2937229104699,2937229104726) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (161291355/268435456:ℚ) (4460265043306,4460265043333) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw80,pw62,![pw89,pw90,pw91,pw92]⟩

private def pw93 := cornerPower qLo qHi (143414715/268435456:ℚ) (3702542382021,3702542382049) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (125020741/268435456:ℚ) (2978638616875,2978638616902) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (116632133/268435456:ℚ) (2668143871143,2668143871170) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (151803323/268435456:ℚ) (4051621826272,4051621826299) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw80,pw15,![pw93,pw94,pw95,pw96]⟩

private def pw97 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def pw98 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap8Cap : ℚ := cornerSeparatedError qHi (-1/16:ℚ) (-1/32:ℚ) pw98.cert.values.hi

private theorem gap8 : MomentGapBound criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentGapBound_rational_separated pw98 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_00111111110 : CornerCheck form profiles criticalQ box_00111111110 :=
  cornerCheck_leaf box_00111111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt20 pt19 pt22 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private def box_00111111111 : RayRectangle := box_0011111111.half false true

private def box_001111111110 : RayRectangle := box_00111111111.half true false

private def pw99 := cornerPower qLo qHi (139770123/268435456:ℚ) (3554521629163,3554521629190) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (120276725/268435456:ℚ) (2801493981069,2801493981096) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (156547339/268435456:ℚ) (4254132309690,4254132309717) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw80,pw80,![pw99,pw100,pw100,pw101]⟩

private def pw102 := cornerPower qLo qHi (8925987/16777216:ℚ) (3678064986414,3678064986442) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (7326941/16777216:ℚ) (2689892522874,2689892522901) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (7851229/16777216:ℚ) (3001286802551,3001286802578) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (9450275/16777216:ℚ) (4026315104650,4026315104677) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw15,pw80,![pw102,pw103,pw104,pw105]⟩

private def gap9Cap : ℚ := pw97.cert.values.hi

private theorem gap9 : MomentGapBound criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentGapBound_rational_uniform pw97 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_001111111110 : CornerCheck form profiles criticalQ box_001111111110 :=
  cornerCheck_leaf box_001111111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt22 pt24 pt21 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap8Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private def box_001111111111 : RayRectangle := box_00111111111.half true true

private def pw106 := cornerPower qLo qHi (4576887/8388608:ℚ) (3827940038094,3827940038121) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (3811721/8388608:ℚ) (2864450391836,2864450391863) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw106,pw107,pw107,pw106]⟩

private theorem check_001111111111 : CornerCheck form profiles criticalQ box_001111111111 :=
  cornerCheck_leaf box_001111111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt24 pt23 pt25 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private theorem check_00111111111 : CornerCheck form profiles criticalQ box_00111111111 :=
  cornerCheck_split box_00111111111 true check_001111111110 check_001111111111

private theorem check_0011111111 : CornerCheck form profiles criticalQ box_0011111111 :=
  cornerCheck_split box_0011111111 false check_00111111110 check_00111111111

private theorem check_001111111 : CornerCheck form profiles criticalQ box_001111111 :=
  cornerCheck_split box_001111111 true check_0011111110 check_0011111111

private theorem check_00111111 : CornerCheck form profiles criticalQ box_00111111 :=
  cornerCheck_split box_00111111 false check_001111110 check_001111111

private theorem check_0011111 : CornerCheck form profiles criticalQ box_0011111 :=
  cornerCheck_split box_0011111 true check_00111110 check_00111111

private theorem check_001111 : CornerCheck form profiles criticalQ box_001111 :=
  cornerCheck_split box_001111 false check_0011110 check_0011111

private theorem check_00111 : CornerCheck form profiles criticalQ box_00111 :=
  cornerCheck_split box_00111 true check_001110 check_001111

private theorem check_0011 : CornerCheck form profiles criticalQ box_0011 :=
  cornerCheck_split box_0011 false check_00110 check_00111

private theorem check_001 : CornerCheck form profiles criticalQ box_001 :=
  cornerCheck_split box_001 true check_0010 check_0011

private theorem check_00 : CornerCheck form profiles criticalQ box_00 :=
  cornerCheck_split box_00 false check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half false false

private def box_0100 : RayRectangle := box_010.half true false

private def pw108 := cornerPower qLo qHi (4910259/16777216:ℚ) (1426393823672,1426393823694) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (20255565/16777216:ℚ) (13479963302712,13479963302742) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (13298867/16777216:ℚ) (6919408289744,6919408289765) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw108,pw108,pw109,pw110]⟩

private def pw111 := cornerPower qLo qHi (8554851/16777216:ℚ) (3438639651091,3438639651119) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (166243/16777216:ℚ) (6664573317,6664573321) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (16610973/16777216:ℚ) (9843404150633,9843404150637) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw111,pw112,pw113,pw111]⟩

private def gap10Cap : ℚ := pw13.cert.values.hi

private theorem gap10 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentGapBound_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0100 : CornerCheck form profiles criticalQ box_0100 :=
  cornerCheck_leaf box_0100 qloPos qBounds.1 qBounds.2 qOne.le
    pt6 pt7 pt27 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_0101 : RayRectangle := box_010.half true true

private def box_01010 : RayRectangle := box_0101.half false false

private def box_010100 : RayRectangle := box_01010.half true false

private def pw114 := cornerPower qLo qHi (14064033/33554432:ℚ) (2520314498105,2520314498131) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (2713183/33554432:ℚ) (185691376015,185691376023) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (27879007/33554432:ℚ) (7455108379277,7455108379295) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (22452641/33554432:ℚ) (5289953385767,5289953385792) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw114,pw115,pw116,pw117]⟩

private def pw118 := cornerPower qLo qHi (17708625/33554432:ℚ) (3631364167583,3631364167611) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (7457199/33554432:ℚ) (922026602624,922026602642) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (24234415/33554432:ℚ) (5970590671092,5970590671116) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw118,pw119,pw120,pw118]⟩

private def gap11Cap : ℚ := pw41.cert.values.hi

private theorem gap11 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentGapBound_rational_uniform pw41 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_010100 : CornerCheck form profiles criticalQ box_010100 :=
  cornerCheck_leaf box_010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt7 pt12 pt29 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_010101 : RayRectangle := box_01010.half true true

private def box_0101010 : RayRectangle := box_010101.half false false

private def box_01010100 : RayRectangle := box_0101010.half true false

private def pw121 := cornerPower qLo qHi (32371581/67108864:ℚ) (3149020948062,3149020948090) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (17960067/67108864:ℚ) (1237808471437,1237808471457) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (43125891/67108864:ℚ) (4961590739695,4961590739721) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (40760189/67108864:ℚ) (4537183652610,4537183652637) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw41,pw13,![pw121,pw122,pw123,pw124]⟩

private def pw125 := cornerPower qLo qHi (36016173/67108864:ℚ) (3729174042837,3729174042865) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (22704083/67108864:ℚ) (1794718396284,1794718396308) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (39481299/67108864:ℚ) (4313630485247,4313630485275) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw41,pw41,![pw125,pw126,pw127,pw125]⟩

private def gap12Cap : ℚ := pw62.cert.values.hi

private theorem gap12 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentGapBound_rational_uniform pw62 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_01010100 : CornerCheck form profiles criticalQ box_01010100 :=
  cornerCheck_leaf box_01010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt12 pt17 pt31 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_01010101 : RayRectangle := box_0101010.half true true

private def box_010101010 : RayRectangle := box_01010101.half false false

private def box_0101010100 : RayRectangle := box_010101010.half true false

private def pw128 := cornerPower qLo qHi (68986677/134217728:ℚ) (3482371162714,3482371162741) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (48453835/134217728:ℚ) (1989221092938,1989221092962) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (73619659/134217728:ℚ) (3860257641591,3860257641619) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (77375285/134217728:ℚ) (4177003993197,4177003993224) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw62,pw41,![pw128,pw129,pw130,pw131]⟩

private def pw132 := cornerPower qLo qHi (72631269/134217728:ℚ) (3778437936704,3778437936731) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (53197851/134217728:ℚ) (2306633195178,2306633195204) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (69975067/134217728:ℚ) (3561780154278,3561780154306) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw62,pw62,![pw132,pw133,pw134,pw132]⟩

private def gap13Cap : ℚ := pw80.cert.values.hi

private theorem gap13 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentGapBound_rational_uniform pw80 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0101010100 : CornerCheck form profiles criticalQ box_0101010100 :=
  cornerCheck_leaf box_0101010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt17 pt21 pt33 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_0101010101 : RayRectangle := box_010101010.half true true

private def box_01010101010 : RayRectangle := box_0101010101.half false false

private def box_010101010100 : RayRectangle := box_01010101010.half true false

private def pw135 := cornerPower qLo qHi (142216869/268435456:ℚ) (3653647563881,3653647563909) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (109441371/268435456:ℚ) (2412160055079,2412160055105) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (134607195/268435456:ℚ) (3348676916961,3348676916988) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (150605477/268435456:ℚ) (4001066952085,4001066952113) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw80,pw62,![pw135,pw136,pw137,pw138]⟩

private def pw139 := cornerPower qLo qHi (145861461/268435456:ℚ) (3803159262337,3803159262365) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (114185387/268435456:ℚ) (2579974422132,2579974422158) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (130962603/268435456:ℚ) (3206113913243,3206113913271) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw80,pw80,![pw139,pw140,pw141,pw139]⟩

private def gap14Cap : ℚ := pw97.cert.values.hi

private theorem gap14 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentGapBound_rational_uniform pw97 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_010101010100 : CornerCheck form profiles criticalQ box_010101010100 :=
  cornerCheck_leaf box_010101010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt21 pt25 pt35 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap8Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private def box_010101010101 : RayRectangle := box_01010101010.half true true

private def pw142 := cornerPower qLo qHi (149506053/268435456:ℚ) (3954872475135,3954872475163) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (118929403/268435456:ℚ) (2751918031379,2751918031406) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (127318011/268435456:ℚ) (3065853123413,3065853123440) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (141117445/268435456:ℚ) (3608981713101,3608981713129) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw80,pw15,![pw142,pw143,pw144,pw145]⟩

private theorem check_010101010101 : CornerCheck form profiles criticalQ box_010101010101 :=
  cornerCheck_leaf box_010101010101 qloPos qBounds.1 qBounds.2 qOne.le
    pt25 pt26 pt36 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private theorem check_01010101010 : CornerCheck form profiles criticalQ box_01010101010 :=
  cornerCheck_split box_01010101010 true check_010101010100 check_010101010101

private def box_01010101011 : RayRectangle := box_0101010101.half false true

private def box_010101010110 : RayRectangle := box_01010101011.half true false

private def pw146 := cornerPower qLo qHi (74453565/134217728:ℚ) (3929790931920,3929790931948) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (55569859/134217728:ℚ) (2471758173793,2471758173819) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (68152771/134217728:ℚ) (3415888995482,3415888995509) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (70259261/134217728:ℚ) (3584734925777,3584734925804) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw62,pw80,![pw146,pw147,pw148,pw149]⟩

private def gap15Cap : ℚ := cornerSeparatedError qHi (1/32:ℚ) (1/16:ℚ) pw98.cert.values.hi

private theorem gap15 : MomentGapBound criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentGapBound_rational_separated pw98 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_010101010110 : CornerCheck form profiles criticalQ box_010101010110 :=
  cornerCheck_leaf box_010101010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt35 pt36 pt34 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap8Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private def box_010101010111 : RayRectangle := box_01010101011.half true true

private def pw150 := cornerPower qLo qHi (76275861/134217728:ℚ) (4083326637183,4083326637211) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (57941867/134217728:ℚ) (2641059007796,2641059007823) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (66330475/134217728:ℚ) (3272262151317,3272262151344) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (67887253/134217728:ℚ) (3394820294036,3394820294064) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw62,pw15,![pw150,pw151,pw152,pw153]⟩

private theorem check_010101010111 : CornerCheck form profiles criticalQ box_010101010111 :=
  cornerCheck_leaf box_010101010111 qloPos qBounds.1 qBounds.2 qOne.le
    pt36 pt37 pt38 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private theorem check_01010101011 : CornerCheck form profiles criticalQ box_01010101011 :=
  cornerCheck_split box_01010101011 true check_010101010110 check_010101010111

private theorem check_0101010101 : CornerCheck form profiles criticalQ box_0101010101 :=
  cornerCheck_split box_0101010101 false check_01010101010 check_01010101011

private theorem check_010101010 : CornerCheck form profiles criticalQ box_010101010 :=
  cornerCheck_split box_010101010 true check_0101010100 check_0101010101

private def box_010101011 : RayRectangle := box_01010101.half false true

private def box_0101010110 : RayRectangle := box_010101011.half true false

private def pw154 := cornerPower qLo qHi (37838469/67108864:ℚ) (4032625540060,4032625540087) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (25076091/67108864:ℚ) (2100858258984,2100858259009) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (37659003/67108864:ℚ) (4002352764814,4002352764842) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (33644165/67108864:ℚ) (3347473009589,3347473009617) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw41,pw62,![pw154,pw155,pw156,pw157]⟩

private def gap16Cap : ℚ := cornerSeparatedError qHi (1/16:ℚ) (1/8:ℚ) pw81.cert.values.hi

private theorem gap16 : MomentGapBound criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentGapBound_rational_separated pw81 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0101010110 : CornerCheck form profiles criticalQ box_0101010110 :=
  cornerCheck_leaf box_0101010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt33 pt34 pt32 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_0101010111 : RayRectangle := box_010101011.half true true

private def pw158 := cornerPower qLo qHi (39660765/67108864:ℚ) (4344749750242,4344749750269) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (27448099/67108864:ℚ) (2424434127497,2424434127523) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (35836707/67108864:ℚ) (3699764896542,3699764896570) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (31272157/67108864:ℚ) (2981202571406,2981202571434) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw41,pw15,![pw158,pw159,pw160,pw161]⟩

private theorem check_0101010111 : CornerCheck form profiles criticalQ box_0101010111 :=
  cornerCheck_leaf box_0101010111 qloPos qBounds.1 qBounds.2 qOne.le
    pt34 pt39 pt40 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private theorem check_010101011 : CornerCheck form profiles criticalQ box_010101011 :=
  cornerCheck_split box_010101011 true check_0101010110 check_0101010111

private theorem check_01010101 : CornerCheck form profiles criticalQ box_01010101 :=
  cornerCheck_split box_01010101 false check_010101010 check_010101011

private theorem check_0101010 : CornerCheck form profiles criticalQ box_0101010 :=
  cornerCheck_split box_0101010 true check_01010100 check_01010101

private def box_0101011 : RayRectangle := box_010101.half false true

private def box_01010110 : RayRectangle := box_0101011.half true false

private def pw162 := cornerPower qLo qHi (19530921/33554432:ℚ) (4241219521262,4241219521290) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (9829207/33554432:ℚ) (1428394635295,1428394635316) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (22412119/33554432:ℚ) (5274829446994,5274829447019) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (15336617/33554432:ℚ) (2891216036735,2891216036762) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw13,pw41,![pw162,pw163,pw164,pw165]⟩

private def gap17Cap : ℚ := cornerSeparatedError qHi (1/8:ℚ) (1/4:ℚ) pw63.cert.values.hi

private theorem gap17 : MomentGapBound criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentGapBound_rational_separated pw63 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_01010110 : CornerCheck form profiles criticalQ box_01010110 :=
  cornerCheck_leaf box_01010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt31 pt32 pt30 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_01010111 : RayRectangle := box_0101011.half true true

private def pw166 := cornerPower qLo qHi (21353217/33554432:ℚ) (4885321328578,4885321328605) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (12201215/33554432:ℚ) (2012110274749,2012110274774) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (20589823/33554432:ℚ) (4611410321355,4611410321382) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (12964609/33554432:ℚ) (2215264534908,2215264534934) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw13,pw15,![pw166,pw167,pw168,pw169]⟩

private theorem check_01010111 : CornerCheck form profiles criticalQ box_01010111 :=
  cornerCheck_leaf box_01010111 qloPos qBounds.1 qBounds.2 qOne.le
    pt32 pt41 pt42 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private theorem check_0101011 : CornerCheck form profiles criticalQ box_0101011 :=
  cornerCheck_split box_0101011 true check_01010110 check_01010111

private theorem check_010101 : CornerCheck form profiles criticalQ box_010101 :=
  cornerCheck_split box_010101 false check_0101010 check_0101011

private theorem check_01010 : CornerCheck form profiles criticalQ box_01010 :=
  cornerCheck_split box_01010 true check_010100 check_010101

private def box_01011 : RayRectangle := box_0101.half false true

private def box_010110 : RayRectangle := box_01011.half true false

private def pw170 := cornerPower qLo qHi (10377147/16777216:ℚ) (4669929987003,4669929987030) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (2205765/16777216:ℚ) (401230006877,401230006888) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (14788677/16777216:ℚ) (8187644871965,8187644871979) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (6182843/16777216:ℚ) (2055268417463,2055268417488) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw170,pw171,pw172,pw173]⟩

private def gap18Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (1/2:ℚ) pw42.cert.values.hi

private theorem gap18 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentGapBound_rational_separated pw42 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_010110 : CornerCheck form profiles criticalQ box_010110 :=
  cornerCheck_leaf box_010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt29 pt30 pt28 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_010111 : RayRectangle := box_01011.half true true

private def box_0101110 : RayRectangle := box_010111.half true false

private def pw174 := cornerPower qLo qHi (11288295/16777216:ℚ) (5336313719995,5336313720020) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (3391769/16777216:ℚ) (793543306728,793543306745) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (13877529/16777216:ℚ) (7402642950791,7402642950809) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (4996839/16777216:ℚ) (1466462056999,1466462057021) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw3,pw41,![pw174,pw175,pw176,pw177]⟩

private theorem check_0101110 : CornerCheck form profiles criticalQ box_0101110 :=
  cornerCheck_leaf box_0101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt30 pt42 pt44 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_0101111 : RayRectangle := box_010111.half true true

private def box_01011110 : RayRectangle := box_0101111.half false false

private def pw178 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (42107511/67108864:ℚ) (4777177619066,4777177619092) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (16612745/67108864:ℚ) (1093896500853,1093896500872) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (50167177/67108864:ℚ) (6305561752119,6305561752142) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (25330295/67108864:ℚ) (2134713215344,2134713215370) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw178,pw41,![pw179,pw180,pw181,pw182]⟩

private def pw183 := cornerPower qLo qHi (45752103/67108864:ℚ) (5448935278745,5448935278771) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (21356761/67108864:ℚ) (1628868835844,1628868835867) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (46522585/67108864:ℚ) (5595089380899,5595089380924) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (20586279/67108864:ℚ) (1536717448799,1536717448822) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw178,pw15,![pw183,pw184,pw185,pw186]⟩

private def gap19Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (3/8:ℚ) pw42.cert.values.hi

private theorem gap19 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentGapBound_rational_separated pw42 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_01011110 : CornerCheck form profiles criticalQ box_01011110 :=
  cornerCheck_leaf box_01011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt42 pt43 pt46 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_01011111 : RayRectangle := box_0101111.half false true

private def pw187 := cornerPower qLo qHi (12199443/16777216:ℚ) (6034941402114,6034941402138) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (4577773/16777216:ℚ) (1276371530020,1276371530040) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (12966381/16777216:ℚ) (6647233356085,6647233356106) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (3810835/16777216:ℚ) (954465056976,954465056994) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw187,pw188,pw189,pw190]⟩

private def pw191 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def gap20Cap : ℚ := cornerSeparatedError qHi (3/8:ℚ) (1/2:ℚ) pw191.cert.values.hi

private theorem gap20 : MomentGapBound criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentGapBound_rational_separated pw191 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_01011111 : CornerCheck form profiles criticalQ box_01011111 :=
  cornerCheck_leaf box_01011111 qloPos qBounds.1 qBounds.2 qOne.le
    pt46 pt47 pt45 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private theorem check_0101111 : CornerCheck form profiles criticalQ box_0101111 :=
  cornerCheck_split box_0101111 false check_01011110 check_01011111

private theorem check_010111 : CornerCheck form profiles criticalQ box_010111 :=
  cornerCheck_split box_010111 true check_0101110 check_0101111

private theorem check_01011 : CornerCheck form profiles criticalQ box_01011 :=
  cornerCheck_split box_01011 true check_010110 check_010111

private theorem check_0101 : CornerCheck form profiles criticalQ box_0101 :=
  cornerCheck_split box_0101 false check_01010 check_01011

private theorem check_010 : CornerCheck form profiles criticalQ box_010 :=
  cornerCheck_split box_010 true check_0100 check_0101

private def box_011 : RayRectangle := box_01.half false true

private def box_0110 : RayRectangle := box_011.half true false

private def pw192 := cornerPower qLo qHi (994491/2097152:ℚ) (3064969123569,3064969123597) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (3199813/2097152:ℚ) (19535845051896,19535845051987) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw192,pw192,pw193,pw192]⟩

private def pw194 := cornerPower qLo qHi (1450065/2097152:ℚ) (5572136458653,5572136458678) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (401489/2097152:ℚ) (727890839726,727890839742) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (2744239/2097152:ℚ) (15314787566157,15314787566204) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw194,pw195,pw196,pw195]⟩

private def gap21Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap21 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110 : CornerCheck form profiles criticalQ box_0110 :=
  cornerCheck_leaf box_0110 qloPos qBounds.1 qBounds.2 qOne.le
    pt27 pt28 pt49 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_0111 : RayRectangle := box_011.half true true

private def box_01110 : RayRectangle := box_0111.half true false

private def pw197 := cornerPower qLo qHi (419463/524288:ℚ) (7021901971450,7021901971470) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (26247/524288:ℚ) (86850380795,86850380801) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (629113/524288:ℚ) (13349458130625,13349458130654) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw197,pw198,pw199,pw198]⟩

private theorem check_01110 : CornerCheck form profiles criticalQ box_01110 :=
  cornerCheck_leaf box_01110 qloPos qBounds.1 qBounds.2 qOne.le
    pt28 pt44 pt50 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_01111 : RayRectangle := box_0111.half true true

private def box_011110 : RayRectangle := box_01111.half false false

private def pw200 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (23799963/33554432:ℚ) (5801835653212,5801835653236) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (1365861/33554432:ℚ) (62568806154,62568806159) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (34920293/33554432:ℚ) (10652810713917,10652810713925) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (7022747/33554432:ℚ) (838350300272,838350300289) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw200,pw13,![pw201,pw202,pw203,pw204]⟩

private def pw205 := cornerPower qLo qHi (27444555/33554432:ℚ) (7271813996156,7271813996175) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (6109877/33554432:ℚ) (672319366511,672319366526) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (31275701/33554432:ℚ) (8945214218937,8945214218946) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (2278731/33554432:ℚ) (140823042820,140823042827) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw200,pw15,![pw205,pw206,pw207,pw208]⟩

private def gap22Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (3/4:ℚ) pw14.cert.values.hi

private theorem gap22 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_011110 : CornerCheck form profiles criticalQ box_011110 :=
  cornerCheck_leaf box_011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt44 pt48 pt52 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_011111 : RayRectangle := box_01111.half false true

private def pw209 := cornerPower qLo qHi (1905639/2097152:ℚ) (8591768290345,8591768290357) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (191513/2097152:ℚ) (225185184330,225185184339) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (2288665/2097152:ℚ) (11485581892360,11485581892374) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw209,pw210,pw211,pw210]⟩

private def pw212 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap23Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (1:ℚ) pw212.cert.values.hi

private theorem gap23 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentGapBound_rational_separated pw212 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_011111 : CornerCheck form profiles criticalQ box_011111 :=
  cornerCheck_leaf box_011111 qloPos qBounds.1 qBounds.2 qOne.le
    pt52 pt53 pt51 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private theorem check_01111 : CornerCheck form profiles criticalQ box_01111 :=
  cornerCheck_split box_01111 false check_011110 check_011111

private theorem check_0111 : CornerCheck form profiles criticalQ box_0111 :=
  cornerCheck_split box_0111 true check_01110 check_01111

private theorem check_011 : CornerCheck form profiles criticalQ box_011 :=
  cornerCheck_split box_011 true check_0110 check_0111

private theorem check_01 : CornerCheck form profiles criticalQ box_01 :=
  cornerCheck_split box_01 false check_010 check_011

private theorem check_0 : CornerCheck form profiles criticalQ box_0 :=
  cornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half true true

private def box_10 : RayRectangle := box_1.half false false

private def box_100 : RayRectangle := box_10.half false false

private def box_1000 : RayRectangle := box_100.half true false

private def pw213 := cornerPower qLo qHi (1676757/4194304:ℚ) (2338213351320,2338213351346) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (4614699/4194304:ℚ) (11634554305313,11634554305328) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (3773909/4194304:ℚ) (8458632915492,8458632915504) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw213,pw214,pw213,pw215]⟩

private def pw216 := cornerPower qLo qHi (9752697/16777216:ℚ) (4232436969525,4232436969553) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (15413127/16777216:ℚ) (8742329994867,8742329994878) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (1364089/16777216:ℚ) (187320593369,187320593377) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw216,pw217,pw218,pw216]⟩

private theorem check_1000 : CornerCheck form profiles criticalQ box_1000 :=
  cornerCheck_leaf box_1000 qloPos qBounds.1 qBounds.2 qOne.le
    pt4 pt55 pt5 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_1001 : RayRectangle := box_100.half true true

private def pw219 := cornerPower qLo qHi (2587905/4194304:ℚ) (4651735555740,4651735555767) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (5800703/4194304:ℚ) (16718432991217,16718432991278) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw219,pw220,pw219,pw219]⟩

private def pw221 := cornerPower qLo qHi (13397289/16777216:ℚ) (7000748181049,7000748181069) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (20157143/16777216:ℚ) (13376297034653,13376297034682) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (5008681/16777216:ℚ) (1471974198415,1471974198437) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw221,pw222,pw223,pw223]⟩

private theorem check_1001 : CornerCheck form profiles criticalQ box_1001 :=
  cornerCheck_leaf box_1001 qloPos qBounds.1 qBounds.2 qOne.le
    pt55 pt57 pt56 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_100 : CornerCheck form profiles criticalQ box_100 :=
  cornerCheck_split box_100 true check_1000 check_1001

private def box_101 : RayRectangle := box_10.half false true

private def box_1010 : RayRectangle := box_101.half true false

private def box_10100 : RayRectangle := box_1010.half false false

private def box_101000 : RayRectangle := box_10100.half true false

private def pw224 := cornerPower qLo qHi (7930401/16777216:ℚ) (3049397062539,3049397062566) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (13041119/16777216:ℚ) (6708062761343,6708062761364) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (458207/16777216:ℚ) (33239954951,33239954956) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (12124705/16777216:ℚ) (5976447045046,5976447045069) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw224,pw225,pw226,pw227]⟩

private def pw228 := cornerPower qLo qHi (18906471/33554432:ℚ) (4028314446975,4028314447002) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (23036569/33554432:ℚ) (5509659434758,5509659434783) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (6259353/33554432:ℚ) (698574834697,698574834713) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw228,pw229,pw230,pw228]⟩

private theorem check_101000 : CornerCheck form profiles criticalQ box_101000 :=
  cornerCheck_leaf box_101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt5 pt59 pt11 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_101001 : RayRectangle := box_10100.half true true

private def pw231 := cornerPower qLo qHi (22551063/33554432:ℚ) (5326753715239,5326753715265) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (27780585/33554432:ℚ) (7413436896491,7413436896508) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (2614761/33554432:ℚ) (175128852026,175128852034) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (14162455/33554432:ℚ) (2548326438735,2548326438761) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw231,pw232,pw233,pw234]⟩

private theorem check_101001 : CornerCheck form profiles criticalQ box_101001 :=
  cornerCheck_leaf box_101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt59 pt56 pt60 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private theorem check_10100 : CornerCheck form profiles criticalQ box_10100 :=
  cornerCheck_split box_10100 true check_101000 check_101001

private def box_10101 : RayRectangle := box_1010.half false true

private def box_101010 : RayRectangle := box_10101.half true false

private def box_1010100 : RayRectangle := box_101010.half false false

private def box_10101000 : RayRectangle := box_1010100.half true false

private def pw235 := cornerPower qLo qHi (17084175/33554432:ℚ) (3430511843813,3430511843840) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (20664561/33554432:ℚ) (4637968740245,4637968740272) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (8081649/33554432:ℚ) (1047362646327,1047362646346) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (21278479/33554432:ℚ) (4858247775843,4858247775869) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw13,pw41,![pw235,pw236,pw237,pw238]⟩

private def pw239 := cornerPower qLo qHi (37214019/67108864:ℚ) (3927655630625,3927655630653) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (38283453/67108864:ℚ) (4108049018019,4108049018046) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (21506237/67108864:ℚ) (1646975083412,1646975083435) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw41,pw41,![pw239,pw240,pw241,pw239]⟩

private theorem check_10101000 : CornerCheck form profiles criticalQ box_10101000 :=
  cornerCheck_leaf box_10101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt11 pt62 pt16 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_10101001 : RayRectangle := box_1010100.half true true

private def pw242 := cornerPower qLo qHi (40858611/67108864:ℚ) (4554560374636,4554560374663) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (43027469/67108864:ℚ) (4943655633426,4943655633452) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (17861645/67108864:ℚ) (1227074523224,1227074523244) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (32470003/67108864:ℚ) (3164209231090,3164209231118) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw41,pw13,![pw242,pw243,pw244,pw245]⟩

private theorem check_10101001 : CornerCheck form profiles criticalQ box_10101001 :=
  cornerCheck_leaf box_10101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt62 pt60 pt63 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_1010100 : CornerCheck form profiles criticalQ box_1010100 :=
  cornerCheck_split box_1010100 true check_10101000 check_10101001

private def box_1010101 : RayRectangle := box_101010.half false true

private def box_10101010 : RayRectangle := box_1010101.half true false

private def box_101010100 : RayRectangle := box_10101010.half true false

private def box_1010101000 : RayRectangle := box_101010100.half false false

private def pw246 := cornerPower qLo qHi (35391723/67108864:ℚ) (3627216707966,3627216707994) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (35911445/67108864:ℚ) (3712001791901,3712001791928) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (23328533/67108864:ℚ) (1873581814186,1873581814210) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (39586027/67108864:ℚ) (4331780207975,4331780208002) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw41,pw62,![pw246,pw247,pw248,pw249]⟩

private def pw250 := cornerPower qLo qHi (73829115/134217728:ℚ) (3877679536471,3877679536499) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (68777221/134217728:ℚ) (3465628071993,3465628072021) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (52000005/134217728:ℚ) (2224857212065,2224857212091) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw62,pw62,![pw250,pw251,pw252,pw250]⟩

private theorem check_1010101000 : CornerCheck form profiles criticalQ box_1010101000 :=
  cornerCheck_leaf box_1010101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt16 pt65 pt19 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_1010101001 : RayRectangle := box_101010100.half false true

private def box_10101010010 : RayRectangle := box_1010101001.half false false

private def box_101010100100 : RayRectangle := box_10101010010.half true false

private def pw253 := cornerPower qLo qHi (72006819/134217728:ℚ) (3727079646625,3727079646652) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (66405213/134217728:ℚ) (3278107878224,3278107878252) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (53822301/134217728:ℚ) (2349694499671,2349694499697) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (76201123/134217728:ℚ) (4076987020934,4076987020962) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw62,pw80,![pw253,pw254,pw255,pw256]⟩

private def pw257 := cornerPower qLo qHi (147059307/268435456:ℚ) (3852780162951,3852780162979) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (129764757/268435456:ℚ) (3159759959756,3159759959784) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (112987541/268435456:ℚ) (2537209435748,2537209435774) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw80,pw80,![pw257,pw258,pw259,pw257]⟩

private theorem check_101010100100 : CornerCheck form profiles criticalQ box_101010100100 :=
  cornerCheck_leaf box_101010100100 qloPos qBounds.1 qBounds.2 qOne.le
    pt19 pt67 pt23 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_101010100101 : RayRectangle := box_10101010010.half true true

private def pw260 := cornerPower qLo qHi (150703899/268435456:ℚ) (4005211996853,4005211996881) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (134508773/268435456:ℚ) (3344796992630,3344796992658) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (109342949/268435456:ℚ) (2408722722841,2408722722867) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (142315291/268435456:ℚ) (3657655996674,3657655996702) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw80,pw62,![pw260,pw261,pw262,pw263]⟩

private theorem check_101010100101 : CornerCheck form profiles criticalQ box_101010100101 :=
  cornerCheck_leaf box_101010100101 qloPos qBounds.1 qBounds.2 qOne.le
    pt67 pt66 pt68 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_10101010010 : CornerCheck form profiles criticalQ box_10101010010 :=
  cornerCheck_split box_10101010010 true check_101010100100 check_101010100101

private def box_10101010011 : RayRectangle := box_1010101001.half false true

private def box_101010100110 : RayRectangle := box_10101010011.half true false

private def pw264 := cornerPower qLo qHi (9381561/16777216:ℚ) (3980012862633,3980012862661) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (7919943/16777216:ℚ) (3043025897023,3043025897051) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (7395655/16777216:ℚ) (2729985152655,2729985152682) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (8857273/16777216:ℚ) (3633288772017,3633288772045) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw15,pw80,![pw264,pw265,pw266,pw267]⟩

private theorem check_101010100110 : CornerCheck form profiles criticalQ box_101010100110 :=
  cornerCheck_leaf box_101010100110 qloPos qBounds.1 qBounds.2 qOne.le
    pt23 pt68 pt26 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_101010100111 : RayRectangle := box_10101010011.half true true

private def pw268 := cornerPower qLo qHi (2402337/4194304:ℚ) (4134261150077,4134261150105) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (2054111/4194304:ℚ) (3225555894010,3225555894038) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (1791967/4194304:ℚ) (2597921134037,2597921134064) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (2140193/4194304:ℚ) (3442412558677,3442412558704) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw15,pw62,![pw268,pw269,pw270,pw271]⟩

private theorem check_101010100111 : CornerCheck form profiles criticalQ box_101010100111 :=
  cornerCheck_leaf box_101010100111 qloPos qBounds.1 qBounds.2 qOne.le
    pt68 pt69 pt70 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_10101010011 : CornerCheck form profiles criticalQ box_10101010011 :=
  cornerCheck_split box_10101010011 true check_101010100110 check_101010100111

private theorem check_1010101001 : CornerCheck form profiles criticalQ box_1010101001 :=
  cornerCheck_split box_1010101001 false check_10101010010 check_10101010011

private theorem check_101010100 : CornerCheck form profiles criticalQ box_101010100 :=
  cornerCheck_split box_101010100 false check_1010101000 check_1010101001

private def box_101010101 : RayRectangle := box_10101010.half true true

private def box_1010101010 : RayRectangle := box_101010101.half false false

private def pw272 := cornerPower qLo qHi (77473707/134217728:ℚ) (4185428322251,4185428322278) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (73521237/134217728:ℚ) (3852081210408,3852081210436) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (48355413/134217728:ℚ) (1982820681215,1982820681240) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (69085099/134217728:ℚ) (3490248912036,3490248912064) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw62,pw41,![pw272,pw273,pw274,pw275]⟩

private theorem check_1010101010 : CornerCheck form profiles criticalQ box_1010101010 :=
  cornerCheck_leaf box_1010101010 qloPos qBounds.1 qBounds.2 qOne.le
    pt65 pt63 pt66 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_1010101011 : RayRectangle := box_101010101.half false true

private def box_10101010110 : RayRectangle := box_1010101011.half false false

private def pw276 := cornerPower qLo qHi (157993083/268435456:ℚ) (4316569838077,4316569838104) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (143996805/268435456:ℚ) (3726389199032,3726389199060) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (102053765/268435456:ℚ) (2159228268912,2159228268937) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (132827259/268435456:ℚ) (3278766426604,3278766426631) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw80,pw41,![pw276,pw277,pw278,pw279]⟩

private theorem check_10101010110 : CornerCheck form profiles criticalQ box_10101010110 :=
  cornerCheck_leaf box_10101010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt66 pt72 pt69 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_10101010111 : RayRectangle := box_1010101011.half false true

private def box_101010101110 : RayRectangle := box_10101010111.half true false

private def pw280 := cornerPower qLo qHi (3/32:ℚ) (234754012125,234754012134) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (154348491/268435456:ℚ) (4159815700709,4159815700736) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (139252789/268435456:ℚ) (3533691777437,3533691777465) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (105698357/268435456:ℚ) (2282717278182,2282717278207) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (137571275/268435456:ℚ) (3466300279552,3466300279580) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw80,pw280,![pw281,pw282,pw283,pw284]⟩

private def pw285 := cornerPower qLo qHi (9837135/16777216:ℚ) (4290663344264,4290663344292) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (8512945/16777216:ℚ) (3411980499458,3411980499486) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (6940081/16777216:ℚ) (2468289724498,2468289724525) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (8264271/16777216:ℚ) (3255365138478,3255365138506) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw15,pw280,![pw285,pw286,pw287,pw288]⟩

private def gap24Cap : ℚ := cornerSeparatedError qHi (1/16:ℚ) (3/32:ℚ) pw81.cert.values.hi

private theorem gap24 : MomentGapBound criticalQ ((1/16:ℚ):ℝ) ((3/32:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentGapBound_rational_separated pw81 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_101010101110 : CornerCheck form profiles criticalQ box_101010101110 :=
  cornerCheck_leaf box_101010101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt69 pt74 pt71 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_101010101111 : RayRectangle := box_10101010111.half true true

private def pw289 := cornerPower qLo qHi (5032461/8388608:ℚ) (4449198600374,4449198600401) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (4404723/8388608:ℚ) (3602242813724,3602242813751) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (3356147/8388608:ℚ) (2341123757288,2341123757314) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (3983885/8388608:ℚ) (3072202953518,3072202953545) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw15,pw41,![pw289,pw290,pw291,pw292]⟩

private def pw293 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def gap25Cap : ℚ := cornerSeparatedError qHi (3/32:ℚ) (1/8:ℚ) pw293.cert.values.hi

private theorem gap25 : MomentGapBound criticalQ ((3/32:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentGapBound_rational_separated pw293 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_101010101111 : CornerCheck form profiles criticalQ box_101010101111 :=
  cornerCheck_leaf box_101010101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt74 pt73 pt75 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap25Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private theorem check_10101010111 : CornerCheck form profiles criticalQ box_10101010111 :=
  cornerCheck_split box_10101010111 true check_101010101110 check_101010101111

private theorem check_1010101011 : CornerCheck form profiles criticalQ box_1010101011 :=
  cornerCheck_split box_1010101011 false check_10101010110 check_10101010111

private theorem check_101010101 : CornerCheck form profiles criticalQ box_101010101 :=
  cornerCheck_split box_101010101 false check_1010101010 check_1010101011

private theorem check_10101010 : CornerCheck form profiles criticalQ box_10101010 :=
  cornerCheck_split box_10101010 true check_101010100 check_101010101

private def box_10101011 : RayRectangle := box_1010101.half true true

private def box_101010110 : RayRectangle := box_10101011.half false false

private def box_1010101100 : RayRectangle := box_101010110.half true false

private def pw294 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (39036315/67108864:ℚ) (4236827405509,4236827405536) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (40655461/67108864:ℚ) (4518720521106,4518720521133) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (19683941/67108864:ℚ) (1431335556477,1431335556498) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (34842011/67108864:ℚ) (3538328473605,3538328473632) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw41,pw294,![pw295,pw296,pw297,pw298]⟩

private def pw299 := cornerPower qLo qHi (81118299/134217728:ℚ) (4501765723366,4501765723393) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (78265253/134217728:ℚ) (4253407319451,4253407319479) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (44710821/134217728:ℚ) (1751230366698,1751230366721) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (64341083/134217728:ℚ) (3118080844106,3118080844134) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw62,pw294,![pw299,pw300,pw301,pw302]⟩

private def gap26Cap : ℚ := cornerSeparatedError qHi (1/8:ℚ) (3/16:ℚ) pw63.cert.values.hi

private theorem gap26 : MomentGapBound criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentGapBound_rational_separated pw63 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1010101100 : CornerCheck form profiles criticalQ box_1010101100 :=
  cornerCheck_leaf box_1010101100 qloPos qBounds.1 qBounds.2 qOne.le
    pt63 pt77 pt72 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private def box_1010101101 : RayRectangle := box_101010110.half true true

private def pw303 := cornerPower qLo qHi (84762891/134217728:ℚ) (4826529348488,4826529348515) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (83009269/134217728:ℚ) (4669225032571,4669225032598) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (41066229/134217728:ℚ) (1530432111156,1530432111178) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (59597067/134217728:ℚ) (2761633250822,2761633250849) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw62,pw13,![pw303,pw304,pw305,pw306]⟩

private def pw307 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def gap27Cap : ℚ := cornerSeparatedError qHi (3/16:ℚ) (1/4:ℚ) pw307.cert.values.hi

private theorem gap27 : MomentGapBound criticalQ ((3/16:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentGapBound_rational_separated pw307 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1010101101 : CornerCheck form profiles criticalQ box_1010101101 :=
  cornerCheck_leaf box_1010101101 qloPos qBounds.1 qBounds.2 qOne.le
    pt77 pt64 pt78 pt79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private theorem check_101010110 : CornerCheck form profiles criticalQ box_101010110 :=
  cornerCheck_split box_101010110 true check_1010101100 check_1010101101

private def box_101010111 : RayRectangle := box_10101011.half false true

private def box_1010101110 : RayRectangle := box_101010111.half true false

private def box_10101011100 : RayRectangle := box_1010101110.half false false

private def pw308 := cornerPower qLo qHi (165282267/268435456:ℚ) (4636447152370,4636447152397) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (153484837/268435456:ℚ) (4122984269680,4122984269708) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (94764581/268435456:ℚ) (1919949180476,1919949180500) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (123339227/268435456:ℚ) (2915391576741,2915391576768) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw80,pw294,![pw308,pw309,pw310,pw311]⟩

private theorem check_10101011100 : CornerCheck form profiles criticalQ box_10101011100 :=
  cornerCheck_leaf box_10101011100 qloPos qBounds.1 qBounds.2 qOne.le
    pt72 pt78 pt73 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private def box_10101011101 : RayRectangle := box_1010101110.half false true

private def pw312 := cornerPower qLo qHi (657531/1048576:ℚ) (4772588243816,4772588243843) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (587653/1048576:ℚ) (3994066445236,3994066445264) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (391045/1048576:ℚ) (2094327424471,2094327424496) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (460923/1048576:ℚ) (2717775040040,2717775040067) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw15,pw294,![pw312,pw313,pw314,pw315]⟩

private theorem check_10101011101 : CornerCheck form profiles criticalQ box_10101011101 :=
  cornerCheck_leaf box_10101011101 qloPos qBounds.1 qBounds.2 qOne.le
    pt73 pt80 pt76 pt81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private theorem check_1010101110 : CornerCheck form profiles criticalQ box_1010101110 :=
  cornerCheck_split box_1010101110 false check_10101011100 check_10101011101

private def box_1010101111 : RayRectangle := box_101010111.half true true

private def box_10101011110 : RayRectangle := box_1010101111.half false false

private def pw316 := cornerPower qLo qHi (172571451/268435456:ℚ) (4964685866581,4964685866607) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (162972869/268435456:ℚ) (4534189714002,4534189714029) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (87475397/268435456:ℚ) (1691204943724,1691204943747) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (113851195/268435456:ℚ) (2568016717032,2568016717059) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw80,pw13,![pw316,pw317,pw318,pw319]⟩

private theorem check_10101011110 : CornerCheck form profiles criticalQ box_10101011110 :=
  cornerCheck_leaf box_10101011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt78 pt79 pt80 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private def box_10101011111 : RayRectangle := box_1010101111.half false true

private def pw320 := cornerPower qLo qHi (5488035/8388608:ℚ) (5104276132978,5104276133004) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (4997725/8388608:ℚ) (4400622607919,4400622607946) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (2900573/8388608:ℚ) (1857828521885,1857828521909) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (3390883/8388608:ℚ) (2379644355464,2379644355490) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw15,pw13,![pw320,pw321,pw322,pw323]⟩

private theorem check_10101011111 : CornerCheck form profiles criticalQ box_10101011111 :=
  cornerCheck_leaf box_10101011111 qloPos qBounds.1 qBounds.2 qOne.le
    pt80 pt82 pt81 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private theorem check_1010101111 : CornerCheck form profiles criticalQ box_1010101111 :=
  cornerCheck_split box_1010101111 false check_10101011110 check_10101011111

private theorem check_101010111 : CornerCheck form profiles criticalQ box_101010111 :=
  cornerCheck_split box_101010111 true check_1010101110 check_1010101111

private theorem check_10101011 : CornerCheck form profiles criticalQ box_10101011 :=
  cornerCheck_split box_10101011 false check_101010110 check_101010111

private theorem check_1010101 : CornerCheck form profiles criticalQ box_1010101 :=
  cornerCheck_split box_1010101 true check_10101010 check_10101011

private theorem check_101010 : CornerCheck form profiles criticalQ box_101010 :=
  cornerCheck_split box_101010 false check_1010100 check_1010101

private def box_101011 : RayRectangle := box_10101.half true true

private def box_1010110 : RayRectangle := box_101011.half false false

private def pw324 := cornerPower qLo qHi (48147795/67108864:ℚ) (5908032620850,5908032620874) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (52515501/67108864:ℚ) (6779748446075,6779748446096) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (10572461/67108864:ℚ) (534445077335,534445077348) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (22981971/67108864:ℚ) (1829659003721,1829659003745) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw41,pw3,![pw324,pw325,pw326,pw327]⟩

private theorem check_1010110 : CornerCheck form profiles criticalQ box_1010110 :=
  cornerCheck_leaf box_1010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt60 pt61 pt64 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_1010111 : RayRectangle := box_101011.half false true

private def box_10101110 : RayRectangle := box_1010111.half true false

private def box_101011100 : RayRectangle := box_10101110.half false false

private def pw328 := cornerPower qLo qHi (44503203/67108864:ℚ) (5215077058288,5215077058314) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (47771485/67108864:ℚ) (5835013560426,5835013560450) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (14217053/67108864:ℚ) (854638277834,854638277851) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (27725987/67108864:ℚ) (2463452505239,2463452505265) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw41,pw178,![pw328,pw329,pw330,pw331]⟩

private def pw332 := cornerPower qLo qHi (92052075/134217728:ℚ) (5500734776852,5500734776877) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (92497301/134217728:ℚ) (5542962742294,5542962742319) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (33777045/134217728:ℚ) (1122817373259,1122817373278) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (50109035/134217728:ℚ) (2097994297268,2097994297293) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw62,pw178,![pw332,pw333,pw334,pw335]⟩

private theorem check_101011100 : CornerCheck form profiles criticalQ box_101011100 :=
  cornerCheck_leaf box_101011100 qloPos qBounds.1 qBounds.2 qOne.le
    pt64 pt85 pt79 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private def box_101011101 : RayRectangle := box_10101110.half false true

private def box_1010111010 : RayRectangle := box_101011101.half false false

private def pw336 := cornerPower qLo qHi (187149819/268435456:ℚ) (5645662130004,5645662130028) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (181948933/268435456:ℚ) (5399022084858,5399022084883) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (72897029/268435456:ℚ) (1266791381731,1266791381752) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (94875131/268435456:ℚ) (1923500334896,1923500334921) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw80,pw178,![pw336,pw337,pw338,pw339]⟩

private theorem check_1010111010 : CornerCheck form profiles criticalQ box_1010111010 :=
  cornerCheck_leaf box_1010111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt79 pt86 pt82 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private def box_1010111011 : RayRectangle := box_101011101.half false true

private def box_10101110110 : RayRectangle := box_1010111011.half true false

private def pw340 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (179860635/268435456:ℚ) (5301137483062,5301137483088) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (172460901/268435456:ℚ) (4959645998420,4959645998446) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (80186213/268435456:ℚ) (1473351940809,1473351940831) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (104363163/268435456:ℚ) (2237183164752,2237183164777) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw80,pw340,![pw341,pw342,pw343,pw344]⟩

private def pw345 := cornerPower qLo qHi (2857911/4194304:ℚ) (5444117481983,5444117482008) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (2647113/4194304:ℚ) (4821541720140,4821541720167) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (1336393/4194304:ℚ) (1631955726678,1631955726701) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (1547191/4194304:ℚ) (2058388858588,2058388858613) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw15,pw340,![pw345,pw346,pw347,pw348]⟩

private def gap28Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (5/16:ℚ) pw42.cert.values.hi

private theorem gap28 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((5/16:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentGapBound_rational_separated pw42 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10101110110 : CornerCheck form profiles criticalQ box_10101110110 :=
  cornerCheck_leaf box_10101110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt82 pt88 pt83 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap28Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private def box_10101110111 : RayRectangle := box_1010111011.half true true

private def pw349 := cornerPower qLo qHi (5943609/8388608:ℚ) (5791975773231,5791975773255) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (5590727/8388608:ℚ) (5256484029433,5256484029459) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (2444999/8388608:ℚ) (1417076521700,1417076521722) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (2797881/8388608:ℚ) (1754663062809,1754663062832) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw15,pw178,![pw349,pw350,pw351,pw352]⟩

private def pw353 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def gap29Cap : ℚ := cornerSeparatedError qHi (5/16:ℚ) (3/8:ℚ) pw353.cert.values.hi

private theorem gap29 : MomentGapBound criticalQ ((5/16:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentGapBound_rational_separated pw353 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10101110111 : CornerCheck form profiles criticalQ box_10101110111 :=
  cornerCheck_leaf box_10101110111 qloPos qBounds.1 qBounds.2 qOne.le
    pt88 pt87 pt89 pt90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap29Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private theorem check_1010111011 : CornerCheck form profiles criticalQ box_1010111011 :=
  cornerCheck_split box_1010111011 true check_10101110110 check_10101110111

private theorem check_101011101 : CornerCheck form profiles criticalQ box_101011101 :=
  cornerCheck_split box_101011101 false check_1010111010 check_1010111011

private theorem check_10101110 : CornerCheck form profiles criticalQ box_10101110 :=
  cornerCheck_split box_10101110 false check_101011100 check_101011101

private def box_10101111 : RayRectangle := box_1010111.half true true

private def box_101011110 : RayRectangle := box_10101111.half false false

private def pw354 := cornerPower qLo qHi (99341259/134217728:ℚ) (6206928557447,6206928557470) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (101985333/134217728:ℚ) (6470801710948,6470801710970) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (26487861/134217728:ℚ) (763795477002,763795477018) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (40621003/134217728:ℚ) (1504217263012,1504217263034) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw62,pw3,![pw354,pw355,pw356,pw357]⟩

private theorem check_101011110 : CornerCheck form profiles criticalQ box_101011110 :=
  cornerCheck_leaf box_101011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt85 pt84 pt86 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_101011111 : RayRectangle := box_10101111.half false true

private def box_1010111110 : RayRectangle := box_101011111.half false false

private def pw358 := cornerPower qLo qHi (201728187/268435456:ℚ) (6358409333518,6358409333541) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (200924997/268435456:ℚ) (6318330704237,6318330704259) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (58318661/268435456:ℚ) (889444006341,889444006359) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (75899067/268435456:ℚ) (1350467440165,1350467440186) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw80,pw3,![pw358,pw359,pw360,pw361]⟩

private theorem check_1010111110 : CornerCheck form profiles criticalQ box_1010111110 :=
  cornerCheck_leaf box_1010111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt86 pt91 pt87 pt92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_1010111111 : RayRectangle := box_101011111.half false true

private def box_10101111110 : RayRectangle := box_1010111111.half true false

private def pw362 := cornerPower qLo qHi (7/16:ℚ) (2697513854924,2697513854951) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (194439003/268435456:ℚ) (5998127739729,5998127739753) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (191436965/268435456:ℚ) (5852011778459,5852011778483) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (65607845/268435456:ℚ) (1071979888564,1071979888583) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (85387099/268435456:ℚ) (1627661820615,1627661820638) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw80,pw362,![pw363,pw364,pw365,pw366]⟩

private def pw367 := cornerPower qLo qHi (1542849/2097152:ℚ) (6147721982553,6147721982576) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (1471807/2097152:ℚ) (5705135722847,5705135722872) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (554303/2097152:ℚ) (1213605742077,1213605742097) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (625345/2097152:ℚ) (1469217173651,1469217173673) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw15,pw362,![pw367,pw368,pw369,pw370]⟩

private def gap30Cap : ℚ := cornerSeparatedError qHi (3/8:ℚ) (7/16:ℚ) pw191.cert.values.hi

private theorem gap30 : MomentGapBound criticalQ ((3/8:ℚ):ℝ) ((7/16:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentGapBound_rational_separated pw191 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10101111110 : CornerCheck form profiles criticalQ box_10101111110 :=
  cornerCheck_leaf box_10101111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt87 pt93 pt90 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_10101111111 : RayRectangle := box_1010111111.half true true

private def pw371 := cornerPower qLo qHi (6399183/8388608:ℚ) (6511233903229,6511233903251) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (6183729/8388608:ℚ) (6167205718168,6167205718191) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (1989425/8388608:ℚ) (1022017056966,1022017056984) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (2204879/8388608:ℚ) (1202923794245,1202923794265) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw371,pw372,pw373,pw374]⟩

private def pw375 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def gap31Cap : ℚ := cornerSeparatedError qHi (7/16:ℚ) (1/2:ℚ) pw375.cert.values.hi

private theorem gap31 : MomentGapBound criticalQ ((7/16:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentGapBound_rational_separated pw375 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10101111111 : CornerCheck form profiles criticalQ box_10101111111 :=
  cornerCheck_leaf box_10101111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt93 pt92 pt94 pt95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_1010111111 : CornerCheck form profiles criticalQ box_1010111111 :=
  cornerCheck_split box_1010111111 true check_10101111110 check_10101111111

private theorem check_101011111 : CornerCheck form profiles criticalQ box_101011111 :=
  cornerCheck_split box_101011111 false check_1010111110 check_1010111111

private theorem check_10101111 : CornerCheck form profiles criticalQ box_10101111 :=
  cornerCheck_split box_10101111 false check_101011110 check_101011111

private theorem check_1010111 : CornerCheck form profiles criticalQ box_1010111 :=
  cornerCheck_split box_1010111 true check_10101110 check_10101111

private theorem check_101011 : CornerCheck form profiles criticalQ box_101011 :=
  cornerCheck_split box_101011 false check_1010110 check_1010111

private theorem check_10101 : CornerCheck form profiles criticalQ box_10101 :=
  cornerCheck_split box_10101 true check_101010 check_101011

private theorem check_1010 : CornerCheck form profiles criticalQ box_1010 :=
  cornerCheck_split box_1010 false check_10100 check_10101

private def box_1011 : RayRectangle := box_101.half true true

private def box_10110 : RayRectangle := box_1011.half false false

private def pw376 := cornerPower qLo qHi (29840247/33554432:ℚ) (8303289075072,8303289075086) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (37268617/33554432:ℚ) (11810378220744,11810378220761) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (4674423/33554432:ℚ) (439781967804,439781967816) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw376,pw377,pw378,pw378]⟩

private theorem check_10110 : CornerCheck form profiles criticalQ box_10110 :=
  cornerCheck_leaf box_10110 qloPos qBounds.1 qBounds.2 qOne.le
    pt56 pt58 pt61 pt96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private def box_10111 : RayRectangle := box_1011.half false true

private def box_101110 : RayRectangle := box_10111.half true false

private def box_1011100 : RayRectangle := box_101110.half false false

private def pw379 := cornerPower qLo qHi (26195655/33554432:ℚ) (6754354242853,6754354242874) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (32524601/33554432:ℚ) (9517938927966,9517938927972) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (1029831/33554432:ℚ) (39992375872,39992375877) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (9418439/33554432:ℚ) (1334946053682,1334946053703) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw13,pw200,![pw379,pw380,pw381,pw382]⟩

private def pw383 := cornerPower qLo qHi (55436979/67108864:ℚ) (7387190286121,7387190286139) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (62003533/67108864:ℚ) (8821353363068,8821353363079) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (3283277/67108864:ℚ) (83743372466,83743372471) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (13493939/67108864:ℚ) (786773836168,786773836184) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw41,pw200,![pw383,pw384,pw385,pw386]⟩

private theorem check_1011100 : CornerCheck form profiles criticalQ box_1011100 :=
  cornerCheck_leaf box_1011100 qloPos qBounds.1 qBounds.2 qOne.le
    pt61 pt97 pt84 pt98 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_1011101 : RayRectangle := box_101110.half false true

private def box_10111010 : RayRectangle := box_1011101.half false false

private def pw387 := cornerPower qLo qHi (113919627/134217728:ℚ) (7711390827314,7711390827331) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (120961397/134217728:ℚ) (8480436322614,8480436322626) (by decide +kernel)

private def pw389 := cornerPower qLo qHi (11909493/134217728:ℚ) (215155087699,215155087707) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (21644939/134217728:ℚ) (554614082073,554614082086) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw62,pw200,![pw387,pw388,pw389,pw390]⟩

private theorem check_10111010 : CornerCheck form profiles criticalQ box_10111010 :=
  cornerCheck_leaf box_10111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt84 pt98 pt91 pt99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_10111011 : RayRectangle := box_1011101.half false true

private def box_101110110 : RayRectangle := box_10111011.half true false

private def pw391 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw392 := cornerPower qLo qHi (106630443/134217728:ℚ) (6944113428707,6944113428727) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (111473365/134217728:ℚ) (7450588379109,7450588379126) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (19198677/134217728:ℚ) (458604190650,458604190663) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (31132971/134217728:ℚ) (986733177705,986733177724) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw62,pw391,![pw392,pw393,pw394,pw395]⟩

private def pw396 := cornerPower qLo qHi (6854757/8388608:ℚ) (7261096652443,7261096652462) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (6776731/8388608:ℚ) (7130534316478,7130534316497) (by decide +kernel)

private def pw398 := cornerPower qLo qHi (1533851/8388608:ℚ) (676776873110,676776873125) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (1611877/8388608:ℚ) (732148926375,732148926391) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw15,pw391,![pw396,pw397,pw398,pw399]⟩

private def gap32Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (5/8:ℚ) pw14.cert.values.hi

private theorem gap32 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_101110110 : CornerCheck form profiles criticalQ box_101110110 :=
  cornerCheck_leaf box_101110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt91 pt100 pt95 pt101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_101110111 : RayRectangle := box_10111011.half true true

private def pw400 := cornerPower qLo qHi (7310331/8388608:ℚ) (8040701866531,8040701866546) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (7369733/8388608:ℚ) (8144504113980,8144504113994) (by decide +kernel)

private def pw402 := cornerPower qLo qHi (1078277/8388608:ℚ) (387135065315,387135065327) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (1018875/8388608:ℚ) (353881188759,353881188770) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw15,pw200,![pw400,pw401,pw402,pw403]⟩

private def pw404 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def gap33Cap : ℚ := cornerSeparatedError qHi (5/8:ℚ) (3/4:ℚ) pw404.cert.values.hi

private theorem gap33 : MomentGapBound criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentGapBound_rational_separated pw404 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_101110111 : CornerCheck form profiles criticalQ box_101110111 :=
  cornerCheck_leaf box_101110111 qloPos qBounds.1 qBounds.2 qOne.le
    pt100 pt99 pt101 pt102 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private theorem check_10111011 : CornerCheck form profiles criticalQ box_10111011 :=
  cornerCheck_split box_10111011 true check_101110110 check_101110111

private theorem check_1011101 : CornerCheck form profiles criticalQ box_1011101 :=
  cornerCheck_split box_1011101 false check_10111010 check_10111011

private theorem check_101110 : CornerCheck form profiles criticalQ box_101110 :=
  cornerCheck_split box_101110 false check_1011100 check_1011101

private def box_101111 : RayRectangle := box_10111.half true true

private def box_1011110 : RayRectangle := box_101111.half false false

private def pw405 := cornerPower qLo qHi (62726163/67108864:ℚ) (8984857702945,8984857702954) (by decide +kernel)

private def pw406 := cornerPower qLo qHi (71491565/67108864:ℚ) (11054693680499,11054693680510) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (4005907/67108864:ℚ) (114783813144,114783813150) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw41,pw0,![pw405,pw406,pw407,pw407]⟩

private theorem check_1011110 : CornerCheck form profiles criticalQ box_1011110 :=
  cornerCheck_leaf box_1011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt97 pt96 pt98 pt103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private def box_1011111 : RayRectangle := box_101111.half false true

private def pw408 := cornerPower qLo qHi (8221479/8388608:ℚ) (9686067906393,9686067906398) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (8555737/8388608:ℚ) (10317612360236,10317612360241) (by decide +kernel)

private def pw410 := cornerPower qLo qHi (167129/8388608:ℚ) (20162872642,20162872646) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw408,pw409,pw410,pw410]⟩

private theorem check_1011111 : CornerCheck form profiles criticalQ box_1011111 :=
  cornerCheck_leaf box_1011111 qloPos qBounds.1 qBounds.2 qOne.le
    pt98 pt103 pt102 pt104 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_101111 : CornerCheck form profiles criticalQ box_101111 :=
  cornerCheck_split box_101111 false check_1011110 check_1011111

private theorem check_10111 : CornerCheck form profiles criticalQ box_10111 :=
  cornerCheck_split box_10111 true check_101110 check_101111

private theorem check_1011 : CornerCheck form profiles criticalQ box_1011 :=
  cornerCheck_split box_1011 false check_10110 check_10111

private theorem check_101 : CornerCheck form profiles criticalQ box_101 :=
  cornerCheck_split box_101 true check_1010 check_1011

private theorem check_10 : CornerCheck form profiles criticalQ box_10 :=
  cornerCheck_split box_10 false check_100 check_101

private def box_11 : RayRectangle := box_1.half false true

private def box_110 : RayRectangle := box_11.half false false

private def box_1100 : RayRectangle := box_110.half true false

private def box_11000 : RayRectangle := box_1100.half false false

private def box_110000 : RayRectangle := box_11000.half true false

private def box_1100000 : RayRectangle := box_110000.half false false

private def box_11000000 : RayRectangle := box_1100000.half true false

private def box_110000000 : RayRectangle := box_11000000.half true false

private def box_1100000000 : RayRectangle := box_110000000.half false false

private def box_11000000000 : RayRectangle := box_1100000000.half false false

private def box_110000000000 : RayRectangle := box_11000000000.half true false

private def pw411 := cornerPower qLo qHi (153150645/268435456:ℚ) (4108764764136,4108764764163) (by decide +kernel)

private def pw412 := cornerPower qLo qHi (123673419/268435456:ℚ) (2927921679179,2927921679206) (by decide +kernel)

private def pw413 := cornerPower qLo qHi (136373429/268435456:ℚ) (3418585859809,3418585859837) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw80,pw80,![pw411,pw412,pw412,pw413]⟩

private theorem check_110000000000 : CornerCheck form profiles criticalQ box_110000000000 :=
  cornerCheck_leaf box_110000000000 qloPos qBounds.1 qBounds.2 qOne.le
    pt26 pt70 pt37 pt105 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_110000000001 : RayRectangle := box_11000000000.half true true

private def pw414 := cornerPower qLo qHi (156795237/268435456:ℚ) (4264814452314,4264814452341) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (128417435/268435456:ℚ) (3107919963936,3107919963963) (by decide +kernel)

private def pw416 := cornerPower qLo qHi (120028827/268435456:ℚ) (2792347834478,2792347834505) (by decide +kernel)

private def pw417 := cornerPower qLo qHi (131629413/268435456:ℚ) (3232025771655,3232025771683) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw80,pw62,![pw414,pw415,pw416,pw417]⟩

private theorem check_110000000001 : CornerCheck form profiles criticalQ box_110000000001 :=
  cornerCheck_leaf box_110000000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt70 pt71 pt105 pt106 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_11000000000 : CornerCheck form profiles criticalQ box_11000000000 :=
  cornerCheck_split box_11000000000 true check_110000000000 check_110000000001

private def box_11000000001 : RayRectangle := box_1100000000.half false true

private def box_110000000010 : RayRectangle := box_11000000001.half true false

private def pw418 := cornerPower qLo qHi (78098157/134217728:ℚ) (4239023253443,4239023253470) (by decide +kernel)

private def pw419 := cornerPower qLo qHi (60313875/134217728:ℚ) (2814463848748,2814463848775) (by decide +kernel)

private def pw420 := cornerPower qLo qHi (64508179/134217728:ℚ) (3130925240182,3130925240210) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (65515245/134217728:ℚ) (3208748442914,3208748442942) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw62,pw80,![pw418,pw419,pw420,pw421]⟩

private theorem check_110000000010 : CornerCheck form profiles criticalQ box_110000000010 :=
  cornerCheck_leaf box_110000000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt37 pt105 pt39 pt107 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_110000000011 : RayRectangle := box_11000000001.half true true

private def pw422 := cornerPower qLo qHi (79920453/134217728:ℚ) (4396859706560,4396859706587) (by decide +kernel)

private def pw423 := cornerPower qLo qHi (62685883/134217728:ℚ) (2991904896550,2991904896577) (by decide +kernel)

private def pw424 := cornerPower qLo qHi (63143237/134217728:ℚ) (3026576533534,3026576533561) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw62,pw62,![pw422,pw423,pw423,pw424]⟩

private theorem check_110000000011 : CornerCheck form profiles criticalQ box_110000000011 :=
  cornerCheck_leaf box_110000000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt105 pt106 pt107 pt108 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_11000000001 : CornerCheck form profiles criticalQ box_11000000001 :=
  cornerCheck_split box_11000000001 true check_110000000010 check_110000000011

private theorem check_1100000000 : CornerCheck form profiles criticalQ box_1100000000 :=
  cornerCheck_split box_1100000000 false check_11000000000 check_11000000001

private def box_1100000001 : RayRectangle := box_110000000.half false true

private def pw425 := cornerPower qLo qHi (41483061/67108864:ℚ) (4665378921893,4665378921920) (by decide +kernel)

private def pw426 := cornerPower qLo qHi (29820107/67108864:ℚ) (2764802837664,2764802837691) (by decide +kernel)

private def pw427 := cornerPower qLo qHi (34014411/67108864:ℚ) (3406047726228,3406047726256) (by decide +kernel)

private def pw428 := cornerPower qLo qHi (28900149/67108864:ℚ) (2630838741660,2630838741687) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw41,pw62,![pw425,pw426,pw427,pw428]⟩

private theorem check_1100000001 : CornerCheck form profiles criticalQ box_1100000001 :=
  cornerCheck_leaf box_1100000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt39 pt108 pt41 pt109 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_110000000 : CornerCheck form profiles criticalQ box_110000000 :=
  cornerCheck_split box_110000000 false check_1100000000 check_1100000001

private def box_110000001 : RayRectangle := box_11000000.half true true

private def box_1100000010 : RayRectangle := box_110000001.half false false

private def box_11000000100 : RayRectangle := box_1100000010.half false false

private def box_110000001000 : RayRectangle := box_11000000100.half true false

private def pw429 := cornerPower qLo qHi (160439829/268435456:ℚ) (4423000580725,4423000580752) (by decide +kernel)

private def pw430 := cornerPower qLo qHi (133161451/268435456:ℚ) (3291850942814,3291850942841) (by decide +kernel)

private def pw431 := cornerPower qLo qHi (116384235/268435456:ℚ) (2659161047091,2659161047117) (by decide +kernel)

private def pw432 := cornerPower qLo qHi (126885397/268435456:ℚ) (3049358248306,3049358248334) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw80,pw280,![pw429,pw430,pw431,pw432]⟩

private theorem check_110000001000 : CornerCheck form profiles criticalQ box_110000001000 :=
  cornerCheck_leaf box_110000001000 qloPos qBounds.1 qBounds.2 qOne.le
    pt71 pt75 pt106 pt110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_110000001001 : RayRectangle := box_11000000100.half true true

private def pw433 := cornerPower qLo qHi (164084421/268435456:ℚ) (4583302868829,4583302868856) (by decide +kernel)

private def pw434 := cornerPower qLo qHi (137905467/268435456:ℚ) (3479655830719,3479655830747) (by decide +kernel)

private def pw435 := cornerPower qLo qHi (112739643/268435456:ℚ) (2528392068922,2528392068948) (by decide +kernel)

private def pw436 := cornerPower qLo qHi (122141381/268435456:ℚ) (2870643064015,2870643064042) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw80,pw41,![pw433,pw434,pw435,pw436]⟩

private theorem check_110000001001 : CornerCheck form profiles criticalQ box_110000001001 :=
  cornerCheck_leaf box_110000001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt75 pt76 pt110 pt111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap25Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private theorem check_11000000100 : CornerCheck form profiles criticalQ box_11000000100 :=
  cornerCheck_split box_11000000100 true check_110000001000 check_110000001001

private def box_11000000101 : RayRectangle := box_1100000010.half false true

private def pw437 := cornerPower qLo qHi (83565045/134217728:ℚ) (4718871213233,4718871213260) (by decide +kernel)

private def pw438 := cornerPower qLo qHi (67429899/134217728:ℚ) (3358642454124,3358642454152) (by decide +kernel)

private def pw439 := cornerPower qLo qHi (59041291/134217728:ℚ) (2720925961867,2720925961894) (by decide +kernel)

private def pw440 := cornerPower qLo qHi (58399221/134217728:ℚ) (2674176502977,2674176503004) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw62,pw41,![pw437,pw438,pw439,pw440]⟩

private theorem check_11000000101 : CornerCheck form profiles criticalQ box_11000000101 :=
  cornerCheck_leaf box_11000000101 qloPos qBounds.1 qBounds.2 qOne.le
    pt106 pt111 pt108 pt112 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_1100000010 : CornerCheck form profiles criticalQ box_1100000010 :=
  cornerCheck_split box_1100000010 false check_11000000100 check_11000000101

private def box_1100000011 : RayRectangle := box_110000001.half false true

private def pw441 := cornerPower qLo qHi (43305357/67108864:ℚ) (4994355878065,4994355878092) (by decide +kernel)

private def pw442 := cornerPower qLo qHi (32192115/67108864:ℚ) (3121395616901,3121395616928) (by decide +kernel)

private def pw443 := cornerPower qLo qHi (26528141/67108864:ℚ) (2296911694346,2296911694372) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw41,pw41,![pw441,pw442,pw442,pw443]⟩

private theorem check_1100000011 : CornerCheck form profiles criticalQ box_1100000011 :=
  cornerCheck_leaf box_1100000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt108 pt112 pt109 pt113 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_110000001 : CornerCheck form profiles criticalQ box_110000001 :=
  cornerCheck_split box_110000001 false check_1100000010 check_1100000011

private theorem check_11000000 : CornerCheck form profiles criticalQ box_11000000 :=
  cornerCheck_split box_11000000 true check_110000000 check_110000001

private def box_11000001 : RayRectangle := box_1100000.half true true

private def box_110000010 : RayRectangle := box_11000001.half false false

private def box_1100000100 : RayRectangle := box_110000010.half true false

private def box_11000001000 : RayRectangle := box_1100000100.half false false

private def box_110000010000 : RayRectangle := box_11000001000.half false false

private def pw444 := cornerPower qLo qHi (325123173/536870912:ℚ) (4516067017823,4516067017850) (by decide +kernel)

private def pw445 := cornerPower qLo qHi (278856603/536870912:ℚ) (3540753519468,3540753519496) (by decide +kernel)

private def pw446 := cornerPower qLo qHi (220136347/536870912:ℚ) (2434093185574,2434093185600) (by decide +kernel)

private def pw447 := cornerPower qLo qHi (249625701/536870912:ℚ) (2970792079236,2970792079263) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw97,pw41,![pw444,pw445,pw446,pw447]⟩

private def pw448 := cornerPower qLo qHi (339701541/536870912:ℚ) (4841202707916,4841202707943) (by decide +kernel)

private def pw449 := cornerPower qLo qHi (297832667/536870912:ℚ) (3930175908058,3930175908086) (by decide +kernel)

private def pw450 := cornerPower qLo qHi (205557979/536870912:ℚ) (2183598622360,2183598622386) (by decide +kernel)

private def pw451 := cornerPower qLo qHi (230649637/536870912:ℚ) (2620898229876,2620898229902) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw97,pw294,![pw448,pw449,pw450,pw451]⟩

private def pw452 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def gap34Cap : ℚ := pw452.cert.values.hi

private theorem gap34 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentGapBound_rational_uniform pw452 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_110000010000 : CornerCheck form profiles criticalQ box_110000010000 :=
  cornerCheck_leaf box_110000010000 qloPos qBounds.1 qBounds.2 qOne.le
    pt76 pt81 pt114 pt115 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap34Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private def box_110000010001 : RayRectangle := box_11000001000.half false true

private def pw453 := cornerPower qLo qHi (171373605/268435456:ℚ) (4910177976865,4910177976891) (by decide +kernel)

private def pw454 := cornerPower qLo qHi (147393499/268435456:ℚ) (3866666420888,3866666420916) (by decide +kernel)

private def pw455 := cornerPower qLo qHi (105450459/268435456:ℚ) (2274237630788,2274237630813) (by decide +kernel)

private def pw456 := cornerPower qLo qHi (112653349/268435456:ℚ) (2525325377291,2525325377318) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw80,pw294,![pw453,pw454,pw455,pw456]⟩

private def pw457 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap35Cap : ℚ := cornerSeparatedError qHi (1/64:ℚ) (1/32:ℚ) pw457.cert.values.hi

private theorem gap35 : MomentGapBound criticalQ ((1/64:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentGapBound_rational_separated pw457 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_110000010001 : CornerCheck form profiles criticalQ box_110000010001 :=
  cornerCheck_leaf box_110000010001 qloPos qBounds.1 qBounds.2 qOne.le
    pt114 pt115 pt111 pt116 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap35Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private theorem check_11000001000 : CornerCheck form profiles criticalQ box_11000001000 :=
  cornerCheck_split box_11000001000 false check_110000010000 check_110000010001

private def box_11000001001 : RayRectangle := box_1100000100.half false true

private def pw458 := cornerPower qLo qHi (87209637/134217728:ℚ) (5049205609327,5049205609353) (by decide +kernel)

private def pw459 := cornerPower qLo qHi (72173915/134217728:ℚ) (3740797136958,3740797136986) (by decide +kernel)

private def pw460 := cornerPower qLo qHi (55396699/134217728:ℚ) (2459561621340,2459561621366) (by decide +kernel)

private def pw461 := cornerPower qLo qHi (53655205/134217728:ℚ) (2338142970424,2338142970449) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw62,pw294,![pw458,pw459,pw460,pw461]⟩

private theorem check_11000001001 : CornerCheck form profiles criticalQ box_11000001001 :=
  cornerCheck_leaf box_11000001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt111 pt116 pt112 pt117 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private theorem check_1100000100 : CornerCheck form profiles criticalQ box_1100000100 :=
  cornerCheck_split box_1100000100 false check_11000001000 check_11000001001

private def box_1100000101 : RayRectangle := box_110000010.half true true

private def box_11000001010 : RayRectangle := box_1100000101.half false false

private def pw462 := cornerPower qLo qHi (178662789/268435456:ℚ) (5245289774188,5245289774214) (by decide +kernel)

private def pw463 := cornerPower qLo qHi (156881531/268435456:ℚ) (4268535256069,4268535256096) (by decide +kernel)

private def pw464 := cornerPower qLo qHi (98161275/268435456:ℚ) (2030160521195,2030160521219) (by decide +kernel)

private def pw465 := cornerPower qLo qHi (103165317/268435456:ℚ) (2196621891917,2196621891942) (by decide +kernel)

private def pt118 : CornerPoint qLo qHi := ⟨pw80,pw13,![pw462,pw463,pw464,pw465]⟩

private theorem check_11000001010 : CornerCheck form profiles criticalQ box_11000001010 :=
  cornerCheck_leaf box_11000001010 qloPos qBounds.1 qBounds.2 qOne.le
    pt81 pt83 pt116 pt118 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private def box_11000001011 : RayRectangle := box_1100000101.half false true

private def pw466 := cornerPower qLo qHi (90854229/134217728:ℚ) (5387716668242,5387716668268) (by decide +kernel)

private def pw467 := cornerPower qLo qHi (76917931/134217728:ℚ) (4137939515538,4137939515566) (by decide +kernel)

private def pw468 := cornerPower qLo qHi (51752107/134217728:ℚ) (2208069775020,2208069775046) (by decide +kernel)

private def pw469 := cornerPower qLo qHi (48911189/134217728:ℚ) (2019062694688,2019062694713) (by decide +kernel)

private def pt119 : CornerPoint qLo qHi := ⟨pw62,pw13,![pw466,pw467,pw468,pw469]⟩

private theorem check_11000001011 : CornerCheck form profiles criticalQ box_11000001011 :=
  cornerCheck_leaf box_11000001011 qloPos qBounds.1 qBounds.2 qOne.le
    pt116 pt118 pt117 pt119 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private theorem check_1100000101 : CornerCheck form profiles criticalQ box_1100000101 :=
  cornerCheck_split box_1100000101 false check_11000001010 check_11000001011

private theorem check_110000010 : CornerCheck form profiles criticalQ box_110000010 :=
  cornerCheck_split box_110000010 true check_1100000100 check_1100000101

private def box_110000011 : RayRectangle := box_11000001.half false true

private def box_1100000110 : RayRectangle := box_110000011.half true false

private def pw470 := cornerPower qLo qHi (45127653/67108864:ℚ) (5331532926787,5331532926812) (by decide +kernel)

private def pw471 := cornerPower qLo qHi (34564123/67108864:ℚ) (3493704491865,3493704491893) (by decide +kernel)

private def pw472 := cornerPower qLo qHi (30369819/67108864:ℚ) (2846018270545,2846018270572) (by decide +kernel)

private def pw473 := cornerPower qLo qHi (24156133/67108864:ℚ) (1980017219889,1980017219914) (by decide +kernel)

private def pt120 : CornerPoint qLo qHi := ⟨pw41,pw294,![pw470,pw471,pw472,pw473]⟩

private theorem check_1100000110 : CornerCheck form profiles criticalQ box_1100000110 :=
  cornerCheck_leaf box_1100000110 qloPos qBounds.1 qBounds.2 qOne.le
    pt112 pt117 pt113 pt120 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private def box_1100000111 : RayRectangle := box_110000011.half true true

private def pw474 := cornerPower qLo qHi (46949949/67108864:ℚ) (5676770923803,5676770923827) (by decide +kernel)

private def pw475 := cornerPower qLo qHi (36936131/67108864:ℚ) (3881271964453,3881271964481) (by decide +kernel)

private def pw476 := cornerPower qLo qHi (28547523/67108864:ℚ) (2580142917794,2580142917821) (by decide +kernel)

private def pw477 := cornerPower qLo qHi (21784125/67108864:ℚ) (1680831943732,1680831943755) (by decide +kernel)

private def pt121 : CornerPoint qLo qHi := ⟨pw41,pw13,![pw474,pw475,pw476,pw477]⟩

private theorem check_1100000111 : CornerCheck form profiles criticalQ box_1100000111 :=
  cornerCheck_leaf box_1100000111 qloPos qBounds.1 qBounds.2 qOne.le
    pt117 pt119 pt120 pt121 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private theorem check_110000011 : CornerCheck form profiles criticalQ box_110000011 :=
  cornerCheck_split box_110000011 true check_1100000110 check_1100000111

private theorem check_11000001 : CornerCheck form profiles criticalQ box_11000001 :=
  cornerCheck_split box_11000001 false check_110000010 check_110000011

private theorem check_1100000 : CornerCheck form profiles criticalQ box_1100000 :=
  cornerCheck_split box_1100000 true check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half false true

private def box_11000010 : RayRectangle := box_1100001.half true false

private def box_110000100 : RayRectangle := box_11000010.half true false

private def box_1100001000 : RayRectangle := box_110000100.half false false

private def pw478 := cornerPower qLo qHi (82367199/134217728:ℚ) (4612112041732,4612112041759) (by decide +kernel)

private def pw479 := cornerPower qLo qHi (51850529/134217728:ℚ) (2214729209888,2214729209914) (by decide +kernel)

private def pw480 := cornerPower qLo qHi (77016353/134217728:ℚ) (4146334699127,4146334699154) (by decide +kernel)

private def pw481 := cornerPower qLo qHi (57201375/134217728:ℚ) (2587762874227,2587762874253) (by decide +kernel)

private def pt122 : CornerPoint qLo qHi := ⟨pw294,pw15,![pw478,pw479,pw480,pw481]⟩

private def pw482 := cornerPower qLo qHi (86011791/134217728:ℚ) (4939727571606,4939727571632) (by decide +kernel)

private def pw483 := cornerPower qLo qHi (56594545/134217728:ℚ) (2544386583234,2544386583260) (by decide +kernel)

private def pw484 := cornerPower qLo qHi (73371761/134217728:ℚ) (3839675698554,3839675698581) (by decide +kernel)

private def pw485 := cornerPower qLo qHi (52457359/134217728:ℚ) (2255951788610,2255951788636) (by decide +kernel)

private def pt123 : CornerPoint qLo qHi := ⟨pw294,pw62,![pw482,pw483,pw484,pw485]⟩

private theorem check_1100001000 : CornerCheck form profiles criticalQ box_1100001000 :=
  cornerCheck_leaf box_1100001000 qloPos qBounds.1 qBounds.2 qOne.le
    pt41 pt109 pt122 pt123 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap26Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_1100001001 : RayRectangle := box_110000100.half false true

private def pw486 := cornerPower qLo qHi (22264365/33554432:ℚ) (5219819053149,5219819053175) (by decide +kernel)

private def pw487 := cornerPower qLo qHi (13387219/33554432:ℚ) (2330803274613,2330803274639) (by decide +kernel)

private def pw488 := cornerPower qLo qHi (19678675/33554432:ℚ) (4292186061121,4292186061148) (by decide +kernel)

private def pw489 := cornerPower qLo qHi (11778605/33554432:ℚ) (1902774119254,1902774119278) (by decide +kernel)

private def pt124 : CornerPoint qLo qHi := ⟨pw13,pw62,![pw486,pw487,pw488,pw489]⟩

private theorem check_1100001001 : CornerCheck form profiles criticalQ box_1100001001 :=
  cornerCheck_leaf box_1100001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt122 pt123 pt43 pt124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_110000100 : CornerCheck form profiles criticalQ box_110000100 :=
  cornerCheck_split box_110000100 false check_1100001000 check_1100001001

private def box_110000101 : RayRectangle := box_11000010.half true true

private def box_1100001010 : RayRectangle := box_110000101.half false false

private def pw490 := cornerPower qLo qHi (89656383/134217728:ℚ) (5275566854314,5275566854339) (by decide +kernel)

private def pw491 := cornerPower qLo qHi (61338561/134217728:ℚ) (2890625420558,2890625420585) (by decide +kernel)

private def pw492 := cornerPower qLo qHi (69727169/134217728:ℚ) (3541801540678,3541801540706) (by decide +kernel)

private def pw493 := cornerPower qLo qHi (47713343/134217728:ℚ) (1941253873239,1941253873264) (by decide +kernel)

private def pt125 : CornerPoint qLo qHi := ⟨pw294,pw41,![pw490,pw491,pw492,pw493]⟩

private theorem check_1100001010 : CornerCheck form profiles criticalQ box_1100001010 :=
  cornerCheck_leaf box_1100001010 qloPos qBounds.1 qBounds.2 qOne.le
    pt109 pt113 pt123 pt125 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap26Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_1100001011 : RayRectangle := box_110000101.half false true

private def pw494 := cornerPower qLo qHi (23175513/33554432:ℚ) (5562422566903,5562422566928) (by decide +kernel)

private def pw495 := cornerPower qLo qHi (14573223/33554432:ℚ) (2666463520558,2666463520585) (by decide +kernel)

private def pw496 := cornerPower qLo qHi (18767527/33554432:ℚ) (3981493927557,3981493927585) (by decide +kernel)

private def pw497 := cornerPower qLo qHi (10592601/33554432:ℚ) (1608178835048,1608178835071) (by decide +kernel)

private def pt126 : CornerPoint qLo qHi := ⟨pw13,pw41,![pw494,pw495,pw496,pw497]⟩

private theorem check_1100001011 : CornerCheck form profiles criticalQ box_1100001011 :=
  cornerCheck_leaf box_1100001011 qloPos qBounds.1 qBounds.2 qOne.le
    pt123 pt125 pt124 pt126 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_110000101 : CornerCheck form profiles criticalQ box_110000101 :=
  cornerCheck_split box_110000101 false check_1100001010 check_1100001011

private theorem check_11000010 : CornerCheck form profiles criticalQ box_11000010 :=
  cornerCheck_split box_11000010 true check_110000100 check_110000101

private def box_11000011 : RayRectangle := box_1100001.half true true

private def box_110000110 : RayRectangle := box_11000011.half false false

private def box_1100001100 : RayRectangle := box_110000110.half true false

private def pw498 := cornerPower qLo qHi (93300975/134217728:ℚ) (5619489399722,5619489399747) (by decide +kernel)

private def pw499 := cornerPower qLo qHi (66082577/134217728:ℚ) (3252900082231,3252900082259) (by decide +kernel)

private def pw500 := cornerPower qLo qHi (42969327/134217728:ℚ) (1644357293768,1644357293791) (by decide +kernel)

private def pt127 : CornerPoint qLo qHi := ⟨pw294,pw294,![pw498,pw499,pw499,pw500]⟩

private theorem check_1100001100 : CornerCheck form profiles criticalQ box_1100001100 :=
  cornerCheck_leaf box_1100001100 qloPos qBounds.1 qBounds.2 qOne.le
    pt113 pt120 pt125 pt127 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap26Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private def box_1100001101 : RayRectangle := box_110000110.half true true

private def pw501 := cornerPower qLo qHi (96945567/134217728:ℚ) (5971362579652,5971362579676) (by decide +kernel)

private def pw502 := cornerPower qLo qHi (70826593/134217728:ℚ) (3630721714345,3630721714373) (by decide +kernel)

private def pw503 := cornerPower qLo qHi (62437985/134217728:ℚ) (2973173629352,2973173629379) (by decide +kernel)

private def pw504 := cornerPower qLo qHi (38225311/134217728:ℚ) (1366054947287,1366054947308) (by decide +kernel)

private def pt128 : CornerPoint qLo qHi := ⟨pw294,pw13,![pw501,pw502,pw503,pw504]⟩

private theorem check_1100001101 : CornerCheck form profiles criticalQ box_1100001101 :=
  cornerCheck_leaf box_1100001101 qloPos qBounds.1 qBounds.2 qOne.le
    pt120 pt121 pt127 pt128 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap26Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private theorem check_110000110 : CornerCheck form profiles criticalQ box_110000110 :=
  cornerCheck_split box_110000110 true check_1100001100 check_1100001101

private def box_110000111 : RayRectangle := box_11000011.half false true

private def box_1100001110 : RayRectangle := box_110000111.half true false

private def pw505 := cornerPower qLo qHi (24086661/33554432:ℚ) (5912998001948,5912998001971) (by decide +kernel)

private def pw506 := cornerPower qLo qHi (15759227/33554432:ℚ) (3018502667508,3018502667536) (by decide +kernel)

private def pw507 := cornerPower qLo qHi (17856379/33554432:ℚ) (3679503551110,3679503551138) (by decide +kernel)

private def pw508 := cornerPower qLo qHi (9406597/33554432:ℚ) (1332286743056,1332286743077) (by decide +kernel)

private def pt129 : CornerPoint qLo qHi := ⟨pw13,pw294,![pw505,pw506,pw507,pw508]⟩

private theorem check_1100001110 : CornerCheck form profiles criticalQ box_1100001110 :=
  cornerCheck_leaf box_1100001110 qloPos qBounds.1 qBounds.2 qOne.le
    pt125 pt127 pt126 pt129 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private def box_1100001111 : RayRectangle := box_110000111.half true true

private def pw509 := cornerPower qLo qHi (24997809/33554432:ℚ) (6271418741906,6271418741928) (by decide +kernel)

private def pw510 := cornerPower qLo qHi (16945231/33554432:ℚ) (3386396645556,3386396645584) (by decide +kernel)

private def pw511 := cornerPower qLo qHi (8220593/33554432:ℚ) (1076045946820,1076045946839) (by decide +kernel)

private def pt130 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw509,pw510,pw510,pw511]⟩

private theorem check_1100001111 : CornerCheck form profiles criticalQ box_1100001111 :=
  cornerCheck_leaf box_1100001111 qloPos qBounds.1 qBounds.2 qOne.le
    pt127 pt128 pt129 pt130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private theorem check_110000111 : CornerCheck form profiles criticalQ box_110000111 :=
  cornerCheck_split box_110000111 true check_1100001110 check_1100001111

private theorem check_11000011 : CornerCheck form profiles criticalQ box_11000011 :=
  cornerCheck_split box_11000011 false check_110000110 check_110000111

private theorem check_1100001 : CornerCheck form profiles criticalQ box_1100001 :=
  cornerCheck_split box_1100001 true check_11000010 check_11000011

private theorem check_110000 : CornerCheck form profiles criticalQ box_110000 :=
  cornerCheck_split box_110000 false check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half true true

private def box_1100010 : RayRectangle := box_110001.half false false

private def box_11000100 : RayRectangle := box_1100010.half true false

private def box_110001000 : RayRectangle := box_11000100.half false false

private def box_1100010000 : RayRectangle := box_110001000.half false false

private def box_11000100000 : RayRectangle := box_1100010000.half true false

private def pw512 := cornerPower qLo qHi (185951973/268435456:ℚ) (5588497031030,5588497031055) (by decide +kernel)

private def pw513 := cornerPower qLo qHi (166369563/268435456:ℚ) (4684882217176,4684882217203) (by decide +kernel)

private def pw514 := cornerPower qLo qHi (90872091/268435456:ℚ) (1796465200779,1796465200802) (by decide +kernel)

private def pw515 := cornerPower qLo qHi (93677285/268435456:ℚ) (1885151662399,1885151662423) (by decide +kernel)

private def pt131 : CornerPoint qLo qHi := ⟨pw80,pw340,![pw512,pw513,pw514,pw515]⟩

private theorem check_11000100000 : CornerCheck form profiles criticalQ box_11000100000 :=
  cornerCheck_leaf box_11000100000 qloPos qBounds.1 qBounds.2 qOne.le
    pt83 pt89 pt118 pt131 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap28Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private def box_11000100001 : RayRectangle := box_1100010000.half true true

private def box_110001000010 : RayRectangle := box_11000100001.half false false

private def pw516 := cornerPower qLo qHi (368858277/536870912:ℚ) (5516132915506,5516132915531) (by decide +kernel)

private def pw517 := cornerPower qLo qHi (335784795/536870912:ℚ) (4753030695817,4753030695843) (by decide +kernel)

private def pw518 := cornerPower qLo qHi (176401243/536870912:ℚ) (1713481722816,1713481722840) (by decide +kernel)

private def pw519 := cornerPower qLo qHi (192697509/536870912:ℚ) (1971067765632,1971067765656) (by decide +kernel)

private def pt132 : CornerPoint qLo qHi := ⟨pw97,pw340,![pw516,pw517,pw518,pw519]⟩

private def pw520 := cornerPower qLo qHi (383436645/536870912:ℚ) (5865649552434,5865649552459) (by decide +kernel)

private def pw521 := cornerPower qLo qHi (354760859/536870912:ℚ) (5185744050086,5185744050112) (by decide +kernel)

private def pw522 := cornerPower qLo qHi (161822875/536870912:ℚ) (1494527951004,1494527951026) (by decide +kernel)

private def pw523 := cornerPower qLo qHi (173721445/536870912:ℚ) (1672408307057,1672408307080) (by decide +kernel)

private def pt133 : CornerPoint qLo qHi := ⟨pw97,pw178,![pw520,pw521,pw522,pw523]⟩

private theorem check_110001000010 : CornerCheck form profiles criticalQ box_110001000010 :=
  cornerCheck_leaf box_110001000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt89 pt90 pt132 pt133 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap34Cap) (ey:=gap29Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private def box_110001000011 : RayRectangle := box_11000100001.half false true

private def pw524 := cornerPower qLo qHi (193241157/268435456:ℚ) (5939666448961,5939666448985) (by decide +kernel)

private def pw525 := cornerPower qLo qHi (175857595/268435456:ℚ) (5115358438066,5115358438092) (by decide +kernel)

private def pw526 := cornerPower qLo qHi (83582907/268435456:ℚ) (1573489998961,1573489998983) (by decide +kernel)

private def pw527 := cornerPower qLo qHi (84189253/268435456:ℚ) (1591620324651,1591620324674) (by decide +kernel)

private def pt134 : CornerPoint qLo qHi := ⟨pw80,pw178,![pw524,pw525,pw526,pw527]⟩

private theorem check_110001000011 : CornerCheck form profiles criticalQ box_110001000011 :=
  cornerCheck_leaf box_110001000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt132 pt133 pt131 pt134 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap35Cap) (ey:=gap29Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private theorem check_11000100001 : CornerCheck form profiles criticalQ box_11000100001 :=
  cornerCheck_split box_11000100001 false check_110001000010 check_110001000011

private theorem check_1100010000 : CornerCheck form profiles criticalQ box_1100010000 :=
  cornerCheck_split box_1100010000 true check_11000100000 check_11000100001

private def box_1100010001 : RayRectangle := box_110001000.half false true

private def box_11000100010 : RayRectangle := box_1100010001.half true false

private def pw528 := cornerPower qLo qHi (94498821/134217728:ℚ) (5734266569736,5734266569761) (by decide +kernel)

private def pw529 := cornerPower qLo qHi (81661947/134217728:ℚ) (4549678409488,4549678409515) (by decide +kernel)

private def pw530 := cornerPower qLo qHi (48107515/134217728:ℚ) (1966733564538,1966733564562) (by decide +kernel)

private def pw531 := cornerPower qLo qHi (44167173/134217728:ℚ) (1717601088121,1717601088144) (by decide +kernel)

private def pt135 : CornerPoint qLo qHi := ⟨pw62,pw340,![pw528,pw529,pw530,pw531]⟩

private theorem check_11000100010 : CornerCheck form profiles criticalQ box_11000100010 :=
  cornerCheck_leaf box_11000100010 qloPos qBounds.1 qBounds.2 qOne.le
    pt118 pt131 pt119 pt135 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap28Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private def box_11000100011 : RayRectangle := box_1100010001.half true true

private def pw532 := cornerPower qLo qHi (98143413/134217728:ℚ) (6088725107068,6088725107092) (by decide +kernel)

private def pw533 := cornerPower qLo qHi (86405963/134217728:ℚ) (4975655413309,4975655413335) (by decide +kernel)

private def pw534 := cornerPower qLo qHi (44462923/134217728:ℚ) (1735865908164,1735865908188) (by decide +kernel)

private def pw535 := cornerPower qLo qHi (39423157/134217728:ℚ) (1434522140905,1434522140926) (by decide +kernel)

private def pt136 : CornerPoint qLo qHi := ⟨pw62,pw178,![pw532,pw533,pw534,pw535]⟩

private theorem check_11000100011 : CornerCheck form profiles criticalQ box_11000100011 :=
  cornerCheck_leaf box_11000100011 qloPos qBounds.1 qBounds.2 qOne.le
    pt131 pt134 pt135 pt136 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap29Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private theorem check_1100010001 : CornerCheck form profiles criticalQ box_1100010001 :=
  cornerCheck_split box_1100010001 true check_11000100010 check_11000100011

private theorem check_110001000 : CornerCheck form profiles criticalQ box_110001000 :=
  cornerCheck_split box_110001000 false check_1100010000 check_1100010001

private def box_110001001 : RayRectangle := box_11000100.half false true

private def box_1100010010 : RayRectangle := box_110001001.half true false

private def pw536 := cornerPower qLo qHi (48772245/67108864:ℚ) (6029938461175,6029938461198) (by decide +kernel)

private def pw537 := cornerPower qLo qHi (39308139/67108864:ℚ) (4283683006062,4283683006089) (by decide +kernel)

private def pw538 := cornerPower qLo qHi (26725227/67108864:ℚ) (2324016977820,2324016977846) (by decide +kernel)

private def pw539 := cornerPower qLo qHi (19412117/67108864:ℚ) (1400134079875,1400134079896) (by decide +kernel)

private def pt137 : CornerPoint qLo qHi := ⟨pw41,pw340,![pw536,pw537,pw538,pw539]⟩

private theorem check_1100010010 : CornerCheck form profiles criticalQ box_1100010010 :=
  cornerCheck_leaf box_1100010010 qloPos qBounds.1 qBounds.2 qOne.le
    pt119 pt135 pt121 pt137 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap28Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private def box_1100010011 : RayRectangle := box_110001001.half true true

private def pw540 := cornerPower qLo qHi (50594541/67108864:ℚ) (6390911160713,6390911160735) (by decide +kernel)

private def pw541 := cornerPower qLo qHi (41680147/67108864:ℚ) (4700558738115,4700558738142) (by decide +kernel)

private def pw542 := cornerPower qLo qHi (24902931/67108864:ℚ) (2077911327825,2077911327850) (by decide +kernel)

private def pw543 := cornerPower qLo qHi (17040109/67108864:ℚ) (1138832641030,1138832641049) (by decide +kernel)

private def pt138 : CornerPoint qLo qHi := ⟨pw41,pw178,![pw540,pw541,pw542,pw543]⟩

private theorem check_1100010011 : CornerCheck form profiles criticalQ box_1100010011 :=
  cornerCheck_leaf box_1100010011 qloPos qBounds.1 qBounds.2 qOne.le
    pt135 pt136 pt137 pt138 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap29Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private theorem check_110001001 : CornerCheck form profiles criticalQ box_110001001 :=
  cornerCheck_split box_110001001 true check_1100010010 check_1100010011

private theorem check_11000100 : CornerCheck form profiles criticalQ box_11000100 :=
  cornerCheck_split box_11000100 false check_110001000 check_110001001

private def box_11000101 : RayRectangle := box_1100010.half true true

private def box_110001010 : RayRectangle := box_11000101.half false false

private def box_1100010100 : RayRectangle := box_110001010.half false false

private def box_11000101000 : RayRectangle := box_1100010100.half true false

private def box_110001010000 : RayRectangle := box_11000101000.half false false

private def pw544 := cornerPower qLo qHi (398015013/536870912:ℚ) (6223028033900,6223028033923) (by decide +kernel)

private def pw545 := cornerPower qLo qHi (373736923/536870912:ℚ) (5632215547695,5632215547719) (by decide +kernel)

private def pw546 := cornerPower qLo qHi (147244507/536870912:ℚ) (1286824422282,1286824422303) (by decide +kernel)

private def pw547 := cornerPower qLo qHi (154745381/536870912:ℚ) (1392260668135,1392260668157) (by decide +kernel)

private def pt139 : CornerPoint qLo qHi := ⟨pw97,pw362,![pw544,pw545,pw546,pw547]⟩

private theorem check_110001010000 : CornerCheck form profiles criticalQ box_110001010000 :=
  cornerCheck_leaf box_110001010000 qloPos qBounds.1 qBounds.2 qOne.le
    pt90 pt94 pt133 pt139 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap34Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_110001010001 : RayRectangle := box_11000101000.half false true

private def pw548 := cornerPower qLo qHi (200530341/268435456:ℚ) (6298671929487,6298671929509) (by decide +kernel)

private def pw549 := cornerPower qLo qHi (185345627/268435456:ℚ) (5559642158170,5559642158195) (by decide +kernel)

private def pw550 := cornerPower qLo qHi (76293723/268435456:ℚ) (1361614103753,1361614103774) (by decide +kernel)

private def pw551 := cornerPower qLo qHi (74701221/268435456:ℚ) (1316843089413,1316843089434) (by decide +kernel)

private def pt140 : CornerPoint qLo qHi := ⟨pw80,pw362,![pw548,pw549,pw550,pw551]⟩

private theorem check_110001010001 : CornerCheck form profiles criticalQ box_110001010001 :=
  cornerCheck_leaf box_110001010001 qloPos qBounds.1 qBounds.2 qOne.le
    pt133 pt139 pt134 pt140 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap35Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private theorem check_11000101000 : CornerCheck form profiles criticalQ box_11000101000 :=
  cornerCheck_split box_11000101000 false check_110001010000 check_110001010001

private def box_11000101001 : RayRectangle := box_1100010100.half true true

private def pw552 := cornerPower qLo qHi (207819525/268435456:ℚ) (6665393934543,6665393934565) (by decide +kernel)

private def pw553 := cornerPower qLo qHi (194833659/268435456:ℚ) (6017435313290,6017435313314) (by decide +kernel)

private def pw554 := cornerPower qLo qHi (69004539/268435456:ℚ) (1161266786239,1161266786259) (by decide +kernel)

private def pw555 := cornerPower qLo qHi (65213189/268435456:ℚ) (1061777469376,1061777469395) (by decide +kernel)

private def pt141 : CornerPoint qLo qHi := ⟨pw80,pw3,![pw552,pw553,pw554,pw555]⟩

private theorem check_11000101001 : CornerCheck form profiles criticalQ box_11000101001 :=
  cornerCheck_leaf box_11000101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt94 pt95 pt140 pt141 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_1100010100 : CornerCheck form profiles criticalQ box_1100010100 :=
  cornerCheck_split box_1100010100 true check_11000101000 check_11000101001

private def box_1100010101 : RayRectangle := box_110001010.half false true

private def box_11000101010 : RayRectangle := box_1100010101.half true false

private def pw556 := cornerPower qLo qHi (101788005/134217728:ℚ) (6450968995945,6450968995967) (by decide +kernel)

private def pw557 := cornerPower qLo qHi (91149979/134217728:ℚ) (5415540468752,5415540468778) (by decide +kernel)

private def pw558 := cornerPower qLo qHi (40818331/134217728:ℚ) (1515815282396,1515815282419) (by decide +kernel)

private def pw559 := cornerPower qLo qHi (34679141/134217728:ℚ) (1170716342421,1170716342441) (by decide +kernel)

private def pt142 : CornerPoint qLo qHi := ⟨pw62,pw362,![pw556,pw557,pw558,pw559]⟩

private theorem check_11000101010 : CornerCheck form profiles criticalQ box_11000101010 :=
  cornerCheck_leaf box_11000101010 qloPos qBounds.1 qBounds.2 qOne.le
    pt134 pt140 pt136 pt142 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_11000101011 : RayRectangle := box_1100010101.half true true

private def pw560 := cornerPower qLo qHi (105432597/134217728:ℚ) (6820881268978,6820881268998) (by decide +kernel)

private def pw561 := cornerPower qLo qHi (95893995/134217728:ℚ) (5869028238674,5869028238698) (by decide +kernel)

private def pw562 := cornerPower qLo qHi (37173739/134217728:ℚ) (1306973232583,1306973232604) (by decide +kernel)

private def pw563 := cornerPower qLo qHi (29935125/134217728:ℚ) (927241320070,927241320088) (by decide +kernel)

private def pt143 : CornerPoint qLo qHi := ⟨pw62,pw3,![pw560,pw561,pw562,pw563]⟩

private theorem check_11000101011 : CornerCheck form profiles criticalQ box_11000101011 :=
  cornerCheck_leaf box_11000101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt140 pt141 pt142 pt143 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_1100010101 : CornerCheck form profiles criticalQ box_1100010101 :=
  cornerCheck_split box_1100010101 true check_11000101010 check_11000101011

private theorem check_110001010 : CornerCheck form profiles criticalQ box_110001010 :=
  cornerCheck_split box_110001010 false check_1100010100 check_1100010101

private def box_110001011 : RayRectangle := box_11000101.half false true

private def pw564 := cornerPower qLo qHi (54239133/67108864:ℚ) (7135806044849,7135806044868) (by decide +kernel)

private def pw565 := cornerPower qLo qHi (46424163/67108864:ℚ) (5576340062703,5576340062728) (by decide +kernel)

private def pw566 := cornerPower qLo qHi (21258339/67108864:ℚ) (1616987213253,1616987213276) (by decide +kernel)

private def pw567 := cornerPower qLo qHi (12296093/67108864:ℚ) (678988520495,678988520510) (by decide +kernel)

private def pt144 : CornerPoint qLo qHi := ⟨pw41,pw3,![pw564,pw565,pw566,pw567]⟩

private theorem check_110001011 : CornerCheck form profiles criticalQ box_110001011 :=
  cornerCheck_leaf box_110001011 qloPos qBounds.1 qBounds.2 qOne.le
    pt136 pt143 pt138 pt144 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private theorem check_11000101 : CornerCheck form profiles criticalQ box_11000101 :=
  cornerCheck_split box_11000101 false check_110001010 check_110001011

private theorem check_1100010 : CornerCheck form profiles criticalQ box_1100010 :=
  cornerCheck_split box_1100010 true check_11000100 check_11000101

private def box_1100011 : RayRectangle := box_110001.half false true

private def box_11000110 : RayRectangle := box_1100011.half true false

private def pw568 := cornerPower qLo qHi (26820105/33554432:ℚ) (7011322131858,7011322131878) (by decide +kernel)

private def pw569 := cornerPower qLo qHi (19317239/33554432:ℚ) (4167909914112,4167909914139) (by decide +kernel)

private def pw570 := cornerPower qLo qHi (15122935/33554432:ℚ) (2827630102069,2827630102096) (by decide +kernel)

private def pw571 := cornerPower qLo qHi (5848585/33554432:ℚ) (627321829163,627321829178) (by decide +kernel)

private def pt145 : CornerPoint qLo qHi := ⟨pw13,pw178,![pw568,pw569,pw570,pw571]⟩

private theorem check_11000110 : CornerCheck form profiles criticalQ box_11000110 :=
  cornerCheck_leaf box_11000110 qloPos qBounds.1 qBounds.2 qOne.le
    pt121 pt138 pt130 pt145 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private def box_11000111 : RayRectangle := box_1100011.half true true

private def pw572 := cornerPower qLo qHi (28642401/33554432:ℚ) (7781242161545,7781242161561) (by decide +kernel)

private def pw573 := cornerPower qLo qHi (21689247/33554432:ℚ) (5007731328539,5007731328565) (by decide +kernel)

private def pw574 := cornerPower qLo qHi (13300639/33554432:ℚ) (2306956546248,2306956546274) (by decide +kernel)

private def pw575 := cornerPower qLo qHi (3476577/33554432:ℚ) (275073675214,275073675223) (by decide +kernel)

private def pt146 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw572,pw573,pw574,pw575]⟩

private theorem check_11000111 : CornerCheck form profiles criticalQ box_11000111 :=
  cornerCheck_leaf box_11000111 qloPos qBounds.1 qBounds.2 qOne.le
    pt138 pt144 pt145 pt146 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private theorem check_1100011 : CornerCheck form profiles criticalQ box_1100011 :=
  cornerCheck_split box_1100011 true check_11000110 check_11000111

private theorem check_110001 : CornerCheck form profiles criticalQ box_110001 :=
  cornerCheck_split box_110001 false check_1100010 check_1100011

private theorem check_11000 : CornerCheck form profiles criticalQ box_11000 :=
  cornerCheck_split box_11000 true check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half false true

private def box_110010 : RayRectangle := box_11001.half true false

private def box_1100100 : RayRectangle := box_110010.half true false

private def box_11001000 : RayRectangle := box_1100100.half false false

private def box_110010000 : RayRectangle := box_11001000.half true false

private def pw576 := cornerPower qLo qHi (47574399/67108864:ℚ) (5796904939533,5796904939557) (by decide +kernel)

private def pw577 := cornerPower qLo qHi (23728769/67108864:ℚ) (1924784068083,1924784068107) (by decide +kernel)

private def pw578 := cornerPower qLo qHi (44700289/67108864:ℚ) (5251729764963,5251729764989) (by decide +kernel)

private def pw579 := cornerPower qLo qHi (18214271/67108864:ℚ) (1265691345287,1265691345307) (by decide +kernel)

private def pt147 : CornerPoint qLo qHi := ⟨pw178,pw62,![pw576,pw577,pw578,pw579]⟩

private theorem check_110010000 : CornerCheck form profiles criticalQ box_110010000 :=
  cornerCheck_leaf box_110010000 qloPos qBounds.1 qBounds.2 qOne.le
    pt43 pt124 pt47 pt147 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_110010001 : RayRectangle := box_11001000.half true true

private def pw580 := cornerPower qLo qHi (49396695/67108864:ℚ) (6152760760896,6152760760919) (by decide +kernel)

private def pw581 := cornerPower qLo qHi (26100777/67108864:ℚ) (2238540491286,2238540491312) (by decide +kernel)

private def pw582 := cornerPower qLo qHi (42877993/67108864:ℚ) (4916463006831,4916463006857) (by decide +kernel)

private def pw583 := cornerPower qLo qHi (15842263/67108864:ℚ) (1014583233591,1014583233609) (by decide +kernel)

private def pt148 : CornerPoint qLo qHi := ⟨pw178,pw41,![pw580,pw581,pw582,pw583]⟩

private theorem check_110010001 : CornerCheck form profiles criticalQ box_110010001 :=
  cornerCheck_leaf box_110010001 qloPos qBounds.1 qBounds.2 qOne.le
    pt124 pt126 pt147 pt148 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_11001000 : CornerCheck form profiles criticalQ box_11001000 :=
  cornerCheck_split box_11001000 true check_110010000 check_110010001

private def box_11001001 : RayRectangle := box_1100100.half false true

private def pw584 := cornerPower qLo qHi (13110591/16777216:ℚ) (6764789354219,6764789354240) (by decide +kernel)

private def pw585 := cornerPower qLo qHi (5763777/16777216:ℚ) (1838896257732,1838896257756) (by decide +kernel)

private def pw586 := cornerPower qLo qHi (12055233/16777216:ℚ) (5922262967556,5922262967580) (by decide +kernel)

private def pw587 := cornerPower qLo qHi (2624831/16777216:ℚ) (528597140371,528597140385) (by decide +kernel)

private def pt149 : CornerPoint qLo qHi := ⟨pw3,pw41,![pw584,pw585,pw586,pw587]⟩

private theorem check_11001001 : CornerCheck form profiles criticalQ box_11001001 :=
  cornerCheck_leaf box_11001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt47 pt148 pt48 pt149 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_1100100 : CornerCheck form profiles criticalQ box_1100100 :=
  cornerCheck_split box_1100100 false check_11001000 check_11001001

private def box_1100101 : RayRectangle := box_110010.half true true

private def box_11001010 : RayRectangle := box_1100101.half false false

private def pw588 := cornerPower qLo qHi (53041287/67108864:ℚ) (6887648639767,6887648639787) (by decide +kernel)

private def pw589 := cornerPower qLo qHi (30844793/67108864:ℚ) (2916888219758,2916888219785) (by decide +kernel)

private def pw590 := cornerPower qLo qHi (39233401/67108864:ℚ) (4270781106358,4270781106386) (by decide +kernel)

private def pw591 := cornerPower qLo qHi (11098247/67108864:ℚ) (577180150872,577180150886) (by decide +kernel)

private def pt150 : CornerPoint qLo qHi := ⟨pw178,pw13,![pw588,pw589,pw590,pw591]⟩

private theorem check_11001010 : CornerCheck form profiles criticalQ box_11001010 :=
  cornerCheck_leaf box_11001010 qloPos qBounds.1 qBounds.2 qOne.le
    pt126 pt130 pt148 pt150 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_11001011 : RayRectangle := box_1100101.half false true

private def pw592 := cornerPower qLo qHi (14021739/16777216:ℚ) (7524936940966,7524936940983) (by decide +kernel)

private def pw593 := cornerPower qLo qHi (6949781/16777216:ℚ) (2473759881463,2473759881489) (by decide +kernel)

private def pw594 := cornerPower qLo qHi (11144085/16777216:ℚ) (5228667521132,5228667521158) (by decide +kernel)

private def pw595 := cornerPower qLo qHi (1438827/16777216:ℚ) (203846173439,203846173448) (by decide +kernel)

private def pt151 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw592,pw593,pw594,pw595]⟩

private theorem check_11001011 : CornerCheck form profiles criticalQ box_11001011 :=
  cornerCheck_leaf box_11001011 qloPos qBounds.1 qBounds.2 qOne.le
    pt148 pt150 pt149 pt151 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_1100101 : CornerCheck form profiles criticalQ box_1100101 :=
  cornerCheck_split box_1100101 false check_11001010 check_11001011

private theorem check_110010 : CornerCheck form profiles criticalQ box_110010 :=
  cornerCheck_split box_110010 true check_1100100 check_1100101

private def box_110011 : RayRectangle := box_11001.half true true

private def box_1100110 : RayRectangle := box_110011.half false false

private def pw596 := cornerPower qLo qHi (60330471/67108864:ℚ) (8447074167581,8447074167593) (by decide +kernel)

private def pw597 := cornerPower qLo qHi (40332825/67108864:ℚ) (4462015947767,4462015947794) (by decide +kernel)

private def pw598 := cornerPower qLo qHi (31944217/67108864:ℚ) (3083384466044,3083384466072) (by decide +kernel)

private def pw599 := cornerPower qLo qHi (1610215/67108864:ℚ) (27072324959,27072324963) (by decide +kernel)

private def pt152 : CornerPoint qLo qHi := ⟨pw178,pw3,![pw596,pw597,pw598,pw599]⟩

private theorem check_1100110 : CornerCheck form profiles criticalQ box_1100110 :=
  cornerCheck_leaf box_1100110 qloPos qBounds.1 qBounds.2 qOne.le
    pt130 pt146 pt150 pt152 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_1100111 : RayRectangle := box_110011.half false true

private def pw600 := cornerPower qLo qHi (15844035/16777216:ℚ) (9132867964557,9132867964565) (by decide +kernel)

private def pw601 := cornerPower qLo qHi (9321789/16777216:ℚ) (3939897069293,3939897069321) (by decide +kernel)

private def pw602 := cornerPower qLo qHi (933181/16777216:ℚ) (102627074594,102627074600) (by decide +kernel)

private def pt153 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw600,pw601,pw601,pw602]⟩

private theorem check_1100111 : CornerCheck form profiles criticalQ box_1100111 :=
  cornerCheck_leaf box_1100111 qloPos qBounds.1 qBounds.2 qOne.le
    pt150 pt152 pt151 pt153 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private theorem check_110011 : CornerCheck form profiles criticalQ box_110011 :=
  cornerCheck_split box_110011 false check_1100110 check_1100111

private theorem check_11001 : CornerCheck form profiles criticalQ box_11001 :=
  cornerCheck_split box_11001 true check_110010 check_110011

private theorem check_1100 : CornerCheck form profiles criticalQ box_1100 :=
  cornerCheck_split box_1100 false check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half true true

private def box_11010 : RayRectangle := box_1101.half false false

private def box_110100 : RayRectangle := box_11010.half true false

private def box_1101000 : RayRectangle := box_110100.half false false

private def box_11010000 : RayRectangle := box_1101000.half false false

private def box_110100000 : RayRectangle := box_11010000.half true false

private def pw603 := cornerPower qLo qHi (112721781/134217728:ℚ) (7583271544542,7583271544559) (by decide +kernel)

private def pw604 := cornerPower qLo qHi (105382027/134217728:ℚ) (6815696652965,6815696652985) (by decide +kernel)

private def pw605 := cornerPower qLo qHi (29884555/134217728:ℚ) (924759850464,924759850482) (by decide +kernel)

private def pw606 := cornerPower qLo qHi (20447093/134217728:ℚ) (506760809550,506760809563) (by decide +kernel)

private def pt154 : CornerPoint qLo qHi := ⟨pw62,pw391,![pw603,pw604,pw605,pw606]⟩

private theorem check_110100000 : CornerCheck form profiles criticalQ box_110100000 :=
  cornerCheck_leaf box_110100000 qloPos qBounds.1 qBounds.2 qOne.le
    pt95 pt101 pt143 pt154 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_110100001 : RayRectangle := box_11010000.half true true

private def pw607 := cornerPower qLo qHi (120010965/134217728:ℚ) (8375067738013,8375067738026) (by decide +kernel)

private def pw608 := cornerPower qLo qHi (114870059/134217728:ℚ) (7813609784898,7813609784914) (by decide +kernel)

private def pw609 := cornerPower qLo qHi (22595371/134217728:ℚ) (593705705417,593705705431) (by decide +kernel)

private def pw610 := cornerPower qLo qHi (10959061/134217728:ℚ) (188583150498,188583150506) (by decide +kernel)

private def pt155 : CornerPoint qLo qHi := ⟨pw62,pw200,![pw607,pw608,pw609,pw610]⟩

private theorem check_110100001 : CornerCheck form profiles criticalQ box_110100001 :=
  cornerCheck_leaf box_110100001 qloPos qBounds.1 qBounds.2 qOne.le
    pt101 pt102 pt154 pt155 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private theorem check_11010000 : CornerCheck form profiles criticalQ box_11010000 :=
  cornerCheck_split box_11010000 true check_110100000 check_110100001

private def box_11010001 : RayRectangle := box_1101000.half false true

private def box_110100010 : RayRectangle := box_11010001.half true false

private def pw611 := cornerPower qLo qHi (57883725/67108864:ℚ) (7910579408310,7910579408326) (by decide +kernel)

private def pw612 := cornerPower qLo qHi (51168179/67108864:ℚ) (6506137450711,6506137450732) (by decide +kernel)

private def pw613 := cornerPower qLo qHi (17613747/67108864:ℚ) (1200191904556,1200191904576) (by decide +kernel)

private def pw614 := cornerPower qLo qHi (7552077/67108864:ℚ) (313562929709,313562929719) (by decide +kernel)

private def pt156 : CornerPoint qLo qHi := ⟨pw41,pw391,![pw611,pw612,pw613,pw614]⟩

private theorem check_110100010 : CornerCheck form profiles criticalQ box_110100010 :=
  cornerCheck_leaf box_110100010 qloPos qBounds.1 qBounds.2 qOne.le
    pt143 pt154 pt144 pt156 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_110100011 : RayRectangle := box_11010001.half true true

private def pw615 := cornerPower qLo qHi (61528317/67108864:ℚ) (8714434790668,8714434790680) (by decide +kernel)

private def pw616 := cornerPower qLo qHi (55912195/67108864:ℚ) (7487808358746,7487808358763) (by decide +kernel)

private def pw617 := cornerPower qLo qHi (13969155/67108864:ℚ) (831139847977,831139847994) (by decide +kernel)

private def pw618 := cornerPower qLo qHi (2808061/67108864:ℚ) (65362691783,65362691788) (by decide +kernel)

private def pt157 : CornerPoint qLo qHi := ⟨pw41,pw200,![pw615,pw616,pw617,pw618]⟩

private theorem check_110100011 : CornerCheck form profiles criticalQ box_110100011 :=
  cornerCheck_leaf box_110100011 qloPos qBounds.1 qBounds.2 qOne.le
    pt154 pt155 pt156 pt157 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private theorem check_11010001 : CornerCheck form profiles criticalQ box_11010001 :=
  cornerCheck_split box_11010001 true check_110100010 check_110100011

private theorem check_1101000 : CornerCheck form profiles criticalQ box_1101000 :=
  cornerCheck_split box_1101000 false check_11010000 check_11010001

private def box_1101001 : RayRectangle := box_110100.half false true

private def pw619 := cornerPower qLo qHi (32286993/33554432:ℚ) (9407967190443,9407967190450) (by decide +kernel)

private def pw620 := cornerPower qLo qHi (26433263/33554432:ℚ) (6851714973170,6851714973190) (by decide +kernel)

private def pw621 := cornerPower qLo qHi (9656047/33554432:ℚ) (1388716866097,1388716866119) (by decide +kernel)

private def pw622 := cornerPower qLo qHi (1267439/33554432:ℚ) (55574962344,55574962349) (by decide +kernel)

private def pt158 : CornerPoint qLo qHi := ⟨pw13,pw200,![pw619,pw620,pw621,pw622]⟩

private theorem check_1101001 : CornerCheck form profiles criticalQ box_1101001 :=
  cornerCheck_leaf box_1101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt144 pt157 pt146 pt158 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private theorem check_110100 : CornerCheck form profiles criticalQ box_110100 :=
  cornerCheck_split box_110100 false check_1101000 check_1101001

private def box_110101 : RayRectangle := box_11010.half true true

private def box_1101010 : RayRectangle := box_110101.half false false

private def pw623 := cornerPower qLo qHi (68817501/67108864:ℚ) (10406536751691,10406536751697) (by decide +kernel)

private def pw624 := cornerPower qLo qHi (65400227/67108864:ℚ) (9599473610403,9599473610408) (by decide +kernel)

private def pw625 := cornerPower qLo qHi (6679971/67108864:ℚ) (258142289648,258142289657) (by decide +kernel)

private def pt159 : CornerPoint qLo qHi := ⟨pw41,pw0,![pw623,pw624,pw625,pw625]⟩

private theorem check_1101010 : CornerCheck form profiles criticalQ box_1101010 :=
  cornerCheck_leaf box_1101010 qloPos qBounds.1 qBounds.2 qOne.le
    pt102 pt104 pt157 pt159 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private def box_1101011 : RayRectangle := box_110101.half false true

private def pw626 := cornerPower qLo qHi (35931585/33554432:ℚ) (11145905627382,11145905627394) (by decide +kernel)

private def pw627 := cornerPower qLo qHi (31177279/33554432:ℚ) (8900638866951,8900638866961) (by decide +kernel)

private def pw628 := cornerPower qLo qHi (6011455/33554432:ℚ) (655235006422,655235006437) (by decide +kernel)

private def pt160 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw626,pw627,pw628,pw628]⟩

private theorem check_1101011 : CornerCheck form profiles criticalQ box_1101011 :=
  cornerCheck_leaf box_1101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt157 pt159 pt158 pt160 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_110101 : CornerCheck form profiles criticalQ box_110101 :=
  cornerCheck_split box_110101 false check_1101010 check_1101011

private theorem check_11010 : CornerCheck form profiles criticalQ box_11010 :=
  cornerCheck_split box_11010 true check_110100 check_110101

private def box_11011 : RayRectangle := box_1101.half false true

private def box_110110 : RayRectangle := box_11011.half true false

private def pw629 := cornerPower qLo qHi (17666331/16777216:ℚ) (10852882713761,10852882713770) (by decide +kernel)

private def pw630 := cornerPower qLo qHi (11693797/16777216:ℚ) (5643316277706,5643316277730) (by decide +kernel)

private def pw631 := cornerPower qLo qHi (7499493/16777216:ℚ) (2790985922671,2790985922698) (by decide +kernel)

private def pw632 := cornerPower qLo qHi (3305189/16777216:ℚ) (761678251212,761678251228) (by decide +kernel)

private def pt161 : CornerPoint qLo qHi := ⟨pw3,pw200,![pw629,pw630,pw631,pw632]⟩

private theorem check_110110 : CornerCheck form profiles criticalQ box_110110 :=
  cornerCheck_leaf box_110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt146 pt158 pt153 pt161 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_110111 : RayRectangle := box_11011.half true true

private def pw633 := cornerPower qLo qHi (19488627/16777216:ℚ) (12680015844870,12680015844893) (by decide +kernel)

private def pw634 := cornerPower qLo qHi (14065805/16777216:ℚ) (7562453452184,7562453452201) (by decide +kernel)

private def pw635 := cornerPower qLo qHi (5677197/16777216:ℚ) (1795307914582,1795307914606) (by decide +kernel)

private def pt162 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw633,pw634,pw635,pw635]⟩

private theorem check_110111 : CornerCheck form profiles criticalQ box_110111 :=
  cornerCheck_leaf box_110111 qloPos qBounds.1 qBounds.2 qOne.le
    pt158 pt160 pt161 pt162 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_11011 : CornerCheck form profiles criticalQ box_11011 :=
  cornerCheck_split box_11011 true check_110110 check_110111

private theorem check_1101 : CornerCheck form profiles criticalQ box_1101 :=
  cornerCheck_split box_1101 false check_11010 check_11011

private theorem check_110 : CornerCheck form profiles criticalQ box_110 :=
  cornerCheck_split box_110 true check_1100 check_1101

private def box_111 : RayRectangle := box_11.half false true

private def box_1110 : RayRectangle := box_111.half true false

private def box_11100 : RayRectangle := box_1110.half true false

private def box_111000 : RayRectangle := box_11100.half false false

private def pw636 := cornerPower qLo qHi (31089147/33554432:ℚ) (8860793646845,8860793646855) (by decide +kernel)

private def pw637 := cornerPower qLo qHi (10853893/33554432:ℚ) (1671505758124,1671505758147) (by decide +kernel)

private def pw638 := cornerPower qLo qHi (27631109/33554432:ℚ) (7350314401052,7350314401070) (by decide +kernel)

private def pw639 := cornerPower qLo qHi (2465285/33554432:ℚ) (159528524295,159528524302) (by decide +kernel)

private def pt163 : CornerPoint qLo qHi := ⟨pw200,pw13,![pw636,pw637,pw638,pw639]⟩

private theorem check_111000 : CornerCheck form profiles criticalQ box_111000 :=
  cornerCheck_leaf box_111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt48 pt151 pt53 pt163 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_111001 : RayRectangle := box_11100.half false true

private def pw640 := cornerPower qLo qHi (1066713/1048576:ℚ) (10275531263171,10275531263176) (by decide +kernel)

private def pw641 := cornerPower qLo qHi (244007/1048576:ℚ) (991757524824,991757524843) (by decide +kernel)

private def pw642 := cornerPower qLo qHi (1030439/1048576:ℚ) (9727242596305,9727242596310) (by decide +kernel)

private def pt164 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw640,pw641,pw642,pw641]⟩

private theorem check_111001 : CornerCheck form profiles criticalQ box_111001 :=
  cornerCheck_leaf box_111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt53 pt163 pt54 pt164 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private theorem check_11100 : CornerCheck form profiles criticalQ box_11100 :=
  cornerCheck_split box_11100 false check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half true true

private def pw643 := cornerPower qLo qHi (2361213/2097152:ℚ) (12067961067680,12067961067698) (by decide +kernel)

private def pw644 := cornerPower qLo qHi (784515/2097152:ℚ) (2104629200177,2104629200202) (by decide +kernel)

private def pw645 := cornerPower qLo qHi (1833091/2097152:ℚ) (8079146175375,8079146175390) (by decide +kernel)

private def pt165 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw643,pw644,pw645,pw644]⟩

private theorem check_11101 : CornerCheck form profiles criticalQ box_11101 :=
  cornerCheck_leaf box_11101 qloPos qBounds.1 qBounds.2 qOne.le
    pt151 pt153 pt164 pt165 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private theorem check_1110 : CornerCheck form profiles criticalQ box_1110 :=
  cornerCheck_split box_1110 true check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half true true

private def pw646 := cornerPower qLo qHi (2816787/2097152:ℚ) (15961433468351,15961433468404) (by decide +kernel)

private def pw647 := cornerPower qLo qHi (1377517/2097152:ℚ) (5136793793766,5136793793792) (by decide +kernel)

private def pt166 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw646,pw647,pw647,pw647]⟩

private theorem check_1111 : CornerCheck form profiles criticalQ box_1111 :=
  cornerCheck_leaf box_1111 qloPos qBounds.1 qBounds.2 qOne.le
    pt153 pt162 pt165 pt166 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_111 : CornerCheck form profiles criticalQ box_111 :=
  cornerCheck_split box_111 true check_1110 check_1111

private theorem check_11 : CornerCheck form profiles criticalQ box_11 :=
  cornerCheck_split box_11 false check_110 check_111

private theorem check_1 : CornerCheck form profiles criticalQ box_1 :=
  cornerCheck_split box_1 false check_10 check_11

private theorem check_root : CornerCheck form profiles criticalQ box_root :=
  cornerCheck_split box_root true check_0 check_1

def weights : Fin 6 → Fin 4 → ℚ := ![![(7/20:ℚ), (27/80:ℚ), (3/16:ℚ), (1/8:ℚ)], ![(7/20:ℚ), (21/80:ℚ), (21/80:ℚ), (1/8:ℚ)], ![(7/20:ℚ), (21/80:ℚ), (3/16:ℚ), (1/5:ℚ)], ![(11/40:ℚ), (27/80:ℚ), (21/80:ℚ), (1/8:ℚ)], ![(11/40:ℚ), (27/80:ℚ), (3/16:ℚ), (1/5:ℚ)], ![(11/40:ℚ), (21/80:ℚ), (21/80:ℚ), (1/5:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(292143257/1000000000:ℚ), (44136353/125000000:ℚ), (354765919/1000000000:ℚ)], ![(327922867/1000000000:ℚ), (327922867/1000000000:ℚ), (172077133/500000000:ℚ)], ![(320111897/1000000000:ℚ), (335847377/1000000000:ℚ), (172020363/500000000:ℚ)], ![(163156769/500000000:ℚ), (170565973/500000000:ℚ), (83138629/250000000:ℚ)], ![(39578947/125000000:ℚ), (346081941/1000000000:ℚ), (337286483/1000000000:ℚ)], ![(335014151/1000000000:ℚ), (66343351/200000000:ℚ), (166634547/500000000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) (j : Fin 6) :
    RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 2 x y) (cornerShift 2 center x y) := by
  have hX : box_root.horizontal.Contains x := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hx
  have hY : box_root.vertical.Contains y := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hy
  have H := check_root x y hX hY
  have Hv := List.forall_iff_forall_mem.mp H (profiles.get j) (List.get_mem _ _)
  apply rayBudget_of_corner
  fin_cases j <;> exact Hv

end HlawkaCentralCornerChart2
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaHigherCornerChart2

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

def center : Fin 3 → ℚ := ![(1659925/4194304:ℚ), (1289305/4194304:ℚ), (351913/4194304:ℚ)]

private def form : CornerChart := cornerChartOf 2 center

private def profiles : List CornerProfile := [
  cornerProfileOf 2 ![(23/50:ℚ), (13/50:ℚ), (4/25:ℚ), (3/25:ℚ)] ![(67563823/250000000:ℚ), (69696627/200000000:ℚ), (381261573/1000000000:ℚ)],
  cornerProfileOf 2 ![(23/50:ℚ), (9/50:ℚ), (6/25:ℚ), (3/25:ℚ)] ![(331332509/1000000000:ℚ), (289037063/1000000000:ℚ), (94907607/250000000:ℚ)],
  cornerProfileOf 2 ![(23/50:ℚ), (9/50:ℚ), (4/25:ℚ), (1/5:ℚ)] ![(328487623/1000000000:ℚ), (345879547/1000000000:ℚ), (32563283/100000000:ℚ)],
  cornerProfileOf 2 ![(19/50:ℚ), (13/50:ℚ), (6/25:ℚ), (3/25:ℚ)] ![(313592571/1000000000:ℚ), (162419981/500000000:ℚ), (361567467/1000000000:ℚ)],
  cornerProfileOf 2 ![(19/50:ℚ), (13/50:ℚ), (4/25:ℚ), (1/5:ℚ)] ![(39761161/125000000:ℚ), (86642919/250000000:ℚ), (83834759/250000000:ℚ)],
  cornerProfileOf 2 ![(19/50:ℚ), (9/50:ℚ), (6/25:ℚ), (1/5:ℚ)] ![(340913947/1000000000:ℚ), (326803641/1000000000:ℚ), (83070603/250000000:ℚ)]
]

private theorem hp : profiles.Forall (fun p => p.Nonneg) := by decide +kernel

private theorem qloPos : 0 < qLo := by norm_num [qLo]

private theorem qhiTwo : qHi < 2 := by norm_num [qHi]

private theorem qBounds : (qLo:ℝ) ≤ criticalQ ∧ criticalQ ≤ (qHi:ℝ) :=
  criticalQ_tight_rational_bounds

private theorem qOne : 1 < criticalQ :=
  (show (1:ℝ) < (qLo:ℝ) by norm_num [qLo]).trans_le qBounds.1

private theorem qTwo : criticalQ ≤ 2 :=
  qBounds.2.trans (by norm_num [qHi])

private def box_root : RayRectangle := RayRectangle.root

private def box_0 : RayRectangle := box_root.half true false

private def box_00 : RayRectangle := box_0.half false false

private def box_000 : RayRectangle := box_00.half true false

private def box_0000 : RayRectangle := box_000.half false false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (1596987/8388608:ℚ) (721458261230,721458261246) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (15180229/8388608:ℚ) (25601652050598,25601652050763) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw1,pw2]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (288975/16777216:ℚ) (16008426271,16008426274) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (8677583/16777216:ℚ) (3517157059456,3517157059484) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (24876849/16777216:ℚ) (18670167371237,18670167371319) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw4,pw6]⟩

private def pw7 := cornerPower qLo qHi (659595/16777216:ℚ) (59214255798,59214255803) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (9048203/16777216:ℚ) (3758203758772,3758203758800) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (24506229/16777216:ℚ) (18231232385092,18231232385169) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw7,pw8,pw9]⟩

private def pw10 := cornerPower qLo qHi (561351/4194304:ℚ) (412718073386,412718073398) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (1535801/4194304:ℚ) (2034423212932,2034423212957) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (4755655/4194304:ℚ) (12202825368645,12202825368665) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw11,pw12]⟩

private def pw13 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw14 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap0Cap : ℚ := cornerSeparatedError qHi (-1:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentGapBound criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0000 : CornerCheck form profiles criticalQ box_0000 :=
  cornerCheck_leaf box_0000 qloPos qBounds.1 qBounds.2 qOne.le
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_0001 : RayRectangle := box_000.half false true

private def pw15 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw16 := cornerPower qLo qHi (58587/524288:ℚ) (310086149735,310086149745) (by decide +kernel)

private def pw17 := cornerPower qLo qHi (465701/524288:ℚ) (8287689573572,8287689573586) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (582875/524288:ℚ) (11828155067829,11828155067845) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw16,pw16,pw17,pw18]⟩

private def pw19 := cornerPower qLo qHi (4779783/16777216:ℚ) (1366788699690,1366788699711) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (3608825/16777216:ℚ) (875525539438,875525539455) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (11997433/16777216:ℚ) (5877321313549,5877321313573) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (13168391/16777216:ℚ) (6812119532139,6812119532160) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw19,pw20,pw21,pw22]⟩

private def gap1Cap : ℚ := pw13.cert.values.hi

private theorem gap1 : MomentGapBound criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentGapBound_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0001 : CornerCheck form profiles criticalQ box_0001 :=
  cornerCheck_leaf box_0001 qloPos qBounds.1 qBounds.2 qOne.le
    pt2 pt3 pt4 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private theorem check_000 : CornerCheck form profiles criticalQ box_000 :=
  cornerCheck_split box_000 false check_0000 check_0001

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half false false

private def pw23 := cornerPower qLo qHi (327003/2097152:ℚ) (525788838124,525788838137) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (1770149/2097152:ℚ) (7643898756461,7643898756478) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (2424155/2097152:ℚ) (12581790366390,12581790366413) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw23,pw24,pw23,pw25]⟩

private def pw26 := cornerPower qLo qHi (5150403/16777216:ℚ) (1538531948430,1538531948452) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (11626813/16777216:ℚ) (5592166928477,5592166928502) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (3238205/16777216:ℚ) (737357551536,737357551552) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (13539011/16777216:ℚ) (7118488028295,7118488028314) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw26,pw27,pw28,pw29]⟩

private theorem check_0010 : CornerCheck form profiles criticalQ box_0010 :=
  cornerCheck_leaf box_0010 qloPos qBounds.1 qBounds.2 qOne.le
    pt1 pt6 pt3 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_0011 : RayRectangle := box_001.half false true

private def box_00110 : RayRectangle := box_0011.half true false

private def box_001100 : RayRectangle := box_00110.half false false

private def pw30 := cornerPower qLo qHi (7395807/33554432:ℚ) (910024694254,910024694272) (by decide +kernel)

private def pw31 := cornerPower qLo qHi (17770017/33554432:ℚ) (3651337736089,3651337736117) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (9381409/33554432:ℚ) (1326636886053,1326636886074) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (32561631/33554432:ℚ) (9535119919017,9535119919023) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw30,pw31,pw32,pw33]⟩

private def pw34 := cornerPower qLo qHi (7025187/33554432:ℚ) (838812012576,838812012593) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (9752029/33554432:ℚ) (1410659168143,1410659168165) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (18140637/33554432:ℚ) (3772773236816,3772773236843) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (32191011/33554432:ℚ) (9363677866546,9363677866554) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw34,pw35,pw36,pw37]⟩

private def pw38 := cornerPower qLo qHi (4965093/16777216:ℚ) (1451722819734,1451722819756) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (7617819/16777216:ℚ) (2861102406333,2861102406360) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (13353701/16777216:ℚ) (6964682028740,6964682028760) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw38,pw39,pw39,pw40]⟩

private def pw41 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw42 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap2Cap : ℚ := cornerSeparatedError qHi (-1/2:ℚ) (-1/4:ℚ) pw42.cert.values.hi

private theorem gap2 : MomentGapBound criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentGapBound_rational_separated pw42 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_001100 : CornerCheck form profiles criticalQ box_001100 :=
  cornerCheck_leaf box_001100 qloPos qBounds.1 qBounds.2 qOne.le
    pt3 pt8 pt9 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_001101 : RayRectangle := box_00110.half false true

private def pw43 := cornerPower qLo qHi (12464565/33554432:ℚ) (2081377210408,2081377210433) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (12701259/33554432:ℚ) (2144368291140,2144368291165) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (21089867/33554432:ℚ) (4790171057653,4790171057679) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (20853173/33554432:ℚ) (4705242596732,4705242596758) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw15,pw13,![pw43,pw44,pw45,pw46]⟩

private def gap3Cap : ℚ := pw41.cert.values.hi

private theorem gap3 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentGapBound_rational_uniform pw41 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_001101 : CornerCheck form profiles criticalQ box_001101 :=
  cornerCheck_leaf box_001101 qloPos qBounds.1 qBounds.2 qOne.le
    pt9 pt10 pt5 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private theorem check_00110 : CornerCheck form profiles criticalQ box_00110 :=
  cornerCheck_split box_00110 false check_001100 check_001101

private def box_00111 : RayRectangle := box_0011.half true true

private def box_001110 : RayRectangle := box_00111.half false false

private def pw47 := cornerPower qLo qHi (12835185/33554432:ℚ) (2180316053494,2180316053519) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (20719247/33554432:ℚ) (4657437248687,4657437248714) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (12330639/33554432:ℚ) (2046043555562,2046043555587) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (21223793/33554432:ℚ) (4838473183502,4838473183529) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw13,pw15,![pw47,pw48,pw49,pw50]⟩

private theorem check_001110 : CornerCheck form profiles criticalQ box_001110 :=
  cornerCheck_leaf box_001110 qloPos qBounds.1 qBounds.2 qOne.le
    pt8 pt7 pt10 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_001111 : RayRectangle := box_00111.half false true

private def box_0011110 : RayRectangle := box_001111.half false false

private def pw51 := cornerPower qLo qHi (22394751/67108864:ℚ) (1756117373205,1756117373228) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (27936897/67108864:ℚ) (2493219672857,2493219672884) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (36325505/67108864:ℚ) (3780065775230,3780065775258) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (47560575/67108864:ℚ) (5794235385770,5794235385794) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw41,pw13,![pw51,pw52,pw53,pw54]⟩

private def pw55 := cornerPower qLo qHi (28204749/67108864:ℚ) (2531213305425,2531213305452) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (38904115/67108864:ℚ) (4214108269291,4214108269319) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (30515507/67108864:ℚ) (2867687664678,2867687664705) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (36593357/67108864:ℚ) (3824338499485,3824338499513) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw41,pw15,![pw55,pw56,pw57,pw58]⟩

private def pw59 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw60 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap4Cap : ℚ := cornerSeparatedError qHi (-1/4:ℚ) (-1/8:ℚ) pw60.cert.values.hi

private theorem gap4 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentGapBound_rational_separated pw60 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0011110 : CornerCheck form profiles criticalQ box_0011110 :=
  cornerCheck_leaf box_0011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt10 pt12 pt13 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_0011111 : RayRectangle := box_001111.half false true

private def box_00111110 : RayRectangle := box_0011111.half true false

private def pw61 := cornerPower qLo qHi (12649875/33554432:ℚ) (2130634671021,2130634671046) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (16710253/33554432:ℚ) (3312271063191,3312271063219) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (21038483/33554432:ℚ) (4771686273466,4771686273493) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw41,pw41,![pw61,pw62,pw62,pw63]⟩

private def pw64 := cornerPower qLo qHi (27834129/67108864:ℚ) (2478698840184,2478698840210) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (30886127/67108864:ℚ) (2923085976225,2923085976252) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (39274735/67108864:ℚ) (4277914752555,4277914752583) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (36222737/67108864:ℚ) (3763130005358,3763130005386) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw15,pw41,![pw64,pw65,pw66,pw67]⟩

private def gap5Cap : ℚ := pw59.cert.values.hi

private theorem gap5 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentGapBound_rational_uniform pw59 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_00111110 : CornerCheck form profiles criticalQ box_00111110 :=
  cornerCheck_leaf box_00111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt13 pt15 pt11 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_00111111 : RayRectangle := box_0011111.half true true

private def box_001111110 : RayRectangle := box_00111111.half false false

private def pw68 := cornerPower qLo qHi (53133879/134217728:ℚ) (2302238380484,2302238380510) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (64306633/134217728:ℚ) (3115435152618,3115435152645) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (72695241/134217728:ℚ) (3783713993135,3783713993162) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (78299703/134217728:ℚ) (4256375102180,4256375102207) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw59,pw41,![pw68,pw69,pw70,pw71]⟩

private def pw72 := cornerPower qLo qHi (58943877/134217728:ℚ) (2713813964782,2713813964809) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (75273851/134217728:ℚ) (3998634494564,3998634494591) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (66885243/134217728:ℚ) (3315745725820,3315745725848) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (67332485/134217728:ℚ) (3350955256425,3350955256453) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw59,pw15,![pw72,pw73,pw74,pw75]⟩

private def pw76 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw77 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap6Cap : ℚ := cornerSeparatedError qHi (-1/8:ℚ) (-1/16:ℚ) pw77.cert.values.hi

private theorem gap6 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentGapBound_rational_separated pw77 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_001111110 : CornerCheck form profiles criticalQ box_001111110 :=
  cornerCheck_leaf box_001111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt15 pt14 pt17 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_001111111 : RayRectangle := box_00111111.half false true

private def box_0011111110 : RayRectangle := box_001111111.half true false

private def pw78 := cornerPower qLo qHi (28019439/67108864:ℚ) (2504905281648,2504905281674) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (34895121/67108864:ℚ) (3546880790113,3546880790141) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (36408047/67108864:ℚ) (3793688692580,3793688692608) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw59,pw59,![pw78,pw79,pw79,pw80]⟩

private def pw81 := cornerPower qLo qHi (58573257/134217728:ℚ) (2686818605869,2686818605896) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (67255863/134217728:ℚ) (3344913379605,3344913379633) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (75644471/134217728:ℚ) (4029883770218,4029883770245) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (66961865/134217728:ℚ) (3321768115475,3321768115503) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw15,pw59,![pw81,pw82,pw83,pw84]⟩

private def gap7Cap : ℚ := pw76.cert.values.hi

private theorem gap7 : MomentGapBound criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentGapBound_rational_uniform pw76 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0011111110 : CornerCheck form profiles criticalQ box_0011111110 :=
  cornerCheck_leaf box_0011111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt17 pt19 pt16 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_0011111111 : RayRectangle := box_001111111.half true true

private def pw85 := cornerPower qLo qHi (3842391/8388608:ℚ) (2901066542984,2901066543011) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (4546217/8388608:ℚ) (3787363509734,3787363509761) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw85,pw86,pw86,pw85]⟩

private theorem check_0011111111 : CornerCheck form profiles criticalQ box_0011111111 :=
  cornerCheck_leaf box_0011111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt19 pt18 pt20 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private theorem check_001111111 : CornerCheck form profiles criticalQ box_001111111 :=
  cornerCheck_split box_001111111 true check_0011111110 check_0011111111

private theorem check_00111111 : CornerCheck form profiles criticalQ box_00111111 :=
  cornerCheck_split box_00111111 false check_001111110 check_001111111

private theorem check_0011111 : CornerCheck form profiles criticalQ box_0011111 :=
  cornerCheck_split box_0011111 true check_00111110 check_00111111

private theorem check_001111 : CornerCheck form profiles criticalQ box_001111 :=
  cornerCheck_split box_001111 false check_0011110 check_0011111

private theorem check_00111 : CornerCheck form profiles criticalQ box_00111 :=
  cornerCheck_split box_00111 false check_001110 check_001111

private theorem check_0011 : CornerCheck form profiles criticalQ box_0011 :=
  cornerCheck_split box_0011 true check_00110 check_00111

private theorem check_001 : CornerCheck form profiles criticalQ box_001 :=
  cornerCheck_split box_001 false check_0010 check_0011

private theorem check_00 : CornerCheck form profiles criticalQ box_00 :=
  cornerCheck_split box_00 true check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half true false

private def box_0100 : RayRectangle := box_010.half false false

private def pw87 := cornerPower qLo qHi (4409163/16777216:ℚ) (1202666552068,1202666552088) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (20756661/16777216:ℚ) (14012322495632,14012322495667) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (12797771/16777216:ℚ) (6510754126894,6510754126915) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw87,pw87,pw88,pw89]⟩

private def pw90 := cornerPower qLo qHi (3657081/8388608:ℚ) (2682460510182,2682460510208) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (537223/8388608:ℚ) (128319099198,128319099204) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (8925831/8388608:ℚ) (11033889308276,11033889308287) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw90,pw91,pw92,pw90]⟩

private def gap8Cap : ℚ := pw13.cert.values.hi

private theorem gap8 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentGapBound_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0100 : CornerCheck form profiles criticalQ box_0100 :=
  cornerCheck_leaf box_0100 qloPos qBounds.1 qBounds.2 qOne.le
    pt4 pt5 pt22 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_0101 : RayRectangle := box_010.half false true

private def pw93 := cornerPower qLo qHi (3471771/8388608:ℚ) (2470240986215,2470240986241) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (13305445/8388608:ℚ) (20774501002911,20774501003016) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw93,pw93,pw94,pw93]⟩

private def pw95 := cornerPower qLo qHi (9848541/16777216:ℚ) (4298551135359,4298551135386) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (1459933/16777216:ℚ) (208605817378,208605817387) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (23705891/16777216:ℚ) (17296592102474,17296592102541) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw95,pw96,pw97,pw96]⟩

private def gap9Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap9 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0101 : CornerCheck form profiles criticalQ box_0101 :=
  cornerCheck_leaf box_0101 qloPos qBounds.1 qBounds.2 qOne.le
    pt22 pt23 pt24 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private theorem check_010 : CornerCheck form profiles criticalQ box_010 :=
  cornerCheck_split box_010 false check_0100 check_0101

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def box_011000 : RayRectangle := box_01100.half false false

private def pw98 := cornerPower qLo qHi (12093945/33554432:ℚ) (1984144528512,1984144528537) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (4683271/33554432:ℚ) (441102089048,441102089060) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (29849095/33554432:ℚ) (8307191634368,8307191634381) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (20482553/33554432:ℚ) (4573390009789,4573390009816) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw98,pw99,pw100,pw101]⟩

private def pw102 := cornerPower qLo qHi (468717/1048576:ℚ) (2790973535741,2790973535768) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (317715/1048576:ℚ) (1506948353113,1506948353135) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (842003/1048576:ℚ) (7062766171643,7062766171663) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw102,pw103,pw104,pw102]⟩

private def gap10Cap : ℚ := pw41.cert.values.hi

private theorem gap10 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentGapBound_rational_uniform pw41 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_011000 : CornerCheck form profiles criticalQ box_011000 :=
  cornerCheck_leaf box_011000 qloPos qBounds.1 qBounds.2 qOne.le
    pt5 pt11 pt26 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_011001 : RayRectangle := box_01100.half false true

private def pw105 := cornerPower qLo qHi (17533323/33554432:ℚ) (3574553507374,3574553507402) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (7632501/33554432:ℚ) (956615747277,956615747295) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (32798325/33554432:ℚ) (9645209872684,9645209872690) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (9144715/33554432:ℚ) (1273979150432,1273979150453) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw105,pw106,pw107,pw108]⟩

private def gap11Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (1/2:ℚ) pw42.cert.values.hi

private theorem gap11 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentGapBound_rational_separated pw42 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_011001 : CornerCheck form profiles criticalQ box_011001 :=
  cornerCheck_leaf box_011001 qloPos qBounds.1 qBounds.2 qOne.le
    pt26 pt27 pt23 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private theorem check_01100 : CornerCheck form profiles criticalQ box_01100 :=
  cornerCheck_split box_01100 false check_011000 check_011001

private def box_01101 : RayRectangle := box_0110.half true true

private def box_011010 : RayRectangle := box_01101.half false false

private def box_0110100 : RayRectangle := box_011010.half false false

private def box_01101000 : RayRectangle := box_0110100.half true false

private def pw109 := cornerPower qLo qHi (27463509/67108864:ℚ) (2426591827438,2426591827464) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (22868139/67108864:ℚ) (1815316129283,1815316129306) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (48033963/67108864:ℚ) (5885909350470,5885909350494) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (35852117/67108864:ℚ) (3702286764106,3702286764134) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw41,pw13,![pw109,pw110,pw111,pw112]⟩

private def pw113 := cornerPower qLo qHi (7592127/16777216:ℚ) (2845823550043,2845823550070) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (7087937/16777216:ℚ) (2552154474476,2552154474502) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (11282241/16777216:ℚ) (5331778417305,5331778417330) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw41,pw41,![pw113,pw114,pw115,pw113]⟩

private def gap12Cap : ℚ := pw59.cert.values.hi

private theorem gap12 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentGapBound_rational_uniform pw59 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_01101000 : CornerCheck form profiles criticalQ box_01101000 :=
  cornerCheck_leaf box_01101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt11 pt16 pt29 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_01101001 : RayRectangle := box_0110100.half true true

private def box_011010010 : RayRectangle := box_01101001.half false false

private def box_0110100100 : RayRectangle := box_011010010.half true false

private def pw116 := cornerPower qLo qHi (58202637/134217728:ℚ) (2659922981400,2659922981427) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (59237875/134217728:ℚ) (2735299066073,2735299066100) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (84403699/134217728:ℚ) (4794152400063,4794152400090) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (66591245/134217728:ℚ) (3292675319681,3292675319708) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw59,pw41,![pw116,pw117,pw118,pw119]⟩

private def pw120 := cornerPower qLo qHi (15276909/33554432:ℚ) (2873396048324,2873396048351) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (16180371/33554432:ℚ) (3147349944746,3147349944774) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (20374675/33554432:ℚ) (4535271490992,4535271491019) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw59,pw59,![pw120,pw121,pw122,pw120]⟩

private def gap13Cap : ℚ := pw76.cert.values.hi

private theorem gap13 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentGapBound_rational_uniform pw76 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110100100 : CornerCheck form profiles criticalQ box_0110100100 :=
  cornerCheck_leaf box_0110100100 qloPos qBounds.1 qBounds.2 qOne.le
    pt16 pt20 pt31 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_0110100101 : RayRectangle := box_011010010.half true true

private def box_01101001010 : RayRectangle := box_0110100101.half false false

private def pw123 := cornerPower qLo qHi (119680893/268435456:ℚ) (2779529508754,2779529508781) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (131977347/268435456:ℚ) (3245576830701,3245576830728) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (157143171/268435456:ℚ) (4279823904004,4279823904031) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (128069501/268435456:ℚ) (3094584219167,3094584219195) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw76,pw59,![pw123,pw124,pw125,pw126]⟩

private def pw127 := cornerPower qLo qHi (125490891/268435456:ℚ) (2996411928197,2996411928225) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (142944565/268435456:ℚ) (3683322755087,3683322755115) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (151333173/268435456:ℚ) (4031751302931,4031751302958) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (117102283/268435456:ℚ) (2685210899390,2685210899416) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw76,pw15,![pw127,pw128,pw129,pw130]⟩

private def pw131 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def gap14Cap : ℚ := pw131.cert.values.hi

private theorem gap14 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentGapBound_rational_uniform pw131 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_01101001010 : CornerCheck form profiles criticalQ box_01101001010 :=
  cornerCheck_leaf box_01101001010 qloPos qBounds.1 qBounds.2 qOne.le
    pt20 pt21 pt33 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private def box_01101001011 : RayRectangle := box_0110100101.half false true

private def pw132 := cornerPower qLo qHi (64012635/134217728:ℚ) (3092890433455,3092890433482) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (70205093/134217728:ℚ) (3580355498599,3580355498627) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (78593701/134217728:ℚ) (4281733369818,4281733369846) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (55624027/134217728:ℚ) (2475578076140,2475578076167) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw59,pw15,![pw132,pw133,pw134,pw135]⟩

private def pw136 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap15Cap : ℚ := cornerSeparatedError qHi (1/32:ℚ) (1/16:ℚ) pw136.cert.values.hi

private theorem gap15 : MomentGapBound criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentGapBound_rational_separated pw136 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_01101001011 : CornerCheck form profiles criticalQ box_01101001011 :=
  cornerCheck_leaf box_01101001011 qloPos qBounds.1 qBounds.2 qOne.le
    pt33 pt34 pt32 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private theorem check_0110100101 : CornerCheck form profiles criticalQ box_0110100101 :=
  cornerCheck_split box_0110100101 false check_01101001010 check_01101001011

private theorem check_011010010 : CornerCheck form profiles criticalQ box_011010010 :=
  cornerCheck_split box_011010010 true check_0110100100 check_0110100101

private def box_011010011 : RayRectangle := box_01101001.half false true

private def box_0110100110 : RayRectangle := box_011010011.half true false

private def pw137 := cornerPower qLo qHi (63642015/134217728:ℚ) (3064556294329,3064556294356) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (62187105/134217728:ℚ) (2954261281196,2954261281223) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (87352929/134217728:ℚ) (5062361132500,5062361132527) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (55253407/134217728:ℚ) (2449485672572,2449485672598) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw41,pw59,![pw137,pw138,pw139,pw140]⟩

private def gap16Cap : ℚ := cornerSeparatedError qHi (1/16:ℚ) (1/8:ℚ) pw77.cert.values.hi

private theorem gap16 : MomentGapBound criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentGapBound_rational_separated pw77 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110100110 : CornerCheck form profiles criticalQ box_0110100110 :=
  cornerCheck_leaf box_0110100110 qloPos qBounds.1 qBounds.2 qOne.le
    pt31 pt32 pt30 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_0110100111 : RayRectangle := box_011010011.half true true

private def pw141 := cornerPower qLo qHi (33273507/67108864:ℚ) (3289209602360,3289209602387) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (33835357/67108864:ℚ) (3377673689139,3377673689167) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (42223965/67108864:ℚ) (4798134963119,4798134963145) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (24884899/67108864:ℚ) (2075527101711,2075527101736) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw41,pw15,![pw141,pw142,pw143,pw144]⟩

private theorem check_0110100111 : CornerCheck form profiles criticalQ box_0110100111 :=
  cornerCheck_leaf box_0110100111 qloPos qBounds.1 qBounds.2 qOne.le
    pt32 pt35 pt36 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private theorem check_011010011 : CornerCheck form profiles criticalQ box_011010011 :=
  cornerCheck_split box_011010011 true check_0110100110 check_0110100111

private theorem check_01101001 : CornerCheck form profiles criticalQ box_01101001 :=
  cornerCheck_split box_01101001 false check_011010010 check_011010011

private theorem check_0110100 : CornerCheck form profiles criticalQ box_0110100 :=
  cornerCheck_split box_0110100 true check_01101000 check_01101001

private def box_0110101 : RayRectangle := box_011010.half false true

private def box_01101010 : RayRectangle := box_0110101.half true false

private def pw145 := cornerPower qLo qHi (32902887/67108864:ℚ) (3231330544636,3231330544663) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (25817369/67108864:ℚ) (2200138027340,2200138027365) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (50983193/67108864:ℚ) (6468896442303,6468896442325) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (24514279/67108864:ℚ) (2026747247170,2026747247194) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw13,pw41,![pw145,pw146,pw147,pw148]⟩

private def gap17Cap : ℚ := cornerSeparatedError qHi (1/8:ℚ) (1/4:ℚ) pw60.cert.values.hi

private theorem gap17 : MomentGapBound criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentGapBound_rational_separated pw60 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_01101010 : CornerCheck form profiles criticalQ box_01101010 :=
  cornerCheck_leaf box_01101010 qloPos qBounds.1 qBounds.2 qOne.le
    pt29 pt30 pt27 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_01101011 : RayRectangle := box_0110101.half true true

private def box_011010110 : RayRectangle := box_01101011.half true false

private def pw149 := cornerPower qLo qHi (68710773/134217728:ℚ) (3460322704412,3460322704439) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (57118347/134217728:ℚ) (2581812049936,2581812049963) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (99061387/134217728:ℚ) (6179235724660,6179235724683) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (43544949/134217728:ℚ) (1679407386885,1679407386909) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw13,pw59,![pw149,pw150,pw151,pw152]⟩

private theorem check_011010110 : CornerCheck form profiles criticalQ box_011010110 :=
  cornerCheck_leaf box_011010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt30 pt36 pt38 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_011010111 : RayRectangle := box_01101011.half true true

private def box_0110101110 : RayRectangle := box_011010111.half false false

private def pw153 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (33088197/67108864:ℚ) (3260222669337,3260222669365) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (29826363/67108864:ℚ) (2765722222524,2765722222551) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (46603579/67108864:ℚ) (5610536093368,5610536093393) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (24699589/67108864:ℚ) (2051083653979,2051083654003) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw153,pw59,![pw154,pw155,pw156,pw157]⟩

private def pw158 := cornerPower qLo qHi (69081393/134217728:ℚ) (3489952162801,3489952162828) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (65136335/134217728:ℚ) (3179384626134,3179384626161) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (90302159/134217728:ℚ) (5335920270692,5335920270718) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (43915569/134217728:ℚ) (1702118824493,1702118824516) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw153,pw15,![pw158,pw159,pw160,pw161]⟩

private def gap18Cap : ℚ := cornerSeparatedError qHi (1/8:ℚ) (3/16:ℚ) pw60.cert.values.hi

private theorem gap18 : MomentGapBound criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentGapBound_rational_separated pw60 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110101110 : CornerCheck form profiles criticalQ box_0110101110 :=
  cornerCheck_leaf box_0110101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt36 pt37 pt40 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private def box_0110101111 : RayRectangle := box_011010111.half false true

private def pw162 := cornerPower qLo qHi (17903943/33554432:ℚ) (3695050003022,3695050003049) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (15650489/33554432:ℚ) (2985558479645,2985558479673) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (24039097/33554432:ℚ) (5894502014580,5894502014604) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (9515335/33554432:ℚ) (1356779013614,1356779013635) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw13,pw15,![pw162,pw163,pw164,pw165]⟩

private def pw166 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def gap19Cap : ℚ := cornerSeparatedError qHi (3/16:ℚ) (1/4:ℚ) pw166.cert.values.hi

private theorem gap19 : MomentGapBound criticalQ ((3/16:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentGapBound_rational_separated pw166 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110101111 : CornerCheck form profiles criticalQ box_0110101111 :=
  cornerCheck_leaf box_0110101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt40 pt41 pt39 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private theorem check_011010111 : CornerCheck form profiles criticalQ box_011010111 :=
  cornerCheck_split box_011010111 false check_0110101110 check_0110101111

private theorem check_01101011 : CornerCheck form profiles criticalQ box_01101011 :=
  cornerCheck_split box_01101011 true check_011010110 check_011010111

private theorem check_0110101 : CornerCheck form profiles criticalQ box_0110101 :=
  cornerCheck_split box_0110101 true check_01101010 check_01101011

private theorem check_011010 : CornerCheck form profiles criticalQ box_011010 :=
  cornerCheck_split box_011010 false check_0110100 check_0110101

private def box_011011 : RayRectangle := box_01101.half false true

private def box_0110110 : RayRectangle := box_011011.half true false

private def pw167 := cornerPower qLo qHi (37971645/67108864:ℚ) (4055144375152,4055144375180) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (20748611/67108864:ℚ) (1555967801531,1555967801553) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (62691651/67108864:ℚ) (8977023736603,8977023736613) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (12805821/67108864:ℚ) (724138480477,724138480492) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw3,pw41,![pw167,pw168,pw169,pw170]⟩

private theorem check_0110110 : CornerCheck form profiles criticalQ box_0110110 :=
  cornerCheck_leaf box_0110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt27 pt38 pt28 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_0110111 : RayRectangle := box_011011.half true true

private def box_01101110 : RayRectangle := box_0110111.half false false

private def pw171 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (17718633/33554432:ℚ) (3634617459439,3634617459466) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (11641495/33554432:ℚ) (1867787824181,1867787824205) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (28418711/33554432:ℚ) (7685144937628,7685144937645) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (9330025/33554432:ℚ) (1315138574303,1315138574324) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw171,pw41,![pw172,pw173,pw174,pw175]⟩

private def pw176 := cornerPower qLo qHi (38342265/67108864:ℚ) (4118056031974,4118056032002) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (28766599/67108864:ℚ) (2611595897026,2611595897052) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (53932423/67108864:ℚ) (7071956503638,7071956503658) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (13176441/67108864:ℚ) (757635669270,757635669286) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw171,pw15,![pw176,pw177,pw178,pw179]⟩

private def gap20Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (3/8:ℚ) pw42.cert.values.hi

private theorem gap20 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentGapBound_rational_separated pw42 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_01101110 : CornerCheck form profiles criticalQ box_01101110 :=
  cornerCheck_leaf box_01101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt38 pt42 pt44 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_01101111 : RayRectangle := box_0110111.half false true

private def pw180 := cornerPower qLo qHi (10219161/16777216:ℚ) (4557746815726,4557746815753) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (6558055/16777216:ℚ) (2256434462853,2256434462878) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (14946663/16777216:ℚ) (8326710607067,8326710607080) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (1830553/16777216:ℚ) (298571260646,298571260656) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw180,pw181,pw182,pw183]⟩

private def pw184 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def gap21Cap : ℚ := cornerSeparatedError qHi (3/8:ℚ) (1/2:ℚ) pw184.cert.values.hi

private theorem gap21 : MomentGapBound criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentGapBound_rational_separated pw184 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_01101111 : CornerCheck form profiles criticalQ box_01101111 :=
  cornerCheck_leaf box_01101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt44 pt45 pt43 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private theorem check_0110111 : CornerCheck form profiles criticalQ box_0110111 :=
  cornerCheck_split box_0110111 false check_01101110 check_01101111

private theorem check_011011 : CornerCheck form profiles criticalQ box_011011 :=
  cornerCheck_split box_011011 true check_0110110 check_0110111

private theorem check_01101 : CornerCheck form profiles criticalQ box_01101 :=
  cornerCheck_split box_01101 false check_011010 check_011011

private theorem check_0110 : CornerCheck form profiles criticalQ box_0110 :=
  cornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def box_01110 : RayRectangle := box_0111.half true false

private def pw185 := cornerPower qLo qHi (22602081/33554432:ℚ) (5345866554332,5345866554358) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (2563743/33554432:ℚ) (169743974436,169743974443) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (44506783/33554432:ℚ) (15647225991324,15647225991374) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw185,pw186,pw187,pw186]⟩

private theorem check_01110 : CornerCheck form profiles criticalQ box_01110 :=
  cornerCheck_leaf box_01110 qloPos qBounds.1 qBounds.2 qOne.le
    pt23 pt28 pt25 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_01111 : RayRectangle := box_0111.half true true

private def pw188 := cornerPower qLo qHi (3188385/4194304:ℚ) (6475125156921,6475125156943) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (1005919/4194304:ℚ) (1040326538154,1040326538173) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (5200223/4194304:ℚ) (14059677828601,14059677828637) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw188,pw189,pw190,pw189]⟩

private theorem check_01111 : CornerCheck form profiles criticalQ box_01111 :=
  cornerCheck_leaf box_01111 qloPos qBounds.1 qBounds.2 qOne.le
    pt28 pt46 pt47 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private theorem check_0111 : CornerCheck form profiles criticalQ box_0111 :=
  cornerCheck_split box_0111 true check_01110 check_01111

private theorem check_011 : CornerCheck form profiles criticalQ box_011 :=
  cornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : CornerCheck form profiles criticalQ box_01 :=
  cornerCheck_split box_01 true check_010 check_011

private theorem check_0 : CornerCheck form profiles criticalQ box_0 :=
  cornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half true true

private def box_10 : RayRectangle := box_1.half false false

private def box_100 : RayRectangle := box_10.half true false

private def box_1000 : RayRectangle := box_100.half false false

private def pw191 := cornerPower qLo qHi (5521023/16777216:ℚ) (1717663403574,1717663403597) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (19644801/16777216:ℚ) (12841444963387,12841444963412) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (13909631/16777216:ℚ) (7429802301426,7429802301444) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw191,pw192,pw191,pw193]⟩

private def pw194 := cornerPower qLo qHi (4027701/8388608:ℚ) (3125929325374,3125929325401) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (8555211/8388608:ℚ) (10316607006937,10316607006943) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (166603/8388608:ℚ) (20062386726,20062386730) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw194,pw195,pw196,pw194]⟩

private theorem check_1000 : CornerCheck form profiles criticalQ box_1000 :=
  cornerCheck_leaf box_1000 qloPos qBounds.1 qBounds.2 qOne.le
    pt6 pt49 pt7 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap8Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private def box_1001 : RayRectangle := box_100.half false true

private def box_10010 : RayRectangle := box_1001.half true false

private def box_100100 : RayRectangle := box_10010.half false false

private def pw197 := cornerPower qLo qHi (13205805/33554432:ℚ) (2280940431032,2280940431057) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (28737235/33554432:ℚ) (7822115747775,7822115747791) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (3571411/33554432:ℚ) (287060897824,287060897834) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (21594413/33554432:ℚ) (4973071730716,4973071730742) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw197,pw198,pw199,pw200]⟩

private def pw201 := cornerPower qLo qHi (1967523/4194304:ℚ) (3012723603990,3012723604017) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (3275357/4194304:ℚ) (6757297317581,6757297317602) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (1178205/4194304:ℚ) (1336564110192,1336564110213) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw201,pw202,pw203,pw201]⟩

private theorem check_100100 : CornerCheck form profiles criticalQ box_100100 :=
  cornerCheck_leaf box_100100 qloPos qBounds.1 qBounds.2 qOne.le
    pt7 pt51 pt12 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_100101 : RayRectangle := box_10010.half false true

private def box_1001010 : RayRectangle := box_100101.half true false

private def box_10010100 : RayRectangle := box_1001010.half false false

private def pw204 := cornerPower qLo qHi (28575369/67108864:ℚ) (2584132992333,2584132992359) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (46922103/67108864:ℚ) (5671435453526,5671435453550) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (21756279/67108864:ℚ) (1677427833976,1677427833999) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (36963977/67108864:ℚ) (3885910706527,3885910706555) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw13,pw41,![pw204,pw205,pw206,pw207]⟩

private def pw208 := cornerPower qLo qHi (7777437/16777216:ℚ) (2956700541019,2956700541046) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (11096931/16777216:ℚ) (5193645111727,5193645111753) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (6902627/16777216:ℚ) (2447210131325,2447210131351) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw41,pw41,![pw208,pw209,pw210,pw208]⟩

private theorem check_10010100 : CornerCheck form profiles criticalQ box_10010100 :=
  cornerCheck_leaf box_10010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt12 pt53 pt14 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_10010101 : RayRectangle := box_1001010.half false true

private def box_100101010 : RayRectangle := box_10010101.half true false

private def box_1001010100 : RayRectangle := box_100101010.half false false

private def pw211 := cornerPower qLo qHi (59314497/134217728:ℚ) (2740908797388,2740908797415) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (83291839/134217728:ℚ) (4694442138153,4694442138180) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (58126015/134217728:ℚ) (2654375043507,2654375043533) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (67703105/134217728:ℚ) (3380236526649,3380236526676) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw41,pw59,![pw211,pw212,pw213,pw214]⟩

private def pw215 := cornerPower qLo qHi (15462219/33554432:ℚ) (2928834788396,2928834788423) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (20189365/33554432:ℚ) (4470067803491,4470067803518) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (15995061/33554432:ℚ) (3090410283762,3090410283790) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw59,pw59,![pw215,pw216,pw217,pw215]⟩

private theorem check_1001010100 : CornerCheck form profiles criticalQ box_1001010100 :=
  cornerCheck_leaf box_1001010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt14 pt55 pt18 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_1001010101 : RayRectangle := box_100101010.half false true

private def pw218 := cornerPower qLo qHi (64383255/134217728:ℚ) (3121320698070,3121320698097) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (78223081/134217728:ℚ) (4249775345583,4249775345610) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (69834473/134217728:ℚ) (3550444301301,3550444301329) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (55994647/134217728:ℚ) (2501772375780,2501772375806) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw15,pw59,![pw218,pw219,pw220,pw221]⟩

private theorem check_1001010101 : CornerCheck form profiles criticalQ box_1001010101 :=
  cornerCheck_leaf box_1001010101 qloPos qBounds.1 qBounds.2 qOne.le
    pt18 pt56 pt21 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_100101010 : CornerCheck form profiles criticalQ box_100101010 :=
  cornerCheck_split box_100101010 false check_1001010100 check_1001010101

private def box_100101011 : RayRectangle := box_10010101.half true true

private def box_1001010110 : RayRectangle := box_100101011.half false false

private def pw222 := cornerPower qLo qHi (64753875/134217728:ℚ) (3149846858125,3149846858152) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (86241069/134217728:ℚ) (4960614026217,4960614026243) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (61075245/134217728:ℚ) (2870982388763,2870982388790) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (56365267/134217728:ℚ) (2528068291028,2528068291054) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw59,pw41,![pw222,pw223,pw224,pw225]⟩

private theorem check_1001010110 : CornerCheck form profiles criticalQ box_1001010110 :=
  cornerCheck_leaf box_1001010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt55 pt54 pt56 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_1001010111 : RayRectangle := box_100101011.half false true

private def pw226 := cornerPower qLo qHi (33644127/67108864:ℚ) (3347467017065,3347467017093) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (41853345/67108864:ℚ) (4731554999562,4731554999589) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (33464737/67108864:ℚ) (3319221732826,3319221732854) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (25255519/67108864:ℚ) (2124733797204,2124733797229) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw15,pw41,![pw226,pw227,pw228,pw229]⟩

private theorem check_1001010111 : CornerCheck form profiles criticalQ box_1001010111 :=
  cornerCheck_leaf box_1001010111 qloPos qBounds.1 qBounds.2 qOne.le
    pt56 pt58 pt57 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_100101011 : CornerCheck form profiles criticalQ box_100101011 :=
  cornerCheck_split box_100101011 false check_1001010110 check_1001010111

private theorem check_10010101 : CornerCheck form profiles criticalQ box_10010101 :=
  cornerCheck_split box_10010101 true check_100101010 check_100101011

private theorem check_1001010 : CornerCheck form profiles criticalQ box_1001010 :=
  cornerCheck_split box_1001010 false check_10010100 check_10010101

private def box_1001011 : RayRectangle := box_100101.half true true

private def box_10010110 : RayRectangle := box_1001011.half false false

private def pw230 := cornerPower qLo qHi (34014747/67108864:ℚ) (3406101053246,3406101053274) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (49871333/67108864:ℚ) (6246726781365,6246726781388) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (24705509/67108864:ℚ) (2051862882406,2051862882431) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (25626139/67108864:ℚ) (2174364722553,2174364722579) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw41,pw13,![pw230,pw231,pw232,pw233]⟩

private theorem check_10010110 : CornerCheck form profiles criticalQ box_10010110 :=
  cornerCheck_leaf box_10010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt53 pt52 pt54 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_10010111 : RayRectangle := box_1001011.half false true

private def box_100101110 : RayRectangle := box_10010111.half false false

private def pw234 := cornerPower qLo qHi (70563873/134217728:ℚ) (3609399266120,3609399266147) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (97208287/134217728:ℚ) (5997031143938,5997031143962) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (55265247/134217728:ℚ) (2450317654231,2450317654258) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (45398049/134217728:ℚ) (1794084665518,1794084665541) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw59,pw13,![pw234,pw235,pw236,pw237]⟩

private theorem check_100101110 : CornerCheck form profiles criticalQ box_100101110 :=
  cornerCheck_leaf box_100101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt54 pt60 pt58 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_100101111 : RayRectangle := box_10010111.half false true

private def box_1001011110 : RayRectangle := box_100101111.half true false

private def pw238 := cornerPower qLo qHi (33829437/67108864:ℚ) (3376737064884,3376737064911) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (45862339/67108864:ℚ) (5469758545751,5469758545777) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (29085123/67108864:ℚ) (2657577137846,2657577137873) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (25440829/67108864:ℚ) (2149496392222,2149496392247) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw59,pw153,![pw238,pw239,pw240,pw241]⟩

private def pw242 := cornerPower qLo qHi (70193253/134217728:ℚ) (3579398509916,3579398509943) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (89190299/134217728:ℚ) (5232164849855,5232164849881) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (64024475/134217728:ℚ) (3093797194841,3093797194869) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (45027429/134217728:ℚ) (1770925965240,1770925965263) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw15,pw153,![pw242,pw243,pw244,pw245]⟩

private theorem check_1001011110 : CornerCheck form profiles criticalQ box_1001011110 :=
  cornerCheck_leaf box_1001011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt58 pt62 pt59 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_1001011111 : RayRectangle := box_100101111.half true true

private def pw246 := cornerPower qLo qHi (18274563/33554432:ℚ) (3817014534910,3817014534937) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (23668477/33554432:ℚ) (5751115006206,5751115006230) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (15279869/33554432:ℚ) (2874278508898,2874278508925) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (9885955/33554432:ℚ) (1441487402137,1441487402158) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw15,pw13,![pw246,pw247,pw248,pw249]⟩

private theorem check_1001011111 : CornerCheck form profiles criticalQ box_1001011111 :=
  cornerCheck_leaf box_1001011111 qloPos qBounds.1 qBounds.2 qOne.le
    pt62 pt61 pt63 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_100101111 : CornerCheck form profiles criticalQ box_100101111 :=
  cornerCheck_split box_100101111 true check_1001011110 check_1001011111

private theorem check_10010111 : CornerCheck form profiles criticalQ box_10010111 :=
  cornerCheck_split box_10010111 false check_100101110 check_100101111

private theorem check_1001011 : CornerCheck form profiles criticalQ box_1001011 :=
  cornerCheck_split box_1001011 false check_10010110 check_10010111

private theorem check_100101 : CornerCheck form profiles criticalQ box_100101 :=
  cornerCheck_split box_100101 true check_1001010 check_1001011

private theorem check_10010 : CornerCheck form profiles criticalQ box_10010 :=
  cornerCheck_split box_10010 false check_100100 check_100101

private def box_10011 : RayRectangle := box_1001.half true true

private def box_100110 : RayRectangle := box_10011.half false false

private def pw250 := cornerPower qLo qHi (18645183/33554432:ℚ) (3940434670921,3940434670949) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (31686465/33554432:ℚ) (9132134804182,9132134804190) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (6520641/33554432:ℚ) (745355072306,745355072322) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (10256575/33554432:ℚ) (1528074277675,1528074277697) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw250,pw251,pw252,pw253]⟩

private theorem check_100110 : CornerCheck form profiles criticalQ box_100110 :=
  cornerCheck_leaf box_100110 qloPos qBounds.1 qBounds.2 qOne.le
    pt51 pt50 pt52 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_100111 : RayRectangle := box_10011.half false true

private def box_1001110 : RayRectangle := box_100111.half false false

private def pw254 := cornerPower qLo qHi (39824745/67108864:ℚ) (4373255871064,4373255871091) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (60838551/67108864:ℚ) (8560102642212,8560102642224) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (18895511/67108864:ℚ) (1341537958518,1341537958539) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (14658921/67108864:ℚ) (897119569842,897119569859) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw41,pw3,![pw254,pw255,pw256,pw257]⟩

private theorem check_1001110 : CornerCheck form profiles criticalQ box_1001110 :=
  cornerCheck_leaf box_1001110 qloPos qBounds.1 qBounds.2 qOne.le
    pt52 pt65 pt60 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_1001111 : RayRectangle := box_100111.half false true

private def box_10011110 : RayRectangle := box_1001111.half true false

private def box_100111100 : RayRectangle := box_10011110.half false false

private def pw258 := cornerPower qLo qHi (18459873/33554432:ℚ) (3878543415464,3878543415492) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (27677471/33554432:ℚ) (7369871380667,7369871380685) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (10900255/33554432:ℚ) (1682836162526,1682836162549) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (10071265/33554432:ℚ) (1484547844111,1484547844133) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw41,pw171,![pw258,pw259,pw260,pw261]⟩

private def pw262 := cornerPower qLo qHi (76373871/134217728:ℚ) (4091645798414,4091645798442) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (108175505/134217728:ℚ) (7104265846201,7104265846221) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (49455249/134217728:ℚ) (2054774832724,2054774832749) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (34430831/134217728:ℚ) (1157458123665,1157458123685) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw59,pw171,![pw262,pw263,pw264,pw265]⟩

private theorem check_100111100 : CornerCheck form profiles criticalQ box_100111100 :=
  cornerCheck_leaf box_100111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt60 pt67 pt61 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_100111101 : RayRectangle := box_10011110.half false true

private def pw266 := cornerPower qLo qHi (39454125/67108864:ℚ) (4308925734443,4308925734470) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (52820563/67108864:ℚ) (6842275768320,6842275768340) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (27654739/67108864:ℚ) (2453426632325,2453426632351) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (14288301/67108864:ℚ) (861436574148,861436574165) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw15,pw171,![pw266,pw267,pw268,pw269]⟩

private theorem check_100111101 : CornerCheck form profiles criticalQ box_100111101 :=
  cornerCheck_leaf box_100111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt61 pt68 pt64 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private theorem check_10011110 : CornerCheck form profiles criticalQ box_10011110 :=
  cornerCheck_split box_10011110 false check_100111100 check_100111101

private def box_10011111 : RayRectangle := box_1001111.half true true

private def pw270 := cornerPower qLo qHi (10589781/16777216:ℚ) (4822500929421,4822500929447) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (14576043/16777216:ℚ) (8001844106347,8001844106362) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (6187435/16777216:ℚ) (2057688306884,2057688306909) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (2201173/16777216:ℚ) (399906913670,399906913682) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw270,pw271,pw272,pw273]⟩

private theorem check_10011111 : CornerCheck form profiles criticalQ box_10011111 :=
  cornerCheck_leaf box_10011111 qloPos qBounds.1 qBounds.2 qOne.le
    pt67 pt66 pt69 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_1001111 : CornerCheck form profiles criticalQ box_1001111 :=
  cornerCheck_split box_1001111 true check_10011110 check_10011111

private theorem check_100111 : CornerCheck form profiles criticalQ box_100111 :=
  cornerCheck_split box_100111 false check_1001110 check_1001111

private theorem check_10011 : CornerCheck form profiles criticalQ box_10011 :=
  cornerCheck_split box_10011 false check_100110 check_100111

private theorem check_1001 : CornerCheck form profiles criticalQ box_1001 :=
  cornerCheck_split box_1001 true check_10010 check_10011

private theorem check_100 : CornerCheck form profiles criticalQ box_100 :=
  cornerCheck_split box_100 false check_1000 check_1001

private def box_101 : RayRectangle := box_10.half true true

private def box_1010 : RayRectangle := box_101.half false false

private def pw274 := cornerPower qLo qHi (4213011/8388608:ℚ) (3356927671269,3356927671297) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (12564205/8388608:ℚ) (18970288072654,18970288072739) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw274,pw275,pw274,pw274]⟩

private def pw276 := cornerPower qLo qHi (10960401/16777216:ℚ) (5092731871412,5092731871439) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (22594031/16777216:ℚ) (16028547328991,16028547329045) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (2571793/16777216:ℚ) (511768537949,511768537962) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw276,pw277,pw278,pw278]⟩

private theorem check_1010 : CornerCheck form profiles criticalQ box_1010 :=
  cornerCheck_leaf box_1010 qloPos qBounds.1 qBounds.2 qOne.le
    pt49 pt71 pt50 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_1011 : RayRectangle := box_101.half false true

private def box_10110 : RayRectangle := box_1011.half false false

private def pw279 := cornerPower qLo qHi (24455181/33554432:ℚ) (6057025759150,6057025759174) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (42653683/33554432:ℚ) (14627281696244,14627281696285) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (710643/33554432:ℚ) (22213490120,22213490124) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw279,pw280,pw281,pw281]⟩

private theorem check_10110 : CornerCheck form profiles criticalQ box_10110 :=
  cornerCheck_leaf box_10110 qloPos qBounds.1 qBounds.2 qOne.le
    pt50 pt72 pt65 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_10111 : RayRectangle := box_1011.half false true

private def box_101110 : RayRectangle := box_10111.half true false

private def pw282 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (10775091/16777216:ℚ) (4956936739175,4956936739201) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (18585037/16777216:ℚ) (11760921059830,11760921059846) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (1807821/16777216:ℚ) (292716092858,292716092867) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (2386483/16777216:ℚ) (454566788595,454566788607) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw13,pw282,![pw283,pw284,pw285,pw286]⟩

private def pw287 := cornerPower qLo qHi (24084561/33554432:ℚ) (5912180933681,5912180933705) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (34635695/33554432:ℚ) (10515533161094,10515533161101) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (9469871/33554432:ℚ) (1346518622166,1346518622188) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (1081263/33554432:ℚ) (43203958577,43203958582) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw15,pw282,![pw287,pw288,pw289,pw290]⟩

private def gap22Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (3/4:ℚ) pw14.cert.values.hi

private theorem gap22 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_101110 : CornerCheck form profiles criticalQ box_101110 :=
  cornerCheck_leaf box_101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt65 pt74 pt70 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_101111 : RayRectangle := box_10111.half true true

private def pw291 := cornerPower qLo qHi (3373695/4194304:ℚ) (7081664007585,7081664007605) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (5014913/4194304:ℚ) (13273902861392,13273902861420) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (820609/4194304:ℚ) (753384389930,753384389946) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw291,pw292,pw293,pw293]⟩

private def pw294 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap23Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (1:ℚ) pw294.cert.values.hi

private theorem gap23 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentGapBound_rational_separated pw294 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_101111 : CornerCheck form profiles criticalQ box_101111 :=
  cornerCheck_leaf box_101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt74 pt73 pt75 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_10111 : CornerCheck form profiles criticalQ box_10111 :=
  cornerCheck_split box_10111 true check_101110 check_101111

private theorem check_1011 : CornerCheck form profiles criticalQ box_1011 :=
  cornerCheck_split box_1011 false check_10110 check_10111

private theorem check_101 : CornerCheck form profiles criticalQ box_101 :=
  cornerCheck_split box_101 false check_1010 check_1011

private theorem check_10 : CornerCheck form profiles criticalQ box_10 :=
  cornerCheck_split box_10 true check_100 check_101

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

private def pw295 := cornerPower qLo qHi (125861511/268435456:ℚ) (3010450146368,3010450146395) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (150962553/268435456:ℚ) (4016112765295,4016112765323) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (142573945/268435456:ℚ) (3668197929009,3668197929037) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (117472903/268435456:ℚ) (2698693154458,2698693154484) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw15,pw76,![pw295,pw296,pw297,pw298]⟩

private def pw299 := cornerPower qLo qHi (130930269/268435456:ℚ) (3204859390000,3204859390027) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (145893795/268435456:ℚ) (3804495582542,3804495582570) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (154282403/268435456:ℚ) (4156993038505,4156993038533) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (105764445/268435456:ℚ) (2284979863149,2284979863174) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw59,pw76,![pw299,pw300,pw301,pw302]⟩

private theorem check_11000000000 : CornerCheck form profiles criticalQ box_11000000000 :=
  cornerCheck_leaf box_11000000000 qloPos qBounds.1 qBounds.2 qOne.le
    pt21 pt77 pt35 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_11000000001 : RayRectangle := box_1100000000.half true true

private def pw303 := cornerPower qLo qHi (33458817/67108864:ℚ) (3318291124196,3318291124224) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (37844351/67108864:ℚ) (4033619154963,4033619154991) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (25070209/67108864:ℚ) (2100077258812,2100077258837) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw59,pw59,![pw303,pw304,pw304,pw305]⟩

private theorem check_11000000001 : CornerCheck form profiles criticalQ box_11000000001 :=
  cornerCheck_leaf box_11000000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt77 pt57 pt78 pt79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_1100000000 : CornerCheck form profiles criticalQ box_1100000000 :=
  cornerCheck_split box_1100000000 true check_11000000000 check_11000000001

private def box_1100000001 : RayRectangle := box_110000000.half false true

private def pw306 := cornerPower qLo qHi (69452013/134217728:ℚ) (3519674753984,3519674754012) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (73154323/134217728:ℚ) (3821656175705,3821656175733) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (81542931/134217728:ℚ) (4539173311488,4539173311515) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (44286189/134217728:ℚ) (1724942660228,1724942660252) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw41,pw59,![pw306,pw307,pw308,pw309]⟩

private theorem check_1100000001 : CornerCheck form profiles criticalQ box_1100000001 :=
  cornerCheck_leaf box_1100000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt35 pt79 pt37 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_110000000 : CornerCheck form profiles criticalQ box_110000000 :=
  cornerCheck_split box_110000000 false check_1100000000 check_1100000001

private def box_110000001 : RayRectangle := box_11000000.half true true

private def box_1100000010 : RayRectangle := box_110000001.half false false

private def pw310 := cornerPower qLo qHi (69822633/134217728:ℚ) (3549490271369,3549490271396) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (81172311/134217728:ℚ) (4506517520231,4506517520259) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (72783703/134217728:ℚ) (3791014324699,3791014324727) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (44656809/134217728:ℚ) (1747878502730,1747878502753) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw59,pw41,![pw310,pw311,pw312,pw313]⟩

private theorem check_1100000010 : CornerCheck form profiles criticalQ box_1100000010 :=
  cornerCheck_leaf box_1100000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt57 pt59 pt79 pt81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_1100000011 : RayRectangle := box_110000001.half false true

private def pw314 := cornerPower qLo qHi (18089253/33554432:ℚ) (3755849549891,3755849549919) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (19659483/33554432:ℚ) (4285553244398,4285553244426) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (9700645/33554432:ℚ) (1398896557679,1398896557700) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw41,pw41,![pw314,pw315,pw315,pw316]⟩

private theorem check_1100000011 : CornerCheck form profiles criticalQ box_1100000011 :=
  cornerCheck_leaf box_1100000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt79 pt81 pt80 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_110000001 : CornerCheck form profiles criticalQ box_110000001 :=
  cornerCheck_split box_110000001 false check_1100000010 check_1100000011

private theorem check_11000000 : CornerCheck form profiles criticalQ box_11000000 :=
  cornerCheck_split box_11000000 true check_110000000 check_110000001

private def box_11000001 : RayRectangle := box_1100000.half false true

private def box_110000010 : RayRectangle := box_11000001.half true false

private def box_1100000100 : RayRectangle := box_110000010.half false false

private def pw317 := cornerPower qLo qHi (8998299/16777216:ℚ) (3725403999401,3725403999429) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (8827493/16777216:ℚ) (3613946117098,3613946117125) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (10924645/16777216:ℚ) (5066424496324,5066424496350) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (4803995/16777216:ℚ) (1377778387758,1377778387780) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw153,pw59,![pw317,pw318,pw319,pw320]⟩

private theorem check_1100000100 : CornerCheck form profiles criticalQ box_1100000100 :=
  cornerCheck_leaf box_1100000100 qloPos qBounds.1 qBounds.2 qOne.le
    pt37 pt80 pt41 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_1100000101 : RayRectangle := box_110000010.half false true

private def pw321 := cornerPower qLo qHi (74520771/134217728:ℚ) (3935414676873,3935414676901) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (68085565/134217728:ℚ) (3410551691033,3410551691061) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (93251389/134217728:ℚ) (5614756566253,5614756566277) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (32577731/134217728:ℚ) (1060288164617,1060288164636) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw13,pw59,![pw321,pw322,pw323,pw324]⟩

private theorem check_1100000101 : CornerCheck form profiles criticalQ box_1100000101 :=
  cornerCheck_leaf box_1100000101 qloPos qBounds.1 qBounds.2 qOne.le
    pt41 pt83 pt42 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_110000010 : CornerCheck form profiles criticalQ box_110000010 :=
  cornerCheck_split box_110000010 false check_1100000100 check_1100000101

private def box_110000011 : RayRectangle := box_11000001.half true true

private def pw325 := cornerPower qLo qHi (38712885/67108864:ℚ) (4181324421914,4181324421941) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (36784587/67108864:ℚ) (3856062788862,3856062788890) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (45173195/67108864:ℚ) (5340063310978,5340063311003) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (13547061/67108864:ℚ) (791688616047,791688616063) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw13,pw41,![pw325,pw326,pw327,pw328]⟩

private theorem check_110000011 : CornerCheck form profiles criticalQ box_110000011 :=
  cornerCheck_leaf box_110000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt80 pt82 pt84 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_11000001 : CornerCheck form profiles criticalQ box_11000001 :=
  cornerCheck_split box_11000001 true check_110000010 check_110000011

private theorem check_1100000 : CornerCheck form profiles criticalQ box_1100000 :=
  cornerCheck_split box_1100000 false check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half true true

private def box_11000010 : RayRectangle := box_1100001.half false false

private def box_110000100 : RayRectangle := box_11000010.half false false

private def box_1100001000 : RayRectangle := box_110000100.half true false

private def pw329 := cornerPower qLo qHi (4545477/8388608:ℚ) (3786386459567,3786386459594) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (5415995/8388608:ℚ) (4998488153179,4998488153205) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (4367419/8388608:ℚ) (3554009133004,3554009133032) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (2448325/8388608:ℚ) (1420133051112,1420133051134) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw59,pw153,![pw329,pw330,pw331,pw332]⟩

private theorem check_1100001000 : CornerCheck form profiles criticalQ box_1100001000 :=
  cornerCheck_leaf box_1100001000 qloPos qBounds.1 qBounds.2 qOne.le
    pt59 pt63 pt81 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_1100001001 : RayRectangle := box_110000100.half true true

private def pw333 := cornerPower qLo qHi (75632631/134217728:ℚ) (4028884078391,4028884078419) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (92139529/134217728:ℚ) (5509020042508,5509020042534) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (66973705/134217728:ℚ) (3322699083841,3322699083868) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (33689591/134217728:ℚ) (1118213143195,1118213143215) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw59,pw13,![pw333,pw334,pw335,pw336]⟩

private theorem check_1100001001 : CornerCheck form profiles criticalQ box_1100001001 :=
  cornerCheck_leaf box_1100001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt63 pt64 pt86 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_110000100 : CornerCheck form profiles criticalQ box_110000100 :=
  cornerCheck_split box_110000100 true check_1100001000 check_1100001001

private def box_110000101 : RayRectangle := box_11000010.half false true

private def pw337 := cornerPower qLo qHi (39083505/67108864:ℚ) (4244948123513,4244948123541) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (44802575/67108864:ℚ) (5270789536895,5270789536921) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (36413967/67108864:ℚ) (3794666437703,3794666437731) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (13917681/67108864:ℚ) (826290958023,826290958040) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw41,pw13,![pw337,pw338,pw339,pw340]⟩

private theorem check_110000101 : CornerCheck form profiles criticalQ box_110000101 :=
  cornerCheck_leaf box_110000101 qloPos qBounds.1 qBounds.2 qOne.le
    pt81 pt87 pt82 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_11000010 : CornerCheck form profiles criticalQ box_11000010 :=
  cornerCheck_split box_11000010 false check_110000100 check_110000101

private def box_11000011 : RayRectangle := box_1100001.half false true

private def pw341 := cornerPower qLo qHi (10404471/16777216:ℚ) (4689434265160,4689434265187) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (10567049/16777216:ℚ) (4806103750104,4806103750130) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (2015863/16777216:ℚ) (347875770063,347875770074) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw341,pw342,pw342,pw343]⟩

private theorem check_11000011 : CornerCheck form profiles criticalQ box_11000011 :=
  cornerCheck_leaf box_11000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt82 pt88 pt85 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_1100001 : CornerCheck form profiles criticalQ box_1100001 :=
  cornerCheck_split box_1100001 false check_11000010 check_11000011

private theorem check_110000 : CornerCheck form profiles criticalQ box_110000 :=
  cornerCheck_split box_110000 true check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half false true

private def box_1100010 : RayRectangle := box_110001.half true false

private def box_11000100 : RayRectangle := box_1100010.half false false

private def pw344 := cornerPower qLo qHi (1288977/2097152:ℚ) (4623417499345,4623417499372) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (1070319/2097152:ℚ) (3443547087125,3443547087153) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (1594607/2097152:ℚ) (6477793759838,6477793759860) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (240401/2097152:ℚ) (322876069248,322876069258) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw171,pw41,![pw344,pw345,pw346,pw347]⟩

private theorem check_11000100 : CornerCheck form profiles criticalQ box_11000100 :=
  cornerCheck_leaf box_11000100 qloPos qBounds.1 qBounds.2 qOne.le
    pt42 pt85 pt45 pt90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_11000101 : RayRectangle := box_1100010.half false true

private def pw348 := cornerPower qLo qHi (43781643/67108864:ℚ) (5081696716312,5081696716338) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (31715829/67108864:ℚ) (3048517216481,3048517216508) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (56881653/67108864:ℚ) (7694626114943,7694626114959) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (1838603/67108864:ℚ) (33406108480,33406108485) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw3,pw41,![pw348,pw349,pw350,pw351]⟩

private theorem check_11000101 : CornerCheck form profiles criticalQ box_11000101 :=
  cornerCheck_leaf box_11000101 qloPos qBounds.1 qBounds.2 qOne.le
    pt45 pt90 pt46 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_1100010 : CornerCheck form profiles criticalQ box_1100010 :=
  cornerCheck_split box_1100010 false check_11000100 check_11000101

private def box_1100011 : RayRectangle := box_110001.half true true

private def pw352 := cornerPower qLo qHi (23343321/33554432:ℚ) (5626393712274,5626393712299) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (18599719/33554432:ℚ) (3925216790374,3925216790402) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (26988327/33554432:ℚ) (7081151245650,7081151245669) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (1822503/33554432:ℚ) (98830966088,98830966094) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw352,pw353,pw354,pw355]⟩

private theorem check_1100011 : CornerCheck form profiles criticalQ box_1100011 :=
  cornerCheck_leaf box_1100011 qloPos qBounds.1 qBounds.2 qOne.le
    pt85 pt89 pt91 pt92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_110001 : CornerCheck form profiles criticalQ box_110001 :=
  cornerCheck_split box_110001 true check_1100010 check_1100011

private theorem check_11000 : CornerCheck form profiles criticalQ box_11000 :=
  cornerCheck_split box_11000 false check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half true true

private def box_110010 : RayRectangle := box_11001.half false false

private def box_1100100 : RayRectangle := box_110010.half false false

private def box_11001000 : RayRectangle := box_1100100.half true false

private def box_110010000 : RayRectangle := box_11001000.half false false

private def pw356 := cornerPower qLo qHi (81442629/134217728:ℚ) (4530326989719,4530326989746) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (103106747/134217728:ℚ) (6583936901227,6583936901249) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (61163707/134217728:ℚ) (2877576024662,2877576024689) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (22722373/134217728:ℚ) (599003487833,599003487847) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw59,pw171,![pw356,pw357,pw358,pw359]⟩

private theorem check_110010000 : CornerCheck form profiles criticalQ box_110010000 :=
  cornerCheck_leaf box_110010000 qloPos qBounds.1 qBounds.2 qOne.le
    pt64 pt69 pt87 pt93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_110010001 : RayRectangle := box_11001000.half false true

private def pw360 := cornerPower qLo qHi (5248563/8388608:ℚ) (4755795830666,4755795830693) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (6285773/8388608:ℚ) (6329286234224,6329286234247) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (4188621/8388608:ℚ) (3326177778495,3326177778523) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (1054259/8388608:ℚ) (373556917461,373556917473) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw41,pw171,![pw360,pw361,pw362,pw363]⟩

private theorem check_110010001 : CornerCheck form profiles criticalQ box_110010001 :=
  cornerCheck_leaf box_110010001 qloPos qBounds.1 qBounds.2 qOne.le
    pt87 pt93 pt88 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private theorem check_11001000 : CornerCheck form profiles criticalQ box_11001000 :=
  cornerCheck_split box_11001000 false check_110010000 check_110010001

private def box_11001001 : RayRectangle := box_1100100.half true true

private def pw364 := cornerPower qLo qHi (44893503/67108864:ℚ) (5287754267891,5287754267916) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (55769793/67108864:ℚ) (7457604703038,7457604703055) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (30603969/67108864:ℚ) (2880874935637,2880874935664) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (2950463/67108864:ℚ) (70693695500,70693695506) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw41,pw3,![pw364,pw365,pw366,pw367]⟩

private theorem check_11001001 : CornerCheck form profiles criticalQ box_11001001 :=
  cornerCheck_leaf box_11001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt69 pt70 pt94 pt95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_1100100 : CornerCheck form profiles criticalQ box_1100100 :=
  cornerCheck_split box_1100100 true check_11001000 check_11001001

private def box_1100101 : RayRectangle := box_110010.half false true

private def pw368 := cornerPower qLo qHi (23713941/33554432:ℚ) (5768634124081,5768634124106) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (26617707/33554432:ℚ) (6927645534633,6927645534653) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (18229099/33554432:ℚ) (3801974556519,3801974556546) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (1451883/33554432:ℚ) (68928556236,68928556242) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw368,pw369,pw370,pw371]⟩

private theorem check_1100101 : CornerCheck form profiles criticalQ box_1100101 :=
  cornerCheck_leaf box_1100101 qloPos qBounds.1 qBounds.2 qOne.le
    pt88 pt95 pt89 pt96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private theorem check_110010 : CornerCheck form profiles criticalQ box_110010 :=
  cornerCheck_split box_110010 false check_1100100 check_1100101

private def box_110011 : RayRectangle := box_11001.half false true

private def pw372 := cornerPower qLo qHi (205065/262144:ℚ) (6775889540528,6775889540549) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (188151/262144:ℚ) (5911701217302,5911701217326) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (57079/262144:ℚ) (892594229048,892594229066) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw372,pw373,pw373,pw374]⟩

private theorem check_110011 : CornerCheck form profiles criticalQ box_110011 :=
  cornerCheck_leaf box_110011 qloPos qBounds.1 qBounds.2 qOne.le
    pt89 pt96 pt92 pt97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private theorem check_11001 : CornerCheck form profiles criticalQ box_11001 :=
  cornerCheck_split box_11001 false check_110010 check_110011

private theorem check_1100 : CornerCheck form profiles criticalQ box_1100 :=
  cornerCheck_split box_1100 true check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half false true

private def box_11010 : RayRectangle := box_1101.half true false

private def box_110100 : RayRectangle := box_11010.half false false

private def pw375 := cornerPower qLo qHi (22972701/33554432:ℚ) (5485468267649,5485468267674) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (10581731/33554432:ℚ) (1605563966409,1605563966432) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (35747555/33554432:ℚ) (11055562507758,11055562507769) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (2193123/33554432:ℚ) (132530453811,132530453818) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw282,pw15,![pw375,pw376,pw377,pw378]⟩

private def pw379 := cornerPower qLo qHi (6469425/8388608:ℚ) (6624877399445,6624877399466) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (4016335/8388608:ℚ) (3111959536794,3111959536822) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (8210639/8388608:ℚ) (9665834067441,9665834067446) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (1919183/8388608:ℚ) (965417138051,965417138069) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw282,pw13,![pw379,pw380,pw381,pw382]⟩

private theorem check_110100 : CornerCheck form profiles criticalQ box_110100 :=
  cornerCheck_leaf box_110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt46 pt92 pt98 pt99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_110101 : RayRectangle := box_11010.half false true

private def pw383 := cornerPower qLo qHi (28412079/33554432:ℚ) (7682302561474,7682302561491) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (13530961/33554432:ℚ) (2370593615117,2370593615143) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (38696785/33554432:ℚ) (12535705814969,12535705814991) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw383,pw384,pw385,pw384]⟩

private theorem check_110101 : CornerCheck form profiles criticalQ box_110101 :=
  cornerCheck_leaf box_110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt98 pt99 pt48 pt100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private theorem check_11010 : CornerCheck form profiles criticalQ box_11010 :=
  cornerCheck_split box_11010 false check_110100 check_110101

private def box_11011 : RayRectangle := box_1101.half true true

private def box_110110 : RayRectangle := box_11011.half false false

private def pw386 := cornerPower qLo qHi (28782699/33554432:ℚ) (7841738809082,7841738809098) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (21548949/33554432:ℚ) (4956487231373,4956487231399) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (29937557/33554432:ℚ) (8346246481278,8346246481291) (by decide +kernel)

private def pw389 := cornerPower qLo qHi (13160341/33554432:ℚ) (2268506800354,2268506800380) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw282,pw3,![pw386,pw387,pw388,pw389]⟩

private theorem check_110110 : CornerCheck form profiles criticalQ box_110110 :=
  cornerCheck_leaf box_110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt92 pt97 pt99 pt101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_110111 : RayRectangle := box_11011.half false true

private def pw390 := cornerPower qLo qHi (15658539/16777216:ℚ) (8963978402330,8963978402340) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (9507285/16777216:ℚ) (4064880546953,4064880546981) (by decide +kernel)

private def pw392 := cornerPower qLo qHi (17895893/16777216:ℚ) (11077251399617,11077251399628) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw390,pw391,pw392,pw391]⟩

private theorem check_110111 : CornerCheck form profiles criticalQ box_110111 :=
  cornerCheck_leaf box_110111 qloPos qBounds.1 qBounds.2 qOne.le
    pt99 pt101 pt100 pt102 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private theorem check_11011 : CornerCheck form profiles criticalQ box_11011 :=
  cornerCheck_split box_11011 false check_110110 check_110111

private theorem check_1101 : CornerCheck form profiles criticalQ box_1101 :=
  cornerCheck_split box_1101 true check_11010 check_11011

private theorem check_110 : CornerCheck form profiles criticalQ box_110 :=
  cornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half true true

private def box_1110 : RayRectangle := box_111.half false false

private def box_11100 : RayRectangle := box_1110.half false false

private def box_111000 : RayRectangle := box_11100.half true false

private def box_1110000 : RayRectangle := box_111000.half false false

private def pw393 := cornerPower qLo qHi (50703501/67108864:ℚ) (6412739394397,6412739394419) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (66737011/67108864:ℚ) (9912319010608,9912319010612) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (24793971/67108864:ℚ) (2063519824470,2063519824495) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (8016755/67108864:ℚ) (344688092996,344688093007) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw41,pw282,![pw393,pw394,pw395,pw396]⟩

private theorem check_1110000 : CornerCheck form profiles criticalQ box_1110000 :=
  cornerCheck_leaf box_1110000 qloPos qBounds.1 qBounds.2 qOne.le
    pt70 pt75 pt95 pt103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_1110001 : RayRectangle := box_111000.half false true

private def pw397 := cornerPower qLo qHi (6654735/8388608:ℚ) (6928154165802,6928154165822) (by decide +kernel)

private def pw398 := cornerPower qLo qHi (8025329/8388608:ℚ) (9322359336375,9322359336382) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (3831025/8388608:ℚ) (2887476941544,2887476941571) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (1733873/8388608:ℚ) (821901130108,821901130125) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw13,pw282,![pw397,pw398,pw399,pw400]⟩

private theorem check_1110001 : CornerCheck form profiles criticalQ box_1110001 :=
  cornerCheck_leaf box_1110001 qloPos qBounds.1 qBounds.2 qOne.le
    pt95 pt103 pt96 pt104 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private theorem check_111000 : CornerCheck form profiles criticalQ box_111000 :=
  cornerCheck_split box_111000 false check_1110000 check_1110001

private def box_111001 : RayRectangle := box_11100.half true true

private def pw401 := cornerPower qLo qHi (29523939/33554432:ℚ) (8164221339645,8164221339659) (by decide +kernel)

private def pw402 := cornerPower qLo qHi (37584925/33554432:ℚ) (11969644992609,11969644992626) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (12419101/33554432:ℚ) (2069357430652,2069357430676) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw401,pw402,pw403,pw403]⟩

private theorem check_111001 : CornerCheck form profiles criticalQ box_111001 :=
  cornerCheck_leaf box_111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt75 pt76 pt104 pt105 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_11100 : CornerCheck form profiles criticalQ box_11100 :=
  cornerCheck_split box_11100 true check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half false true

private def box_111010 : RayRectangle := box_11101.half true false

private def pw404 := cornerPower qLo qHi (29153319/33554432:ℚ) (8002380529964,8002380529979) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (29566937/33554432:ℚ) (8183074867836,8183074867850) (by decide +kernel)

private def pw406 := cornerPower qLo qHi (21178329/33554432:ℚ) (4822055960151,4822055960178) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (12789721/33554432:ℚ) (2168088105948,2168088105974) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw3,pw282,![pw404,pw405,pw406,pw407]⟩

private theorem check_111010 : CornerCheck form profiles criticalQ box_111010 :=
  cornerCheck_leaf box_111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt96 pt104 pt97 pt106 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_111011 : RayRectangle := box_11101.half true true

private def pw408 := cornerPower qLo qHi (16029159/16777216:ℚ) (9302575976838,9302575976846) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (17525273/16777216:ℚ) (10715857993540,10715857993548) (by decide +kernel)

private def pw410 := cornerPower qLo qHi (9136665/16777216:ℚ) (3816606356235,3816606356263) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw408,pw409,pw410,pw410]⟩

private theorem check_111011 : CornerCheck form profiles criticalQ box_111011 :=
  cornerCheck_leaf box_111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt104 pt105 pt106 pt107 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_11101 : CornerCheck form profiles criticalQ box_11101 :=
  cornerCheck_split box_11101 true check_111010 check_111011

private theorem check_1110 : CornerCheck form profiles criticalQ box_1110 :=
  cornerCheck_split box_1110 false check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def box_111100 : RayRectangle := box_11110.half false false

private def pw411 := cornerPower qLo qHi (15843849/16777216:ℚ) (9132698033863,9132698033872) (by decide +kernel)

private def pw412 := cornerPower qLo qHi (13516279/16777216:ℚ) (7099553953725,7099553953745) (by decide +kernel)

private def pw413 := cornerPower qLo qHi (9321975/16777216:ℚ) (3940021669877,3940021669905) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw282,pw282,![pw411,pw412,pw412,pw413]⟩

private theorem check_111100 : CornerCheck form profiles criticalQ box_111100 :=
  cornerCheck_leaf box_111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt97 pt106 pt101 pt108 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_111101 : RayRectangle := box_11110.half false true

private def box_1111010 : RayRectangle := box_111101.half true false

private def pw414 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (60470397/67108864:ℚ) (8478147040996,8478147041008) (by decide +kernel)

private def pw416 := cornerPower qLo qHi (48581507/67108864:ℚ) (5992604932940,5992604932963) (by decide +kernel)

private def pw417 := cornerPower qLo qHi (56970115/67108864:ℚ) (7713601409093,7713601409109) (by decide +kernel)

private def pw418 := cornerPower qLo qHi (31804291/67108864:ℚ) (3062005054520,3062005054547) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw282,pw414,![pw415,pw416,pw417,pw418]⟩

private def pw419 := cornerPower qLo qHi (65539155/67108864:ℚ) (9631814101254,9631814101259) (by decide +kernel)

private def pw420 := cornerPower qLo qHi (43512749/67108864:ℚ) (5032318512842,5032318512868) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (68678573/67108864:ℚ) (10373258575282,10373258575287) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw0,pw414,![pw419,pw420,pw421,pw420]⟩

private def gap24Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (5/8:ℚ) pw14.cert.values.hi

private theorem gap24 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111010 : CornerCheck form profiles criticalQ box_1111010 :=
  cornerCheck_leaf box_1111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt101 pt109 pt102 pt110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_1111011 : RayRectangle := box_111101.half true true

private def pw422 := cornerPower qLo qHi (34222077/33554432:ℚ) (10317196166343,10317196166348) (by decide +kernel)

private def pw423 := cornerPower qLo qHi (24498179/33554432:ℚ) (6073913789891,6073913789915) (by decide +kernel)

private def pw424 := cornerPower qLo qHi (32886787/33554432:ℚ) (9686474516413,9686474516418) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw0,pw282,![pw422,pw423,pw424,pw423]⟩

private def pw425 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def gap25Cap : ℚ := cornerSeparatedError qHi (5/8:ℚ) (3/4:ℚ) pw425.cert.values.hi

private theorem gap25 : MomentGapBound criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentGapBound_rational_separated pw425 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111011 : CornerCheck form profiles criticalQ box_1111011 :=
  cornerCheck_leaf box_1111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt109 pt108 pt110 pt111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap25Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private theorem check_111101 : CornerCheck form profiles criticalQ box_111101 :=
  cornerCheck_split box_111101 true check_1111010 check_1111011

private theorem check_11110 : CornerCheck form profiles criticalQ box_11110 :=
  cornerCheck_split box_11110 false check_111100 check_111101

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half false false

private def box_1111100 : RayRectangle := box_111110.half true false

private def pw426 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw427 := cornerPower qLo qHi (61211637/67108864:ℚ) (8643452651687,8643452651699) (by decide +kernel)

private def pw428 := cornerPower qLo qHi (64617483/67108864:ℚ) (9418013395565,9418013395572) (by decide +kernel)

private def pw429 := cornerPower qLo qHi (39451659/67108864:ℚ) (4308498879104,4308498879132) (by decide +kernel)

private def pw430 := cornerPower qLo qHi (31063051/67108864:ℚ) (2949669363359,2949669363386) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw3,pw426,![pw427,pw428,pw429,pw430]⟩

private def pw431 := cornerPower qLo qHi (66280395/67108864:ℚ) (9805041708080,9805041708084) (by decide +kernel)

private def pw432 := cornerPower qLo qHi (59548725/67108864:ℚ) (8274250897356,8274250897369) (by decide +kernel)

private def pw433 := cornerPower qLo qHi (51160117/67108864:ℚ) (6504512781150,6504512781172) (by decide +kernel)

private def pw434 := cornerPower qLo qHi (42771509/67108864:ℚ) (4897125254194,4897125254221) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw282,pw426,![pw431,pw432,pw433,pw434]⟩

private def gap26Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (7/8:ℚ) pw294.cert.values.hi

private theorem gap26 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentGapBound_rational_separated pw294 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111100 : CornerCheck form profiles criticalQ box_1111100 :=
  cornerCheck_leaf box_1111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt106 pt112 pt108 pt113 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private def box_1111101 : RayRectangle := box_111110.half true true

private def pw435 := cornerPower qLo qHi (34592697/33554432:ℚ) (10494850001126,10494850001132) (by decide +kernel)

private def pw436 := cornerPower qLo qHi (32516167/33554432:ℚ) (9514027362677,9514027362683) (by decide +kernel)

private def pw437 := cornerPower qLo qHi (24127559/33554432:ℚ) (5928918907605,5928918907629) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw282,pw0,![pw435,pw436,pw437,pw437]⟩

private def pw438 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def gap27Cap : ℚ := cornerSeparatedError qHi (7/8:ℚ) (1:ℚ) pw438.cert.values.hi

private theorem gap27 : MomentGapBound criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentGapBound_rational_separated pw438 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111101 : CornerCheck form profiles criticalQ box_1111101 :=
  cornerCheck_leaf box_1111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt112 pt107 pt113 pt114 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private theorem check_111110 : CornerCheck form profiles criticalQ box_111110 :=
  cornerCheck_split box_111110 true check_1111100 check_1111101

private def box_111111 : RayRectangle := box_11111.half false true

private def box_1111110 : RayRectangle := box_111111.half false false

private def pw439 := cornerPower qLo qHi (65909775/67108864:ℚ) (9718285453703,9718285453708) (by decide +kernel)

private def pw440 := cornerPower qLo qHi (51530737/67108864:ℚ) (6579355471189,6579355471211) (by decide +kernel)

private def pw441 := cornerPower qLo qHi (59919345/67108864:ℚ) (8356020753210,8356020753223) (by decide +kernel)

private def pw442 := cornerPower qLo qHi (43142129/67108864:ℚ) (4964552038342,4964552038369) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw426,pw282,![pw439,pw440,pw441,pw442]⟩

private def pw443 := cornerPower qLo qHi (71719773/67108864:ℚ) (11110675481622,11110675481633) (by decide +kernel)

private def pw444 := cornerPower qLo qHi (62497955/67108864:ℚ) (8933103010994,8933103011004) (by decide +kernel)

private def pw445 := cornerPower qLo qHi (54109347/67108864:ℚ) (7108761916794,7108761916813) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw426,pw0,![pw443,pw444,pw445,pw445]⟩

private theorem check_1111110 : CornerCheck form profiles criticalQ box_1111110 :=
  cornerCheck_leaf box_1111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt108 pt114 pt115 pt116 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap26Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private def box_1111111 : RayRectangle := box_111111.half false true

private def pw446 := cornerPower qLo qHi (9281769/8388608:ℚ) (11739365060138,11739365060154) (by decide +kernel)

private def pw447 := cornerPower qLo qHi (7495447/8388608:ℚ) (8365799246633,8365799246646) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw446,pw447,pw447,pw447]⟩

private theorem check_1111111 : CornerCheck form profiles criticalQ box_1111111 :=
  cornerCheck_leaf box_1111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt115 pt116 pt111 pt117 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_111111 : CornerCheck form profiles criticalQ box_111111 :=
  cornerCheck_split box_111111 false check_1111110 check_1111111

private theorem check_11111 : CornerCheck form profiles criticalQ box_11111 :=
  cornerCheck_split box_11111 false check_111110 check_111111

private theorem check_1111 : CornerCheck form profiles criticalQ box_1111 :=
  cornerCheck_split box_1111 true check_11110 check_11111

private theorem check_111 : CornerCheck form profiles criticalQ box_111 :=
  cornerCheck_split box_111 false check_1110 check_1111

private theorem check_11 : CornerCheck form profiles criticalQ box_11 :=
  cornerCheck_split box_11 true check_110 check_111

private theorem check_1 : CornerCheck form profiles criticalQ box_1 :=
  cornerCheck_split box_1 false check_10 check_11

private theorem check_root : CornerCheck form profiles criticalQ box_root :=
  cornerCheck_split box_root true check_0 check_1

def weights : Fin 6 → Fin 4 → ℚ := ![![(23/50:ℚ), (13/50:ℚ), (4/25:ℚ), (3/25:ℚ)], ![(23/50:ℚ), (9/50:ℚ), (6/25:ℚ), (3/25:ℚ)], ![(23/50:ℚ), (9/50:ℚ), (4/25:ℚ), (1/5:ℚ)], ![(19/50:ℚ), (13/50:ℚ), (6/25:ℚ), (3/25:ℚ)], ![(19/50:ℚ), (13/50:ℚ), (4/25:ℚ), (1/5:ℚ)], ![(19/50:ℚ), (9/50:ℚ), (6/25:ℚ), (1/5:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(67563823/250000000:ℚ), (69696627/200000000:ℚ), (381261573/1000000000:ℚ)], ![(331332509/1000000000:ℚ), (289037063/1000000000:ℚ), (94907607/250000000:ℚ)], ![(328487623/1000000000:ℚ), (345879547/1000000000:ℚ), (32563283/100000000:ℚ)], ![(313592571/1000000000:ℚ), (162419981/500000000:ℚ), (361567467/1000000000:ℚ)], ![(39761161/125000000:ℚ), (86642919/250000000:ℚ), (83834759/250000000:ℚ)], ![(340913947/1000000000:ℚ), (326803641/1000000000:ℚ), (83070603/250000000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) (j : Fin 6) :
    RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 2 x y) (cornerShift 2 center x y) := by
  have hX : box_root.horizontal.Contains x := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hx
  have hY : box_root.vertical.Contains y := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hy
  have H := check_root x y hX hY
  have Hv := List.forall_iff_forall_mem.mp H (profiles.get j) (List.get_mem _ _)
  apply rayBudget_of_corner
  fin_cases j <;> exact Hv

end HlawkaHigherCornerChart2
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
      let z : Fin 3 → ℝ := ![x, y, 1]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let centralW : Fin 6 → Fin 4 → ℚ := ![![7/20, 27/80, 3/16, 1/8], ![7/20, 21/80, 21/80, 1/8], ![7/20, 21/80, 3/16, 1/5], ![11/40, 27/80, 21/80, 1/8], ![11/40, 27/80, 3/16, 1/5], ![11/40, 21/80, 21/80, 1/5]]
      let centralA : Fin 6 → Fin 3 → ℚ := ![![292143257/1000000000, 44136353/125000000, 354765919/1000000000], ![327922867/1000000000, 327922867/1000000000, 172077133/500000000], ![320111897/1000000000, 335847377/1000000000, 172020363/500000000], ![163156769/500000000, 170565973/500000000, 83138629/250000000], ![39578947/125000000, 346081941/1000000000, 337286483/1000000000], ![335014151/1000000000, 66343351/200000000, 166634547/500000000]]
      let higherW : Fin 6 → Fin 4 → ℚ := ![![23/50, 13/50, 4/25, 3/25], ![23/50, 9/50, 6/25, 3/25], ![23/50, 9/50, 4/25, 1/5], ![19/50, 13/50, 6/25, 3/25], ![19/50, 13/50, 4/25, 1/5], ![19/50, 9/50, 6/25, 1/5]]
      let higherA : Fin 6 → Fin 3 → ℚ := ![![67563823/250000000, 69696627/200000000, 381261573/1000000000], ![331332509/1000000000, 289037063/1000000000, 94907607/250000000], ![328487623/1000000000, 345879547/1000000000, 32563283/100000000], ![313592571/1000000000, 162419981/500000000, 361567467/1000000000], ![39761161/125000000, 86642919/250000000, 83834759/250000000], ![340913947/1000000000, 326803641/1000000000, 83070603/250000000]]
      (∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(centralW j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(centralA j k:ℝ)*|z k|^q) ∧
      (∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(higherW j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(higherA j k:ℝ)*|z k|^q) := by
  intro x y hx hy
  refine ⟨⟨cornerShift 2 HlawkaCentralCornerChart2.center x y, ?_⟩,
    ⟨cornerShift 2 HlawkaHigherCornerChart2.center x y, ?_⟩⟩
  · intro j
    have H := HlawkaCentralCornerChart2.verified x y hx hy j
    fin_cases j <;> exact H
  · intro j
    have H := HlawkaHigherCornerChart2.verified x y hx hy j
    fin_cases j <;> exact H


#print axioms solution

