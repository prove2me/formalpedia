-- Prove2me | solution 2 for HlawkaSchatten.LpThreshold.critical_budget_thin_weight_interior_strip_ray95_group_2
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:20:09.561428+00:00
-- url     : https://prove2.me/submissions/198f0b02-57f9-4ea9-9cc1-597a8602c91a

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

namespace HlawkaSeamThinStrip111110Chart0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(47/100:ℚ), (321/800:ℚ), (79/800:ℚ), (3/100:ℚ)],![(3175287/25000000:ℚ), (422966803/1000000000:ℚ), (450021717/1000000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (321/800:ℚ), (19/160:ℚ), (1/100:ℚ)],![(127877991/1000000000:ℚ), (403133553/1000000000:ℚ), (58623557/125000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (167/400:ℚ), (33/400:ℚ), (3/100:ℚ)],![(22180207/200000000:ℚ), (109083047/250000000:ℚ), (452766777/1000000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (671/1600:ℚ), (33/400:ℚ), (9/320:ℚ)],![(109143043/1000000000:ℚ), (109196929/250000000:ℚ), (454069241/1000000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (671/1600:ℚ), (161/1600:ℚ), (1/100:ℚ)],![(109927381/1000000000:ℚ), (421358783/1000000000:ℚ), (117178459/250000000:ℚ)]⟩,
  ⟨![(389/800:ℚ), (321/800:ℚ), (33/400:ℚ), (3/100:ℚ)],![(6934579/62500000:ℚ), (85639579/200000000:ℚ), (460848841/1000000000:ℚ)]⟩,
  ⟨![(781/1600:ℚ), (671/1600:ℚ), (33/400:ℚ), (1/100:ℚ)],![(92050901/1000000000:ℚ), (42550079/100000000:ℚ), (482448309/1000000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (321/800:ℚ), (33/400:ℚ), (21/800:ℚ)],![(53717079/500000000:ℚ), (425004009/1000000000:ℚ), (467561833/1000000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (321/800:ℚ), (79/800:ℚ), (1/100:ℚ)],![(10817041/100000000:ℚ), (408008231/1000000000:ℚ), (483821359/1000000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (167/400:ℚ), (33/400:ℚ), (1/100:ℚ)],![(23003049/250000000:ℚ), (423385413/1000000000:ℚ), (484602391/1000000000:ℚ)]⟩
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

private def pw1 := cornerPower qLo qHi (6114183/8388608:ℚ) (6057634633087,6057634633111) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (10663033/8388608:ℚ) (14626438685211,14626438685252) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw1,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (16670295/33554432:ℚ) (3299726324146,3299726324173) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (33661353/33554432:ℚ) (10050551785933,10050551785936) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (33447511/33554432:ℚ) (9949542353908,9949542353911) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (2236753/4194304:ℚ) (3691805948596,3691805948624) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (4054703/4194304:ℚ) (9477628778430,9477628778436) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (4333905/4194304:ℚ) (10532642578456,10532642578462) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw8,pw7,pw9]⟩

private def pw10 := cornerPower qLo qHi (5403515/16777216:ℚ) (1660081649930,1660081649953) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (11373701/16777216:ℚ) (5400446395172,5400446395197) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (13792123/16777216:ℚ) (7330565581551,7330565581569) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw12,pw12]⟩

private def pw13 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw14 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (by decide +kernel)

private def pw17 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw18 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def shift_0000 : Fin 3 → ℚ := ![(7666715/8388608:ℚ), (1612393/4194304:ℚ), (2001057/8388608:ℚ)]

private def mixed_0000 : ℚ := (699443/4194304:ℚ)

private def form_0000 : CornerBilinear := cornerBilinearOf 0 shift_0000 mixed_0000

private theorem check_0000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000) (cross:=mixed_0000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000) (ps:=profiles) box_0000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw16,pw17,pw18] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0001 : RayRectangle := box_000.half false true

private def pw19 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (11320379/33554432:ℚ) (1786790974396,1786790974420) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (22234053/33554432:ℚ) (5208559900288,5208559900314) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (44874811/33554432:ℚ) (15852795594658,15852795594710) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw19,pw0,![pw20,pw21,pw20,pw22]⟩

private def pw23 := cornerPower qLo qHi (1057445/8388608:ℚ) (375347761502,375347761514) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (3136859/8388608:ℚ) (2103352679870,2103352679896) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (5251749/8388608:ℚ) (4760372237683,4760372237710) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (9446053/8388608:ℚ) (12070393366303,12070393366321) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw19,pw3,![pw23,pw24,pw25,pw26]⟩

private def gap1Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw27 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def pw28 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw29 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw30 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def shift_0001 : Fin 3 → ℚ := ![(13916397/16777216:ℚ), (1807753/8388608:ℚ), (1298009/8388608:ℚ)]

private def mixed_0001 : ℚ := (-3605/4194304:ℚ)

private def form_0001 : CornerBilinear := cornerBilinearOf 0 shift_0001 mixed_0001

private theorem check_0001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001) (cross:=mixed_0001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001) (ps:=profiles) box_0001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt3 pt4 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw28,pw29,pw30] (by decide +kernel) (gx:=gap1Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private theorem check_000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_split box_000 false check_0000 check_0001

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half false false

private def box_00100 : RayRectangle := box_0010.half true false

private def box_001000 : RayRectangle := box_00100.half false false

private def pw31 := cornerPower qLo qHi (11383973/33554432:ℚ) (1802726278304,1802726278328) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (30559067/33554432:ℚ) (8622535445216,8622535445228) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (36549797/33554432:ℚ) (11451376810037,11451376810050) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw31,pw32,pw33,pw31]⟩

private def pw34 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (3400913/8388608:ℚ) (2390810277325,2390810277351) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (7084847/8388608:ℚ) (7651173730627,7651173730644) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (7595217/8388608:ℚ) (8542978662706,8542978662718) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (5498065/8388608:ℚ) (5119069575246,5119069575272) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw34,pw3,![pw35,pw36,pw37,pw38]⟩

private def pw39 := cornerPower qLo qHi (2145717/8388608:ℚ) (1152168593146,1152168593165) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (6242891/8388608:ℚ) (6260986058641,6260986058664) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (8437173/8388608:ℚ) (10091915057328,10091915057332) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (4242869/8388608:ℚ) (3394713374523,3394713374551) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw34,pw13,![pw39,pw40,pw41,pw42]⟩

private def pw43 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def gap2Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw15.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw15 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw44 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw44.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw45 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def pw46 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def pw47 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def shift_001000 : Fin 3 → ℚ := ![(12732599/16777216:ℚ), (1658737/4194304:ℚ), (-14933/2097152:ℚ)]

private def mixed_001000 : ℚ := (132769/524288:ℚ)

private def form_001000 : CornerBilinear := cornerBilinearOf 0 shift_001000 mixed_001000

private theorem check_001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000) (cross:=mixed_001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000) (ps:=profiles) box_001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt6 pt7 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw14,pw45,pw46,pw47] (by decide +kernel) (gx:=gap2Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_001001 : RayRectangle := box_00100.half false true

private def pw48 := cornerPower qLo qHi (3475059/16777216:ℚ) (824650002481,824650002498) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (9107853/16777216:ℚ) (3797548188502,3797548188530) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (16057971/16777216:ℚ) (9329092286999,9329092287007) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (11863667/16777216:ℚ) (5773798737838,5773798737862) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw48,pw49,pw50,pw51]⟩

private def gap4Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw52 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def pw53 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def shift_001001 : Fin 3 → ℚ := ![(9466333/8388608:ℚ), (1862713/2097152:ℚ), (166571/262144:ℚ)]

private def mixed_001001 : ℚ := (36371/32768:ℚ)

private def form_001001 : CornerBilinear := cornerBilinearOf 0 shift_001001 mixed_001001

private theorem check_001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001001) (cross:=mixed_001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001001) (ps:=profiles) box_001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt8 pt3 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw52,pw53,pw45,pw29] (by decide +kernel) (gx:=gap4Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private theorem check_00100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100 :=
  adaptiveCornerCheck_split box_00100 false check_001000 check_001001

private def box_00101 : RayRectangle := box_0010.half true true

private def box_001010 : RayRectangle := box_00101.half true false

private def pw54 := cornerPower qLo qHi (9669095/33554432:ℚ) (1391692290058,1391692290080) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (28079641/33554432:ℚ) (7540322673328,7540322673345) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (39029223/33554432:ℚ) (12706822412293,12706822412317) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw0,pw43,![pw54,pw55,pw56,pw54]⟩

private def pw57 := cornerPower qLo qHi (1063865/8388608:ℚ) (378966022738,378966022749) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (4179015/8388608:ℚ) (3314095621724,3314095621752) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (8403897/8388608:ℚ) (10028902776384,10028902776387) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (5258169/8388608:ℚ) (4769598933373,4769598933400) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw3,pw43,![pw57,pw58,pw59,pw60]⟩

private def pw61 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw62 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw62.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw62 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw63 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def pw64 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw65 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private def pw66 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def shift_001010 : Fin 3 → ℚ := ![(11944603/16777216:ℚ), (1995193/8388608:ℚ), (-788643/1048576:ℚ)]

private def mixed_001010 : ℚ := (-244945/262144:ℚ)

private def form_001010 : CornerBilinear := cornerBilinearOf 0 shift_001010 mixed_001010

private theorem check_001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001010) (cross:=mixed_001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001010) (ps:=profiles) box_001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt10 pt9 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw64,pw65,pw66] (by decide +kernel) (gx:=gap0Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_001011 : RayRectangle := box_00101.half true true

private def pw67 := cornerPower qLo qHi (4001751/16777216:ℚ) (1031356133293,1031356133312) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (12775465/16777216:ℚ) (6492777171381,6492777171403) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (20778967/16777216:ℚ) (14036196748184,14036196748219) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw0,pw19,![pw67,pw68,pw69,pw67]⟩

private def pw70 := cornerPower qLo qHi (86361/1048576:ℚ) (191184769746,191184769754) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (437927/1048576:ℚ) (2506023196128,2506023196154) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (1134937/1048576:ℚ) (11336476175230,11336476175243) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (610649/1048576:ℚ) (4244609172301,4244609172329) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw3,pw19,![pw70,pw71,pw72,pw73]⟩

private def gap6Cap : ℚ := 4*(pw61.cert.values.hi)

private theorem gap6 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_uniform pw61 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw74 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def pw75 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (by decide +kernel)

private def shift_001011 : Fin 3 → ℚ := ![(7150409/8388608:ℚ), (1574329/4194304:ℚ), (778929/2097152:ℚ)]

private def mixed_001011 : ℚ := (173685/1048576:ℚ)

private def form_001011 : CornerBilinear := cornerBilinearOf 0 shift_001011 mixed_001011

private theorem check_001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001011) (cross:=mixed_001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001011) (ps:=profiles) box_001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt12 pt11 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw74,pw29,pw75,pw47] (by decide +kernel) (gx:=gap0Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_00101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101 :=
  adaptiveCornerCheck_split box_00101 true check_001010 check_001011

private theorem check_0010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_split box_0010 true check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half false true

private def box_00110 : RayRectangle := box_0011.half true false

private def box_001100 : RayRectangle := box_00110.half false false

private def pw76 := cornerPower qLo qHi (1843031/8388608:ℚ) (905410284169,905410284187) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (4448425/8388608:ℚ) (3659053680579,3659053680607) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (6037335/8388608:ℚ) (5937404332041,5937404332065) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (8134487/8388608:ℚ) (9524130282992,9524130282999) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw76,pw77,pw78,pw79]⟩

private def pw80 := cornerPower qLo qHi (4380813/33554432:ℚ) (396811090809,396811090820) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (12396403/33554432:ℚ) (2063366150078,2063366150103) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (29546637/33554432:ℚ) (8174171834697,8174171834711) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw80,pw81,pw82,pw82]⟩

private def pw83 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def shift_001100 : Fin 3 → ℚ := ![(8231507/8388608:ℚ), (311325/524288:ℚ), (1034297/2097152:ℚ)]

private def mixed_001100 : ℚ := (865601/1048576:ℚ)

private def form_001100 : CornerBilinear := cornerBilinearOf 0 shift_001100 mixed_001100

private theorem check_001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001100) (cross:=mixed_001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001100) (ps:=profiles) box_001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt9 pt14 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw83,pw28,pw17] (by decide +kernel) (gx:=gap3Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_001101 : RayRectangle := box_00110.half false true

private def pw84 := cornerPower qLo qHi (1205935/33554432:ℚ) (51361650126,51361650130) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (7182673/33554432:ℚ) (868810351982,868810351999) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (26371759/33554432:ℚ) (6826464174694,6826464174714) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (34760367/33554432:ℚ) (10575588561006,10575588561013) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw19,pw13,![pw84,pw85,pw86,pw87]⟩

private def gap7Cap : ℚ := 4*(pw43.cert.values.hi)

private theorem gap7 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_uniform pw43 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw88 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def pw89 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw90 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private def shift_001101 : Fin 3 → ℚ := ![(7479653/8388608:ℚ), (246723/1048576:ℚ), (1170459/4194304:ℚ)]

private def mixed_001101 : ℚ := (-16267/524288:ℚ)

private def form_001101 : CornerBilinear := cornerBilinearOf 0 shift_001101 mixed_001101

private theorem check_001101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001101) (cross:=mixed_001101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001101) (ps:=profiles) box_001101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt15 pt5 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw88,pw89,pw90] (by decide +kernel) (gx:=gap7Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private theorem check_00110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_split box_00110 false check_001100 check_001101

private def box_00111 : RayRectangle := box_0011.half true true

private def box_001110 : RayRectangle := box_00111.half false false

private def box_0011100 : RayRectangle := box_001110.half true false

private def pw91 := cornerPower qLo qHi (2807517/33554432:ℚ) (196027869609,196027869617) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (9775395/33554432:ℚ) (1416020030013,1416020030034) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (32167645/33554432:ℚ) (9352907685779,9352907685786) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (27973341/33554432:ℚ) (7495129873163,7495129873181) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw13,pw43,![pw91,pw92,pw93,pw94]⟩

private def pw95 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def shift_0011100 : Fin 3 → ℚ := ![(2210607/2097152:ℚ), (3867723/4194304:ℚ), (822609/1048576:ℚ)]

private def mixed_0011100 : ℚ := (560681/262144:ℚ)

private def form_0011100 : CornerBilinear := cornerBilinearOf 0 shift_0011100 mixed_0011100

private theorem check_0011100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011100) (cross:=mixed_0011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011100) (ps:=profiles) box_0011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt11 pt15 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw27,pw45,pw89] (by decide +kernel) (gx:=gap3Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_0011101 : RayRectangle := box_001110.half true true

private def box_00111010 : RayRectangle := box_0011101.half true false

private def pw96 := cornerPower qLo qHi (3494853/33554432:ℚ) (277369105291,277369105301) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (15379515/33554432:ℚ) (2904044127424,2904044127451) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (34952133/33554432:ℚ) (10668209772465,10668209772472) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (20272069/33554432:ℚ) (4499125199393,4499125199420) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw3,pw61,![pw96,pw97,pw98,pw99]⟩

private def pw100 := cornerPower qLo qHi (857973/16777216:ℚ) (89830346538,89830346544) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (4384907/16777216:ℚ) (1192197017637,1192197017657) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (16586613/16777216:ℚ) (9820534466685,9820534466689) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (13440885/16777216:ℚ) (7036889677269,7036889677289) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw13,pw61,![pw100,pw101,pw102,pw103]⟩

private def pw104 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw105 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap8Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw105.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw105 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw106 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def shift_00111010 : Fin 3 → ℚ := ![(1911465/2097152:ℚ), (2084433/4194304:ℚ), (-373959/1048576:ℚ)]

private def mixed_00111010 : ℚ := (-82741/65536:ℚ)

private def form_00111010 : CornerBilinear := cornerBilinearOf 0 shift_00111010 mixed_00111010

private theorem check_00111010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111010) (cross:=mixed_00111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111010) (ps:=profiles) box_00111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt18 pt17 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw106,pw14,pw18,pw29] (by decide +kernel) (gx:=gap3Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_00111011 : RayRectangle := box_0011101.half true true

private def pw107 := cornerPower qLo qHi (279333/16777216:ℚ) (15170134119,15170134123) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (3914971/16777216:ℚ) (996133200117,996133200135) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (17056549/16777216:ℚ) (10265171145050,10265171145055) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (12862245/16777216:ℚ) (6562818372647,6562818372669) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw13,pw19,![pw107,pw108,pw109,pw110]⟩

private def gap9Cap : ℚ := 4*(pw104.cert.values.hi)

private theorem gap9 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_uniform pw104 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw111 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def pw112 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def shift_00111011 : Fin 3 → ℚ := ![(3782749/4194304:ℚ), (994709/2097152:ℚ), (-534683/1048576:ℚ)]

private def mixed_00111011 : ℚ := (-425979/262144:ℚ)

private def form_00111011 : CornerBilinear := cornerBilinearOf 0 shift_00111011 mixed_00111011

private theorem check_00111011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111011) (cross:=mixed_00111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111011) (ps:=profiles) box_00111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt13 pt19 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw111,pw46,pw112] (by decide +kernel) (gx:=gap3Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_0011101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011101 :=
  adaptiveCornerCheck_split box_0011101 true check_00111010 check_00111011

private theorem check_001110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001110 :=
  adaptiveCornerCheck_split box_001110 true check_0011100 check_0011101

private def box_001111 : RayRectangle := box_00111.half false true

private def box_0011110 : RayRectangle := box_001111.half true false

private def box_00111100 : RayRectangle := box_0011110.half false false

private def pw113 := cornerPower qLo qHi (81165/1048576:ℚ) (173276770357,173276770365) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (312051/1048576:ℚ) (1464591193045,1464591193067) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (867597/1048576:ℚ) (7406044529334,7406044529352) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (998669/1048576:ℚ) (9256208282397,9256208282405) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw43,pw13,![pw113,pw114,pw115,pw116]⟩

private def pw117 := cornerPower qLo qHi (1473601/33554432:ℚ) (70569895722,70569895727) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (6915007/33554432:ℚ) (818056790330,818056790347) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (30833729/33554432:ℚ) (8745690212691,8745690212701) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw43,pw43,![pw117,pw118,pw119,pw119]⟩

private def pw120 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def shift_00111100 : Fin 3 → ℚ := ![(16242839/16777216:ℚ), (1212853/2097152:ℚ), (711545/1048576:ℚ)]

private def mixed_00111100 : ℚ := (449617/262144:ℚ)

private def form_00111100 : CornerBilinear := cornerBilinearOf 0 shift_00111100 mixed_00111100

private theorem check_00111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111100) (cross:=mixed_00111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111100) (ps:=profiles) box_00111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt17 pt21 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw106,pw120,pw28,pw28] (by decide +kernel) (gx:=gap5Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_00111101 : RayRectangle := box_0011110.half false true

private def pw121 := cornerPower qLo qHi (49149/16777216:ℚ) (965972438,965972441) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (2048003/16777216:ℚ) (356707465804,356707465815) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (14729213/16777216:ℚ) (8135526426781,8135526426796) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (16826365/16777216:ℚ) (10046471381852,10046471381855) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw19,pw43,![pw121,pw122,pw123,pw124]⟩

private def pw125 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def shift_00111101 : Fin 3 → ℚ := ![(15767877/16777216:ℚ), (737891/2097152:ℚ), (989515/2097152:ℚ)]

private def mixed_00111101 : ℚ := (8021/131072:ℚ)

private def form_00111101 : CornerBilinear := cornerBilinearOf 0 shift_00111101 mixed_00111101

private theorem check_00111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111101) (cross:=mixed_00111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111101) (ps:=profiles) box_00111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt22 pt16 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw74,pw64,pw18] (by decide +kernel) (gx:=gap6Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_0011110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011110 :=
  adaptiveCornerCheck_split box_0011110 false check_00111100 check_00111101

private def box_0011111 : RayRectangle := box_001111.half true true

private def box_00111110 : RayRectangle := box_0011111.half false false

private def box_001111100 : RayRectangle := box_00111110.half true false

private def pw126 := cornerPower qLo qHi (810315/33554432:ℚ) (27350385932,27350385937) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (5481141/33554432:ℚ) (566013022631,566013022644) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (32267595/33554432:ℚ) (9399010082401,9399010082408) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (30170443/33554432:ℚ) (8449385539244,8449385539256) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw43,pw61,![pw126,pw127,pw128,pw129]⟩

private def shift_001111100 : Fin 3 → ℚ := ![(16446899/16777216:ℚ), (809903/1048576:ℚ), (813575/1048576:ℚ)]

private def mixed_001111100 : ℚ := (428285/131072:ℚ)

private def form_001111100 : CornerBilinear := cornerBilinearOf 0 shift_001111100 mixed_001111100

private theorem check_001111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111100) (cross:=mixed_001111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111100) (ps:=profiles) box_001111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt19 pt22 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw74,pw17,pw64] (by decide +kernel) (gx:=gap5Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_001111101 : RayRectangle := box_00111110.half true true

private def box_0011111010 : RayRectangle := box_001111101.half true false

private def pw130 := cornerPower qLo qHi (449785/16777216:ℚ) (32276822749,32276822754) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (4268807/16777216:ℚ) (1142554931894,1142554931914) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (16702713/16777216:ℚ) (9929707649155,9929707649159) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (13032697/16777216:ℚ) (6701197857775,6701197857796) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw13,pw104,![pw130,pw131,pw132,pw133]⟩

private def pw134 := cornerPower qLo qHi (7821/524288:ℚ) (12745911213,12745911216) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (74099/524288:ℚ) (449951926786,449951926798) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (515725/524288:ℚ) (9742373407039,9742373407043) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (466573/524288:ℚ) (8312298887063,8312298887076) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw43,pw104,![pw134,pw135,pw136,pw137]⟩

private def pw138 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def pw139 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap10Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw139.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw139 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw140 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def shift_0011111010 : Fin 3 → ℚ := ![(1067223/1048576:ℚ), (2204731/2097152:ℚ), (360561/262144:ℚ)]

private def mixed_0011111010 : ℚ := (506605/65536:ℚ)

private def form_0011111010 : CornerBilinear := cornerBilinearOf 0 shift_0011111010 mixed_0011111010

private theorem check_0011111010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011111010) (cross:=mixed_0011111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011111010) (ps:=profiles) box_0011111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt25 pt24 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw105,pw140,pw17,pw89] (by decide +kernel) (gx:=gap5Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_0011111011 : RayRectangle := box_001111101.half true true

private def pw141 := cornerPower qLo qHi (34879/33554432:ℚ) (186965840,186965843) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (4229183/33554432:ℚ) (375263797826,375263797837) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (33519553/33554432:ℚ) (9983529717488,9983529717491) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (29325249/33554432:ℚ) (8077309490115,8077309490129) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw43,pw19,![pw141,pw142,pw143,pw144]⟩

private def gap11Cap : ℚ := 4*(pw138.cert.values.hi)

private theorem gap11 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_uniform pw138 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0011111011 : Fin 3 → ℚ := ![(2018599/2097152:ℚ), (1503607/2097152:ℚ), (-102827/262144:ℚ)]

private def mixed_0011111011 : ℚ := (-194519/65536:ℚ)

private def form_0011111011 : CornerBilinear := cornerBilinearOf 0 shift_0011111011 mixed_0011111011

private theorem check_0011111011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011111011) (cross:=mixed_0011111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011111011) (ps:=profiles) box_0011111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt20 pt26 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw139,pw140,pw45,pw89] (by decide +kernel) (gx:=gap5Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_001111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111101 :=
  adaptiveCornerCheck_split box_001111101 true check_0011111010 check_0011111011

private theorem check_00111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111110 :=
  adaptiveCornerCheck_split box_00111110 true check_001111100 check_001111101

private def box_00111111 : RayRectangle := box_0011111.half false true

private def box_001111110 : RayRectangle := box_00111111.half true false

private def pw145 := cornerPower qLo qHi (184881/33554432:ℚ) (2629029101,2629029104) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (2282033/33554432:ℚ) (141146607204,141146607211) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (31272399/33554432:ℚ) (8943717410087,8943717410097) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (33369551/33554432:ℚ) (9912811260379,9912811260383) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw19,pw61,![pw145,pw146,pw147,pw148]⟩

private def shift_001111110 : Fin 3 → ℚ := ![(4077289/4194304:ℚ), (1482063/2097152:ℚ), (765397/1048576:ℚ)]

private def mixed_001111110 : ℚ := (380107/131072:ℚ)

private def form_001111110 : CornerBilinear := cornerBilinearOf 0 shift_001111110 mixed_001111110

private theorem check_001111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111110) (cross:=mixed_001111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111110) (ps:=profiles) box_001111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt24 pt23 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw105,pw95,pw28,pw45] (by decide +kernel) (gx:=gap6Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_001111111 : RayRectangle := box_00111111.half true true

private def box_0011111110 : RayRectangle := box_001111111.half false false

private def box_00111111100 : RayRectangle := box_0011111110.half true false

private def pw149 := cornerPower qLo qHi (140675/16777216:ℚ) (5114705782,5114705785) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (1956477/16777216:ℚ) (331773301579,331773301590) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (15869315/16777216:ℚ) (9155974776351,9155974776360) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw61,pw61,![pw149,pw150,pw151,pw151]⟩

private def pw152 := cornerPower qLo qHi (64057/33554432:ℚ) (490000408,490000411) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (3081671/33554432:ℚ) (227222611779,227222611788) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (32569913/33554432:ℚ) (9538964123956,9538964123962) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (31521337/33554432:ℚ) (9056820876883,9056820876892) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw61,pw104,![pw152,pw153,pw154,pw155]⟩

private def pw156 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def shift_00111111100 : Fin 3 → ℚ := ![(16279971/16777216:ℚ), (704567/1048576:ℚ), (399473/524288:ℚ)]

private def mixed_00111111100 : ℚ := (46239/16384:ℚ)

private def form_00111111100 : CornerBilinear := cornerBilinearOf 0 shift_00111111100 mixed_00111111100

private theorem check_00111111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111111100) (cross:=mixed_00111111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111111100) (ps:=profiles) box_00111111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt26 pt29 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw139,pw156,pw17,pw28] (by decide +kernel) (gx:=gap8Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_00111111101 : RayRectangle := box_0011111110.half true true

private def pw157 := cornerPower qLo qHi (189461/33554432:ℚ) (2733000125,2733000128) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (2286613/33554432:ℚ) (141595856887,141595856894) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (33364971/33554432:ℚ) (9910654938900,9910654938903) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (31267819/33554432:ℚ) (8941641432140,8941641432150) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw61,pw19,![pw157,pw158,pw159,pw160]⟩

private def shift_00111111101 : Fin 3 → ℚ := ![(16433173/16777216:ℚ), (446997/524288:ℚ), (552675/524288:ℚ)]

private def mixed_00111111101 : ℚ := (281905/32768:ℚ)

private def form_00111111101 : CornerBilinear := cornerBilinearOf 0 shift_00111111101 mixed_00111111101

private theorem check_00111111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111111101) (cross:=mixed_00111111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111111101) (ps:=profiles) box_00111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt27 pt30 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw139,pw106,pw17,pw28] (by decide +kernel) (gx:=gap8Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_0011111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111110 :=
  adaptiveCornerCheck_split box_0011111110 true check_00111111100 check_00111111101

private def box_0011111111 : RayRectangle := box_001111111.half false true

private def box_00111111110 : RayRectangle := box_0011111111.half true false

private def pw161 := cornerPower qLo qHi (510583/33554432:ℚ) (13153452159,13153452162) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (1559159/33554432:ℚ) (77173411068,77173411074) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (31995273/33554432:ℚ) (9273597056971,9273597056979) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (33043849/33554432:ℚ) (9759898886291,9759898886296) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw19,pw104,![pw161,pw162,pw163,pw164]⟩

private def shift_00111111110 : Fin 3 → ℚ := ![(15940931/16777216:ℚ), (365527/1048576:ℚ), (99293/262144:ℚ)]

private def mixed_00111111110 : ℚ := (-108409/32768:ℚ)

private def form_00111111110 : CornerBilinear := cornerBilinearOf 0 shift_00111111110 mixed_00111111110

private theorem check_00111111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111111110) (cross:=mixed_00111111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111111110) (ps:=profiles) box_00111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt30 pt28 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw139,pw62,pw17,pw17] (by decide +kernel) (gx:=gap9Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_00111111111 : RayRectangle := box_0011111111.half true true

private def box_001111111110 : RayRectangle := box_00111111111.half false false

private def pw165 := cornerPower qLo qHi (172061/33554432:ℚ) (2346005192,2346005196) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (2269213/33554432:ℚ) (139891904578,139891904585) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (32333795/33554432:ℚ) (9429591171399,9429591171406) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw104,pw104,![pw165,pw166,pw167,pw167]⟩

private def pw168 := cornerPower qLo qHi (67059/8388608:ℚ) (4742033450,4742033453) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (329203/8388608:ℚ) (59045164727,59045164732) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (8321549/8388608:ℚ) (9873593787898,9873593787902) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (8059405/8388608:ℚ) (9385175193621,9385175193628) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw104,pw19,![pw168,pw169,pw170,pw171]⟩

private def shift_001111111110 : Fin 3 → ℚ := ![(16430205/16777216:ℚ), (445513/524288:ℚ), (36591/32768:ℚ)]

private def mixed_001111111110 : ℚ := (157343/16384:ℚ)

private def form_001111111110 : CornerBilinear := cornerBilinearOf 0 shift_001111111110 mixed_001111111110

private theorem check_001111111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111111110) (cross:=mixed_001111111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111111110) (ps:=profiles) box_001111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt31 pt33 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw139,pw125,pw17,pw28] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_001111111111 : RayRectangle := box_00111111111.half false true

private def box_0011111111110 : RayRectangle := box_001111111111.half true false

private def pw172 := cornerPower qLo qHi (126489/33554432:ℚ) (1440558607,1440558610) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (1699353/33554432:ℚ) (88457469405,88457469410) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (32903655/33554432:ℚ) (9694350268204,9694350268209) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (32379367/33554432:ℚ) (9450664455444,9450664455450) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw104,pw138,![pw172,pw173,pw174,pw175]⟩

private def pw176 := cornerPower qLo qHi (359121/16777216:ℚ) (22591144835,22591144839) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (621265/16777216:ℚ) (53853819432,53853819437) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (16155951/16777216:ℚ) (9419473643073,9419473643079) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (16418095/16777216:ℚ) (9662864703780,9662864703785) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw19,pw138,![pw176,pw177,pw178,pw179]⟩

private def pw180 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def pw181 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap12Cap : ℚ := cornerBlendUpper qHi (-1/32:ℚ) (-1/64:ℚ) pw181.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw181 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0011111111110 : Fin 3 → ℚ := ![(15851315/16777216:ℚ), (-40087/65536:ℚ), (54485/262144:ℚ)]

private def mixed_0011111111110 : ℚ := (-253231/8192:ℚ)

private def form_0011111111110 : CornerBilinear := cornerBilinearOf 0 shift_0011111111110 mixed_0011111111110

private theorem check_0011111111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011111111110) (cross:=mixed_0011111111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011111111110) (ps:=profiles) box_0011111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt35 pt32 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw139,pw125,pw17,pw17] (by decide +kernel) (gx:=gap11Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_0011111111111 : RayRectangle := box_001111111111.half true true

private def box_00111111111110 : RayRectangle := box_0011111111111.half false false

private def pw182 := cornerPower qLo qHi (129291/8388608:ℚ) (13423173637,13423173640) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (391435/8388608:ℚ) (77690331475,77690331480) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (8128245/8388608:ℚ) (9512549433389,9512549433395) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw138,pw138,![pw182,pw183,pw184,pw184]⟩

private def pw185 := cornerPower qLo qHi (303817/16777216:ℚ) (17331032046,17331032049) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (565961/16777216:ℚ) (46455888667,46455888672) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (16473399/16777216:ℚ) (9714504691992,9714504691997) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (16211255/16777216:ℚ) (9470630521624,9470630521630) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw138,pw19,![pw185,pw186,pw187,pw188]⟩

private def gap13Cap : ℚ := 4*(pw180.cert.values.hi)

private theorem gap13 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((0:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_uniform pw180 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_00111111111110 : Fin 3 → ℚ := ![(1978773/2097152:ℚ), (-38627/131072:ℚ), (222951/262144:ℚ)]

private def mixed_00111111111110 : ℚ := (51277/4096:ℚ)

private def form_00111111111110 : CornerBilinear := cornerBilinearOf 0 shift_00111111111110 mixed_00111111111110

private theorem check_00111111111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111111111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111111111110) (cross:=mixed_00111111111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111111111110) (ps:=profiles) box_00111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt34 pt37 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw139,pw105,pw17,pw17] (by decide +kernel) (gx:=gap12Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_00111111111111 : RayRectangle := box_0011111111111.half false true

private def pw189 := cornerPower qLo qHi (477231/16777216:ℚ) (35453722714,35453722718) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (16299985/16777216:ℚ) (9552920299762,9552920299768) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw19,pw19,![pw189,pw189,pw190,pw190]⟩

private def shift_00111111111111 : Fin 3 → ℚ := ![(7911377/8388608:ℚ), (-21171/65536:ℚ), (6481/65536:ℚ)]

private def mixed_00111111111111 : ℚ := (-72875/2048:ℚ)

private def form_00111111111111 : CornerBilinear := cornerBilinearOf 0 shift_00111111111111 mixed_00111111111111

private theorem check_00111111111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111111111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111111111111) (cross:=mixed_00111111111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111111111111) (ps:=profiles) box_00111111111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt38 pt36 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw139,pw105,pw17,pw17] (by decide +kernel) (gx:=gap13Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private theorem check_0011111111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111111111 :=
  adaptiveCornerCheck_split box_0011111111111 false check_00111111111110 check_00111111111111

private theorem check_001111111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111111111 :=
  adaptiveCornerCheck_split box_001111111111 true check_0011111111110 check_0011111111111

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

private def pw191 := cornerPower qLo qHi (87871/16777216:ℚ) (2426049861,2426049864) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (33466561/16777216:ℚ) (29875576322498,29875576322721) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw191,pw191,pw191,pw192]⟩

private def pw193 := cornerPower qLo qHi (4857257/16777216:ℚ) (1402067808994,1402067809015) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (3531351/16777216:ℚ) (845922640891,845922640909) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (28697175/16777216:ℚ) (23414520572836,23414520572973) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw193,pw194,pw194,pw195]⟩

private def gap14Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap14 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw196 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def shift_010 : Fin 3 → ℚ := ![(13916397/16777216:ℚ), (384749/16777216:ℚ), (1298009/8388608:ℚ)]

private def mixed_010 : ℚ := (-2448173/8388608:ℚ)

private def form_010 : CornerBilinear := cornerBilinearOf 0 shift_010 mixed_010

private theorem check_010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010) (cross:=mixed_010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010) (ps:=profiles) box_010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt5 pt40 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw83,pw47,pw196] (by decide +kernel) (gx:=gap14Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def pw197 := cornerPower qLo qHi (344345/16777216:ℚ) (21135737026,21135737029) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (8044263/16777216:ℚ) (3119081046846,3119081046873) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (24821479/16777216:ℚ) (18604346526184,18604346526265) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw197,pw197,pw198,pw199]⟩

private def pw200 := cornerPower qLo qHi (3032609/16777216:ℚ) (664547224061,664547224076) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (1161695/16777216:ℚ) (145222350096,145222350103) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (9550303/16777216:ℚ) (4094070573428,4094070573455) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (22133215/16777216:ℚ) (15513507132323,15513507132372) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw200,pw201,pw202,pw203]⟩

private def gap15Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap15 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw204 := cornerPower (2-qHi) (2-qLo) (2/3:ℚ) (8451144436543,8451144436583) (by decide +kernel)

private def shift_01100 : Fin 3 → ℚ := ![(7479653/8388608:ℚ), (-308807/2097152:ℚ), (1170459/4194304:ℚ)]

private def mixed_01100 : ℚ := (-2352683/2097152:ℚ)

private def form_01100 : CornerBilinear := cornerBilinearOf 0 shift_01100 mixed_01100

private theorem check_01100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100) (cross:=mixed_01100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100) (ps:=profiles) box_01100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt16 pt42 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw156,pw120,pw112,pw204] (by decide +kernel) (gx:=gap15Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_01101 : RayRectangle := box_0110.half true true

private def box_011010 : RayRectangle := box_01101.half false false

private def box_0110100 : RayRectangle := box_011010.half true false

private def pw205 := cornerPower qLo qHi (52059/2097152:ℚ) (28570817215,28570817220) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (1520805/2097152:ℚ) (6009085388503,6009085388526) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (2569381/2097152:ℚ) (13797216292375,13797216292408) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw205,pw205,pw206,pw207]⟩

private def pw208 := cornerPower qLo qHi (3747477/33554432:ℚ) (309812116453,309812116463) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (446827/33554432:ℚ) (10647011359,10647011362) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (25612651/33554432:ℚ) (6517653275076,6517653275098) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (38195563/33554432:ℚ) (12279333187228,12279333187248) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw13,pw43,![pw208,pw209,pw210,pw211]⟩

private def gap16Cap : ℚ := 4*(pw43.cert.values.hi)

private theorem gap16 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_uniform pw43 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0110100 : Fin 3 → ℚ := ![(15767877/16777216:ℚ), (-1458367/4194304:ℚ), (989515/2097152:ℚ)]

private def mixed_0110100 : ℚ := (-112931/32768:ℚ)

private def form_0110100 : CornerBilinear := cornerBilinearOf 0 shift_0110100 mixed_0110100

private theorem check_0110100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110100) (cross:=mixed_0110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110100) (ps:=profiles) box_0110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt23 pt44 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw95,pw89,pw75] (by decide +kernel) (gx:=gap16Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_0110101 : RayRectangle := box_011010.half true true

private def box_01101010 : RayRectangle := box_0110101.half false false

private def box_011010100 : RayRectangle := box_01101010.half true false

private def pw212 := cornerPower qLo qHi (896279/33554432:ℚ) (32089867571,32089867575) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (28463849/33554432:ℚ) (7704500716533,7704500716549) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (36852457/33554432:ℚ) (11602036174747,11602036174761) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw43,pw43,![pw212,pw212,pw213,pw214]⟩

private def pw215 := cornerPower qLo qHi (1077395/16777216:ℚ) (128877760819,128877760825) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (28819/16777216:ℚ) (414489676,414489679) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (14651245/16777216:ℚ) (8067376075120,8067376075134) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (17796973/16777216:ℚ) (10980361499734,10980361499744) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw43,pw61,![pw215,pw216,pw217,pw218]⟩

private def gap17Cap : ℚ := 4*(pw61.cert.values.hi)

private theorem gap17 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_uniform pw61 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw219 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def shift_011010100 : Fin 3 → ℚ := ![(4077289/4194304:ℚ), (-848089/2097152:ℚ), (765397/1048576:ℚ)]

private def mixed_011010100 : ℚ := (-243833/32768:ℚ)

private def form_011010100 : CornerBilinear := cornerBilinearOf 0 shift_011010100 mixed_011010100

private theorem check_011010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010100) (cross:=mixed_011010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010100) (ps:=profiles) box_011010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt28 pt46 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw62,pw64,pw219] (by decide +kernel) (gx:=gap17Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_011010101 : RayRectangle := box_01101010.half true true

private def box_0110101010 : RayRectangle := box_011010101.half false false

private def pw220 := cornerPower qLo qHi (925999/33554432:ℚ) (33792674019,33792674024) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (30531281/33554432:ℚ) (8610112505026,8610112505038) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (34725585/33554432:ℚ) (10558821127322,10558821127329) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw61,pw61,![pw220,pw220,pw221,pw222]⟩

private def pw223 := cornerPower qLo qHi (1085883/16777216:ℚ) (130490729269,130490729275) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (37307/16777216:ℚ) (624030929,624030932) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (15691333/16777216:ℚ) (8993751828610,8993751828620) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (16739909/16777216:ℚ) (9964778586050,9964778586053) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw61,pw19,![pw223,pw224,pw225,pw226]⟩

private def gap18Cap : ℚ := 4*(pw104.cert.values.hi)

private theorem gap18 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_uniform pw104 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0110101010 : Fin 3 → ℚ := ![(7911377/8388608:ℚ), (-21091/131072:ℚ), (278995/1048576:ℚ)]

private def mixed_0110101010 : ℚ := (-238093/32768:ℚ)

private def form_0110101010 : CornerBilinear := cornerBilinearOf 0 shift_0110101010 mixed_0110101010

private theorem check_0110101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101010) (cross:=mixed_0110101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101010) (ps:=profiles) box_0110101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt39 pt48 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw125,pw17,pw18] (by decide +kernel) (gx:=gap18Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_0110101011 : RayRectangle := box_011010101.half false true

private def pw227 := cornerPower qLo qHi (1906915/16777216:ℚ) (318551419550,318551419561) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (190237/16777216:ℚ) (8252289855,8252289858) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (14870301/16777216:ℚ) (8259385723236,8259385723249) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (16967453/16777216:ℚ) (10180314135045,10180314135049) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw43,pw19,![pw227,pw228,pw229,pw230]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw105.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw105 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110101011 : Fin 3 → ℚ := ![(8123757/8388608:ℚ), (-37093/65536:ℚ), (108041/524288:ℚ)]

private def mixed_0110101011 : ℚ := (-413273/65536:ℚ)

private def form_0110101011 : CornerBilinear := cornerBilinearOf 0 shift_0110101011 mixed_0110101011

private theorem check_0110101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101011) (cross:=mixed_0110101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101011) (ps:=profiles) box_0110101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt49 pt47 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw139,pw64,pw18] (by decide +kernel) (gx:=gap19Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_011010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011010101 :=
  adaptiveCornerCheck_split box_011010101 false check_0110101010 check_0110101011

private theorem check_01101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01101010 :=
  adaptiveCornerCheck_split box_01101010 true check_011010100 check_011010101

private def box_01101011 : RayRectangle := box_0110101.half false true

private def pw231 := cornerPower qLo qHi (6251969/33554432:ℚ) (697269132077,697269132093) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (2136639/33554432:ℚ) (127161354838,127161354845) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (27302463/33554432:ℚ) (7212231792104,7212231792122) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (35691071/33554432:ℚ) (11027888112436,11027888112446) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw13,pw19,![pw231,pw232,pw233,pw234]⟩

private def gap20Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw62.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw62 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01101011 : Fin 3 → ℚ := ![(15401525/16777216:ℚ), (-340987/2097152:ℚ), (-616729/1048576:ℚ)]

private def mixed_01101011 : ℚ := (413059/262144:ℚ)

private def form_01101011 : CornerBilinear := cornerBilinearOf 0 shift_01101011 mixed_01101011

private theorem check_01101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101011) (cross:=mixed_01101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101011) (ps:=profiles) box_01101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt50 pt45 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw156,pw125,pw89,pw90] (by decide +kernel) (gx:=gap20Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_0110101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110101 :=
  adaptiveCornerCheck_split box_0110101 false check_01101010 check_01101011

private theorem check_011010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011010 :=
  adaptiveCornerCheck_split box_011010 true check_0110100 check_0110101

private def box_011011 : RayRectangle := box_01101.half false true

private def pw235 := cornerPower qLo qHi (1301775/4194304:ℚ) (1565462070376,1565462070398) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (795377/4194304:ℚ) (717000368342,717000368358) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (2892529/4194304:ℚ) (5549007246675,5549007246700) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (4989681/4194304:ℚ) (13168205077980,13168205078007) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw3,pw19,![pw235,pw236,pw237,pw238]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw44.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011011 : Fin 3 → ℚ := ![(7343739/8388608:ℚ), (32073/4194304:ℚ), (-573691/1048576:ℚ)]

private def mixed_011011 : ℚ := (1070043/1048576:ℚ)

private def form_011011 : CornerBilinear := cornerBilinearOf 0 shift_011011 mixed_011011

private theorem check_011011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011011) (cross:=mixed_011011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011011) (ps:=profiles) box_011011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt51 pt43 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw74,pw95,pw29,pw30] (by decide +kernel) (gx:=gap21Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private theorem check_01101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01101 :=
  adaptiveCornerCheck_split box_01101 false check_011010 check_011011

private theorem check_0110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def pw239 := cornerPower qLo qHi (4510257/8388608:ℚ) (3739991861184,3739991861212) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (3878351/8388608:ℚ) (2944216506413,2944216506441) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (12266959/8388608:ℚ) (18263891865890,18263891865967) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw0,pw19,![pw239,pw240,pw240,pw241]⟩

private def gap22Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw242 := cornerPower (2-qHi) (2-qLo) (32/55:ℚ) (7986893704408,7986893704457) (by decide +kernel)

private def shift_0111 : Fin 3 → ℚ := ![(3497461/4194304:ℚ), (190445/2097152:ℚ), (-1367949/4194304:ℚ)]

private def mixed_0111 : ℚ := (349749/1048576:ℚ)

private def form_0111 : CornerBilinear := cornerBilinearOf 0 shift_0111 mixed_0111

private theorem check_0111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111) (cross:=mixed_0111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111) (ps:=profiles) box_0111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt52 pt41 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw111,pw66,pw242] (by decide +kernel) (gx:=gap22Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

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

private def pw243 := cornerPower qLo qHi (2055499/33554432:ℚ) (119593003995,119593004001) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (14721717/33554432:ℚ) (2709655041565,2709655041592) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (52387147/33554432:ℚ) (20260510843232,20260510843331) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw243,pw244,pw245,pw243]⟩

private def pw246 := cornerPower qLo qHi (1729413/33554432:ℚ) (90950310340,90950310346) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (48602235/33554432:ℚ) (17989973760745,17989973760819) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (15047803/33554432:ℚ) (2805397080089,2805397080116) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw246,pw246,pw247,pw248]⟩

private def pw249 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def pw250 := cornerPower (2-qHi) (2-qLo) (16/25:ℚ) (8309165726911,8309165726954) (by decide +kernel)

private def pw251 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def shift_1000 : Fin 3 → ℚ := ![(7150409/8388608:ℚ), (1574329/4194304:ℚ), (5350681/8388608:ℚ)]

private def mixed_1000 : ℚ := (727519/2097152:ℚ)

private def form_1000 : CornerBilinear := cornerBilinearOf 0 shift_1000 mixed_1000

private theorem check_1000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1000) (cross:=mixed_1000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1000) (ps:=profiles) box_1000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt54 pt13 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw249,pw250,pw251] (by decide +kernel) (gx:=gap0Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_1001 : RayRectangle := box_100.half false true

private def box_10010 : RayRectangle := box_1001.half true false

private def box_100100 : RayRectangle := box_10010.half false false

private def pw252 := cornerPower qLo qHi (330707/33554432:ℚ) (6608142903,6608142906) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (8057901/33554432:ℚ) (1042488825521,1042488825540) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (42273747/33554432:ℚ) (14421312537675,14421312537714) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (17107923/33554432:ℚ) (3438072986660,3438072986688) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw252,pw253,pw254,pw255]⟩

private def pw256 := cornerPower qLo qHi (742555/16777216:ℚ) (71445455932,71445455937) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (20228965/16777216:ℚ) (13451916839346,13451916839375) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (11840357/16777216:ℚ) (5755828482792,5755828482816) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw256,pw256,pw257,pw258]⟩

private def pw259 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def shift_100100 : Fin 3 → ℚ := ![(3782749/4194304:ℚ), (994709/2097152:ℚ), (2539597/4194304:ℚ)]

private def mixed_100100 : ℚ := (389069/1048576:ℚ)

private def form_100100 : CornerBilinear := cornerBilinearOf 0 shift_100100 mixed_100100

private theorem check_100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100100) (cross:=mixed_100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100100) (ps:=profiles) box_100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt56 pt20 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw259,pw16,pw249] (by decide +kernel) (gx:=gap3Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_100101 : RayRectangle := box_10010.half false true

private def box_1001010 : RayRectangle := box_100101.half true false

private def box_10010100 : RayRectangle := box_1001010.half false false

private def pw260 := cornerPower qLo qHi (46687/16777216:ℚ) (890410769,890410772) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (2143839/16777216:ℚ) (383523567605,383523567616) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (18827681/16777216:ℚ) (12005218390323,12005218390340) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (12536225/16777216:ℚ) (6301124404994,6301124405017) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw13,pw43,![pw260,pw261,pw262,pw263]⟩

private def pw264 := cornerPower qLo qHi (339711/8388608:ℚ) (62060098461,62060098466) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (9097473/8388608:ℚ) (11372072397199,11372072397212) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (7000321/8388608:ℚ) (7506999954491,7506999954508) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw43,pw43,![pw264,pw264,pw265,pw266]⟩

private def shift_10010100 : Fin 3 → ℚ := ![(2018599/2097152:ℚ), (1503607/2097152:ℚ), (50631/1048576:ℚ)]

private def mixed_10010100 : ℚ := (-671925/262144:ℚ)

private def form_10010100 : CornerBilinear := cornerBilinearOf 0 shift_10010100 mixed_10010100

private theorem check_10010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010100) (cross:=mixed_10010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010100) (ps:=profiles) box_10010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt58 pt27 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw105,pw44,pw219,pw53] (by decide +kernel) (gx:=gap5Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_10010101 : RayRectangle := box_1001010.half false true

private def box_100101010 : RayRectangle := box_10010101.half true false

private def box_1001010100 : RayRectangle := box_100101010.half false false

private def box_10010101000 : RayRectangle := box_1001010100.half true false

private def box_100101010000 : RayRectangle := box_10010101000.half true false

private def pw267 := cornerPower qLo qHi (113837/33554432:ℚ) (1218956704,1218956707) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (3783853/33554432:ℚ) (314592062002,314592062012) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (33964883/33554432:ℚ) (10194571322769,10194571322774) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (29246291/33554432:ℚ) (8042866735691,8042866735706) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw43,pw138,![pw267,pw268,pw269,pw270]⟩

private def pw271 := cornerPower qLo qHi (638013/33554432:ℚ) (18724307157,18724307161) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (2210877/33554432:ℚ) (134234941354,134234941361) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (33440707/33554432:ℚ) (9946334631666,9946334631670) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (30819267/33554432:ℚ) (8739189577392,8739189577403) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw61,pw138,![pw271,pw272,pw273,pw274]⟩

private def gap23Cap : ℚ := 4*(pw180.cert.values.hi)

private theorem gap23 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_uniform pw180 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_100101010000 : Fin 3 → ℚ := ![(16433173/16777216:ℚ), (446997/524288:ℚ), (-278001/131072:ℚ)]

private def mixed_100101010000 : ℚ := (-184797/8192:ℚ)

private def form_100101010000 : CornerBilinear := cornerBilinearOf 0 shift_100101010000 mixed_100101010000

private theorem check_100101010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010000) (cross:=mixed_100101010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010000) (ps:=profiles) box_100101010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt60 pt31 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw139,pw106,pw45,pw64] (by decide +kernel) (gx:=gap8Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private def box_100101010001 : RayRectangle := box_10010101000.half true true

private def pw275 := cornerPower qLo qHi (111797/16777216:ℚ) (3553549434,3553549437) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (1684661/16777216:ℚ) (261745211021,261745211031) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (17189707/16777216:ℚ) (10392477691638,10392477691644) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (14568267/16777216:ℚ) (7995079260347,7995079260362) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw43,pw104,![pw275,pw276,pw277,pw278]⟩

private def pw279 := cornerPower qLo qHi (13063/524288:ℚ) (28738880777,28738880781) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (29447/524288:ℚ) (104221819025,104221819031) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (527609/524288:ℚ) (10100582194132,10100582194136) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (478457/524288:ℚ) (8650360107746,8650360107757) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw61,pw104,![pw279,pw280,pw281,pw282]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (1/32:ℚ) pw181.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw181 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101010001 : Fin 3 → ℚ := ![(3975327/4194304:ℚ), (306331/524288:ℚ), (-24137/262144:ℚ)]

private def mixed_100101010001 : ℚ := (-44131/8192:ℚ)

private def form_100101010001 : CornerBilinear := cornerBilinearOf 0 shift_100101010001 mixed_100101010001

private theorem check_100101010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010001) (cross:=mixed_100101010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010001) (ps:=profiles) box_100101010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt60 pt62 pt61 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw139,pw62,pw45,pw64] (by decide +kernel) (gx:=gap8Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_10010101000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101000 :=
  adaptiveCornerCheck_split box_10010101000 true check_100101010000 check_100101010001

private def box_10010101001 : RayRectangle := box_1001010100.half true true

private def pw283 := cornerPower qLo qHi (517783/33554432:ℚ) (13448647132,13448647136) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (2614935/33554432:ℚ) (175147323536,175147323544) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (35133801/33554432:ℚ) (10756228387795,10756228387804) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (28842345/33554432:ℚ) (7867510579000,7867510579016) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw43,pw61,![pw283,pw284,pw285,pw286]⟩

private def pw287 := cornerPower qLo qHi (1294795/33554432:ℚ) (57488110616,57488110621) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (34356789/33554432:ℚ) (10381639805068,10381639805074) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (30162485/33554432:ℚ) (8445853440313,8445853440326) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw61,pw61,![pw287,pw287,pw288,pw289]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw139.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw139 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101001 : Fin 3 → ℚ := ![(15952083/16777216:ℚ), (75089/131072:ℚ), (-99049/524288:ℚ)]

private def mixed_10010101001 : ℚ := (-82287/16384:ℚ)

private def form_10010101001 : CornerBilinear := cornerBilinearOf 0 shift_10010101001 mixed_10010101001

private theorem check_10010101001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101001) (cross:=mixed_10010101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101001) (ps:=profiles) box_10010101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt62 pt64 pt63 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw105,pw62,pw18,pw64] (by decide +kernel) (gx:=gap8Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private theorem check_1001010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010100 :=
  adaptiveCornerCheck_split box_1001010100 true check_10010101000 check_10010101001

private def box_1001010101 : RayRectangle := box_100101010.half false true

private def box_10010101010 : RayRectangle := box_1001010101.half true false

private def box_100101010100 : RayRectangle := box_10010101010.half false false

private def box_1001010101000 : RayRectangle := box_100101010100.half true false

private def box_10010101010000 : RayRectangle := box_1001010101000.half true false

private def pw290 := cornerPower qLo qHi (432871/33554432:ℚ) (10124777347,10124777351) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (2267879/33554432:ℚ) (139761582663,139761582670) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (33383705/33554432:ℚ) (9919476235437,9919476235440) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (31024409/33554432:ℚ) (8831567105454,8831567105464) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw61,pw180,![pw290,pw291,pw292,pw293]⟩

private def pw294 := cornerPower qLo qHi (508067/33554432:ℚ) (13050868965,13050868968) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (1294499/33554432:ℚ) (57467282083,57467282088) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (33308509/33554432:ℚ) (9884086147793,9884086147796) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (31997789/33554432:ℚ) (9274752908411,9274752908419) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw104,pw180,![pw294,pw295,pw296,pw297]⟩

private def pw298 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def gap26Cap : ℚ := 4*(pw298.cert.values.hi)

private theorem gap26 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_uniform pw298 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101010000 : Fin 3 → ℚ := ![(16430205/16777216:ℚ), (445513/524288:ℚ), (-26295/32768:ℚ)]

private def mixed_10010101010000 : ℚ := (3579/4096:ℚ)

private def form_10010101010000 : CornerBilinear := cornerBilinearOf 0 shift_10010101010000 mixed_10010101010000

private theorem check_10010101010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101010000) (cross:=mixed_10010101010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101010000) (ps:=profiles) box_10010101010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt66 pt34 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw139,pw125,pw17,pw28] (by decide +kernel) (gx:=gap10Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private def box_10010101010001 : RayRectangle := box_1001010101000.half true true

private def pw299 := cornerPower qLo qHi (709513/33554432:ℚ) (22157532314,22157532318) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (1233801/33554432:ℚ) (53255409267,53255409271) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (33369207/33554432:ℚ) (9912649294848,9912649294852) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (31796343/33554432:ℚ) (9182376963782,9182376963790) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw104,pw138,![pw299,pw300,pw301,pw302]⟩

private def pw303 := cornerPower (2-qHi) (2-qLo) (128:ℚ) (74915409236218,74915409240096) (by decide +kernel)

private def gap27Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (1/64:ℚ) pw303.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw303 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101010001 : Fin 3 → ℚ := ![(16391703/16777216:ℚ), (111349/131072:ℚ), (-33339/65536:ℚ)]

private def mixed_10010101010001 : ℚ := (231/256:ℚ)

private def form_10010101010001 : CornerBilinear := cornerBilinearOf 0 shift_10010101010001 mixed_10010101010001

private theorem check_10010101010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101010001) (cross:=mixed_10010101010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101010001) (ps:=profiles) box_10010101010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt66 pt61 pt67 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw139,pw125,pw17,pw28] (by decide +kernel) (gx:=gap10Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private theorem check_1001010101000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101000 :=
  adaptiveCornerCheck_split box_1001010101000 true check_10010101010000 check_10010101010001

private def box_1001010101001 : RayRectangle := box_100101010100.half true true

private def pw304 := cornerPower qLo qHi (306765/8388608:ℚ) (52794975843,52794975848) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (8343987/8388608:ℚ) (9915823338044,9915823338047) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (7819699/8388608:ℚ) (8946617277851,8946617277861) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw104,pw104,![pw304,pw304,pw305,pw306]⟩

private def shift_1001010101001 : Fin 3 → ℚ := ![(8416639/8388608:ℚ), (193079/131072:ℚ), (-574931/262144:ℚ)]

private def mixed_1001010101001 : ℚ := (-39941/1024:ℚ)

private def form_1001010101001 : CornerBilinear := cornerBilinearOf 0 shift_1001010101001 mixed_1001010101001

private theorem check_1001010101001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101001) (cross:=mixed_1001010101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101001) (ps:=profiles) box_1001010101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt61 pt63 pt68 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw105,pw125,pw45,pw28] (by decide +kernel) (gx:=gap10Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_100101010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010100 :=
  adaptiveCornerCheck_split box_100101010100 true check_1001010101000 check_1001010101001

private def box_100101010101 : RayRectangle := box_10010101010.half false true

private def box_1001010101010 : RayRectangle := box_100101010101.half true false

private def box_10010101010100 : RayRectangle := box_1001010101010.half false false

private def box_100101010101000 : RayRectangle := box_10010101010100.half true false

private def box_1001010101010000 : RayRectangle := box_100101010101000.half true false

private def pw307 := cornerPower qLo qHi (382493/33554432:ℚ) (8321804744,8321804748) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (1299997/33554432:ℚ) (57854612414,57854612419) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (33303011/33554432:ℚ) (9881500412349,9881500412352) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (32123363/33554432:ℚ) (9332509165189,9332509165196) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw104,pw298,![pw307,pw308,pw309,pw310]⟩

private def pw311 := cornerPower qLo qHi (76551/4194304:ℚ) (17547343503,17547343506) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (125703/4194304:ℚ) (38512704541,38512704545) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (4134137/4194304:ℚ) (9773594055591,9773594055596) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (4052217/4194304:ℚ) (9468420406161,9468420406168) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw138,pw298,![pw311,pw312,pw313,pw314]⟩

private def pw315 := cornerPower qLo qHi (1/512:ℚ) (508052633,508052636) (by decide +kernel)

private def gap28Cap : ℚ := 4*(pw315.cert.values.hi)

private theorem gap28 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/256:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_uniform pw315 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010101010000 : Fin 3 → ℚ := ![(1978773/2097152:ℚ), (-38627/131072:ℚ), (170245/65536:ℚ)]

private def mixed_1001010101010000 : ℚ := (109483/1024:ℚ)

private def form_1001010101010000 : CornerBilinear := cornerBilinearOf 0 shift_1001010101010000 mixed_1001010101010000

private theorem check_1001010101010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101010000) (cross:=mixed_1001010101010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101010000) (ps:=profiles) box_1001010101010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt70 pt38 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw139,pw105,pw17,pw28] (by decide +kernel) (gx:=gap12Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private def box_1001010101010001 : RayRectangle := box_100101010101000.half true true

private def pw316 := cornerPower qLo qHi (310975/16777216:ℚ) (17982654227,17982654231) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (442047/16777216:ℚ) (31401158790,31401158794) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (16597313/16777216:ℚ) (9830577435379,9830577435384) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (16204097/16777216:ℚ) (9464003523483,9464003523490) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw138,pw180,![pw316,pw317,pw318,pw319]⟩

private def pw320 := cornerPower (2-qHi) (2-qLo) (256:ℚ) (99887212314924,99887212320832) (by decide +kernel)

private def gap29Cap : ℚ := cornerBlendUpper qHi (1/256:ℚ) (1/128:ℚ) pw320.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((1/256:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw320 (B:=(1/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010101010001 : Fin 3 → ℚ := ![(15828403/16777216:ℚ), (-83803/262144:ℚ), (86013/32768:ℚ)]

private def mixed_1001010101010001 : ℚ := (1813/16:ℚ)

private def form_1001010101010001 : CornerBilinear := cornerBilinearOf 0 shift_1001010101010001 mixed_1001010101010001

private theorem check_1001010101010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101010001) (cross:=mixed_1001010101010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101010001) (ps:=profiles) box_1001010101010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt70 pt67 pt71 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw139,pw105,pw17,pw28] (by decide +kernel) (gx:=gap12Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private theorem check_100101010101000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010101000 :=
  adaptiveCornerCheck_split box_100101010101000 true check_1001010101010000 check_1001010101010001

private def box_100101010101001 : RayRectangle := box_10010101010100.half true true

private def pw321 := cornerPower qLo qHi (747541/33554432:ℚ) (24069101432,24069101436) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (33331179/33554432:ℚ) (9894750593239,9894750593242) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (32282603/33554432:ℚ) (9405939813819,9405939813826) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw138,pw138,![pw321,pw321,pw322,pw323]⟩

private def shift_100101010101001 : Fin 3 → ℚ := ![(16091119/16777216:ℚ), (36203/131072:ℚ), (10167/16384:ℚ)]

private def mixed_100101010101001 : ℚ := (75855/2048:ℚ)

private def form_100101010101001 : CornerBilinear := cornerBilinearOf 0 shift_100101010101001 mixed_100101010101001

private theorem check_100101010101001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010101001) (cross:=mixed_100101010101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010101001) (ps:=profiles) box_100101010101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt67 pt68 pt72 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw139,pw105,pw17,pw28] (by decide +kernel) (gx:=gap12Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private theorem check_10010101010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010100 :=
  adaptiveCornerCheck_split box_10010101010100 true check_100101010101000 check_100101010101001

private def box_10010101010101 : RayRectangle := box_1001010101010.half false true

private def box_100101010101010 : RayRectangle := box_10010101010101.half true false

private def box_1001010101010100 : RayRectangle := box_100101010101010.half false false

private def pw324 := cornerPower qLo qHi (418123/16777216:ℚ) (28750541144,28750541148) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (549195/16777216:ℚ) (44293629840,44293629844) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (16359093/16777216:ℚ) (9607883795907,9607883795912) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (16228021/16777216:ℚ) (9486159469812,9486159469818) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw180,pw19,![pw324,pw325,pw326,pw327]⟩

private def pw328 := cornerPower qLo qHi (217411/8388608:ℚ) (30591600301,30591600305) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (8236733/8388608:ℚ) (9714567314688,9714567314692) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (8105661/8388608:ℚ) (9470692559450,9470692559457) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw180,pw180,![pw328,pw328,pw329,pw330]⟩

private def gap30Cap : ℚ := cornerBlendUpper qHi (-1/64:ℚ) (-1/128:ℚ) pw303.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((-1/128:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw303 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010101010100 : Fin 3 → ℚ := ![(7856179/8388608:ℚ), (-24385/32768:ℚ), (307/512:ℚ)]

private def mixed_1001010101010100 : ℚ := (-9541/512:ℚ)

private def form_1001010101010100 : CornerBilinear := cornerBilinearOf 0 shift_1001010101010100 mixed_1001010101010100

private theorem check_1001010101010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101010100) (cross:=mixed_1001010101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101010100) (ps:=profiles) box_1001010101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt72 pt74 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw139,pw105,pw17,pw28] (by decide +kernel) (gx:=gap30Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private def box_1001010101010101 : RayRectangle := box_100101010101010.half false true

private def box_10010101010101010 : RayRectangle := box_1001010101010101.half true false

private def pw331 := cornerPower qLo qHi (860287/33554432:ℚ) (30071549949,30071549953) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (991359/33554432:ℚ) (37650421212,37650421216) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (32825217/33554432:ℚ) (9657747236699,9657747236704) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (32432001/33554432:ℚ) (9475024929921,9475024929927) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw180,pw298,![pw331,pw332,pw333,pw334]⟩

private def pw335 := cornerPower qLo qHi (1018007/33554432:ℚ) (39267052862,39267052867) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (886935/33554432:ℚ) (31561241810,31561241814) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (32667497/33554432:ℚ) (9584302136569,9584302136575) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (32536425/33554432:ℚ) (9523423724508,9523423724514) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw19,pw298,![pw335,pw336,pw337,pw338]⟩

private def gap31Cap : ℚ := 4*(pw298.cert.values.hi)

private theorem gap31 : MomentBlendGap criticalQ ((-1/128:ℚ):ℝ) ((0:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_uniform pw298 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101010101010 : Fin 3 → ℚ := ![(7911377/8388608:ℚ), (1607/16384:ℚ), (1991/65536:ℚ)]

private def mixed_10010101010101010 : ℚ := (-2469/32:ℚ)

private def form_10010101010101010 : CornerBilinear := cornerBilinearOf 0 shift_10010101010101010 mixed_10010101010101010

private theorem check_10010101010101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101010101010) (cross:=mixed_10010101010101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101010101010) (ps:=profiles) box_10010101010101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt74 pt76 pt39 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw139,pw105,pw17,pw17] (by decide +kernel) (gx:=gap31Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private def box_10010101010101011 : RayRectangle := box_1001010101010101.half true true

private def pw339 := cornerPower qLo qHi (541689/16777216:ℚ) (43337978661,43337978666) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (410617/16777216:ℚ) (27936816428,27936816432) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (16366599/16777216:ℚ) (9614871819234,9614871819240) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (16235527/16777216:ℚ) (9493114694372,9493114694378) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw19,pw180,![pw339,pw340,pw341,pw342]⟩

private def shift_10010101010101011 : Fin 3 → ℚ := ![(3956145/4194304:ℚ), (14683/65536:ℚ), (165/65536:ℚ)]

private def mixed_10010101010101011 : ℚ := (-28007/256:ℚ)

private def form_10010101010101011 : CornerBilinear := cornerBilinearOf 0 shift_10010101010101011 mixed_10010101010101011

private theorem check_10010101010101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101010101011) (cross:=mixed_10010101010101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101010101011) (ps:=profiles) box_10010101010101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt76 pt75 pt77 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw105,pw139,pw17,pw17] (by decide +kernel) (gx:=gap31Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private theorem check_1001010101010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101010101 :=
  adaptiveCornerCheck_split box_1001010101010101 true check_10010101010101010 check_10010101010101011

private theorem check_100101010101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010101010 :=
  adaptiveCornerCheck_split box_100101010101010 false check_1001010101010100 check_1001010101010101

private def box_100101010101011 : RayRectangle := box_10010101010101.half true true

private def box_1001010101010110 : RayRectangle := box_100101010101011.half false false

private def box_10010101010101100 : RayRectangle := box_1001010101010110.half true false

private def pw343 := cornerPower qLo qHi (3/256:ℚ) (8694593040,8694593044) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (634843/33554432:ℚ) (18577068290,18577068293) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (765915/33554432:ℚ) (25013484245,25013484249) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (33312805/33554432:ℚ) (9886106750711,9886106750714) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (32395301/33554432:ℚ) (9458036709510,9458036709517) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw138,pw343,![pw344,pw345,pw346,pw347]⟩

private def pw348 := cornerPower qLo qHi (882289/33554432:ℚ) (31299607851,31299607855) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (751217/33554432:ℚ) (24256965236,24256965240) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (33065359/33554432:ℚ) (9769970446702,9769970446707) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (32409999/33554432:ℚ) (9464838979009,9464838979015) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw180,pw343,![pw348,pw349,pw350,pw351]⟩

private def gap32Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (3/256:ℚ) pw303.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((3/256:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw303 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101010101100 : Fin 3 → ℚ := ![(245073/262144:ℚ), (-58559/65536:ℚ), (53139/65536:ℚ)]

private def mixed_10010101010101100 : ℚ := (31/64:ℚ)

private def form_10010101010101100 : CornerBilinear := cornerBilinearOf 0 shift_10010101010101100 mixed_10010101010101100

private theorem check_10010101010101100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101010101100) (cross:=mixed_10010101010101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101010101100) (ps:=profiles) box_10010101010101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt72 pt79 pt75 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw139,pw139,pw17,pw28] (by decide +kernel) (gx:=gap30Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private def box_10010101010101101 : RayRectangle := box_1001010101010110.half true true

private def box_100101010101011010 : RayRectangle := box_10010101010101101.half false false

private def pw352 := cornerPower qLo qHi (189931/8388608:ℚ) (24693783023,24693783027) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (8296981/8388608:ℚ) (9827431795397,9827431795402) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (8100373/8388608:ℚ) (9460901699079,9460901699086) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw343,pw343,![pw352,pw352,pw353,pw354]⟩

private def pw355 := cornerPower qLo qHi (387631/16777216:ℚ) (25499029422,25499029426) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (322095/16777216:ℚ) (19012444293,19012444297) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (16651729/16777216:ℚ) (9881710629241,9881710629245) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (16192977/16777216:ℚ) (9453711834536,9453711834543) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw343,pw138,![pw355,pw356,pw357,pw358]⟩

private def pw359 := cornerPower (2-qHi) (2-qLo) (256/3:ℚ) (63312094398086,63312094401090) (by decide +kernel)

private def gap33Cap : ℚ := cornerBlendUpper qHi (-1/64:ℚ) (-3/256:ℚ) pw359.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((-3/256:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw359 (B:=(3/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap34Cap : ℚ := cornerBlendUpper qHi (3/256:ℚ) (1/64:ℚ) pw359.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((3/256:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw359 (B:=(3/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101010101011010 : Fin 3 → ℚ := ![(14815023/16777216:ℚ), (-350825/65536:ℚ), (170739/32768:ℚ)]

private def mixed_100101010101011010 : ℚ := (12145/32:ℚ)

private def form_100101010101011010 : CornerBilinear := cornerBilinearOf 0 shift_100101010101011010 mixed_100101010101011010

private theorem check_100101010101011010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010101011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010101011010) (cross:=mixed_100101010101011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010101011010) (ps:=profiles) box_100101010101011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt79 pt73 pt81 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw139,pw139,pw17,pw28] (by decide +kernel) (gx:=gap33Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private def box_100101010101011011 : RayRectangle := box_10010101010101101.half false true

private def pw360 := cornerPower qLo qHi (224421/8388608:ℚ) (32169633798,32169633802) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (158885/8388608:ℚ) (18609405461,18609405465) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (8295259/8388608:ℚ) (9824199241931,9824199241935) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (8098651/8388608:ℚ) (9457714181073,9457714181079) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw180,pw138,![pw360,pw361,pw362,pw363]⟩

private def gap35Cap : ℚ := cornerBlendUpper qHi (-3/256:ℚ) (-1/128:ℚ) pw303.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((-3/256:ℚ):ℝ) ((-1/128:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw303 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101010101011011 : Fin 3 → ℚ := ![(3923781/4194304:ℚ), (-28729/32768:ℚ), (50427/65536:ℚ)]

private def mixed_100101010101011011 : ℚ := (143/256:ℚ)

private def form_100101010101011011 : CornerBilinear := cornerBilinearOf 0 shift_100101010101011011 mixed_100101010101011011

private theorem check_100101010101011011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010101011011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010101011011) (cross:=mixed_100101010101011011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010101011011) (ps:=profiles) box_100101010101011011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt81 pt82 pt80 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw139,pw139,pw17,pw28] (by decide +kernel) (gx:=gap35Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private theorem check_10010101010101101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010101101 :=
  adaptiveCornerCheck_split box_10010101010101101 false check_100101010101011010 check_100101010101011011

private theorem check_1001010101010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101010110 :=
  adaptiveCornerCheck_split box_1001010101010110 true check_10010101010101100 check_10010101010101101

private def box_1001010101010111 : RayRectangle := box_100101010101011.half false true

private def box_10010101010101110 : RayRectangle := box_1001010101010111.half false false

private def pw364 := cornerPower qLo qHi (989919/33554432:ℚ) (37563777752,37563777757) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (858847/33554432:ℚ) (29991809033,29991809037) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (32826657/33554432:ℚ) (9658418751029,9658418751034) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (32433441/33554432:ℚ) (9475691727079,9475691727085) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw298,pw180,![pw364,pw365,pw366,pw367]⟩

private def pw368 := cornerPower qLo qHi (508861/16777216:ℚ) (39249630548,39249630553) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (312253/16777216:ℚ) (18099927642,18099927646) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (16530499/16777216:ℚ) (9767928199395,9767928199399) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (16202819/16777216:ℚ) (9462820509478,9462820509485) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw298,pw138,![pw368,pw369,pw370,pw371]⟩

private def gap36Cap : ℚ := cornerBlendUpper qHi (-1/128:ℚ) (-1/256:ℚ) pw320.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((-1/128:ℚ):ℝ) ((-1/256:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw320 (B:=(1/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101010101110 : Fin 3 → ℚ := ![(3923647/4194304:ℚ), (-859/1024:ℚ), (51753/65536:ℚ)]

private def mixed_10010101010101110 : ℚ := (237/512:ℚ)

private def form_10010101010101110 : CornerBilinear := cornerBilinearOf 0 shift_10010101010101110 mixed_10010101010101110

private theorem check_10010101010101110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101010101110) (cross:=mixed_10010101010101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101010101110) (ps:=profiles) box_10010101010101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt75 pt83 pt84 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw139,pw139,pw17,pw28] (by decide +kernel) (gx:=gap36Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private def box_10010101010101111 : RayRectangle := box_1001010101010111.half false true

private def pw372 := cornerPower qLo qHi (567467/16777216:ℚ) (46651969877,46651969881) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (305323/16777216:ℚ) (17467391444,17467391448) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (16471893/16777216:ℚ) (9713097122662,9713097122667) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (16209749/16777216:ℚ) (9469236099003,9469236099009) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw19,pw138,![pw372,pw373,pw374,pw375]⟩

private def gap37Cap : ℚ := 4*(pw315.cert.values.hi)

private theorem gap37 : MomentBlendGap criticalQ ((-1/256:ℚ):ℝ) ((0:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_uniform pw315 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101010101111 : Fin 3 → ℚ := ![(7872697/8388608:ℚ), (-2085/32768:ℚ), (19879/32768:ℚ)]

private def mixed_10010101010101111 : ℚ := (-23753/512:ℚ)

private def form_10010101010101111 : CornerBilinear := cornerBilinearOf 0 shift_10010101010101111 mixed_10010101010101111

private theorem check_10010101010101111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010101111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101010101111) (cross:=mixed_10010101010101111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101010101111) (ps:=profiles) box_10010101010101111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt84 pt85 pt78 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw105,pw139,pw17,pw28] (by decide +kernel) (gx:=gap37Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private theorem check_1001010101010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101010111 :=
  adaptiveCornerCheck_split box_1001010101010111 false check_10010101010101110 check_10010101010101111

private theorem check_100101010101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010101011 :=
  adaptiveCornerCheck_split box_100101010101011 false check_1001010101010110 check_1001010101010111

private theorem check_10010101010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010101 :=
  adaptiveCornerCheck_split box_10010101010101 true check_100101010101010 check_100101010101011

private theorem check_1001010101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101010 :=
  adaptiveCornerCheck_split box_1001010101010 false check_10010101010100 check_10010101010101

private def box_1001010101011 : RayRectangle := box_100101010101.half true true

private def box_10010101010110 : RayRectangle := box_1001010101011.half false false

private def pw376 := cornerPower qLo qHi (308391/8388608:ℚ) (53239196335,53239196340) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (177319/8388608:ℚ) (22145802640,22145802644) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (8342361/8388608:ℚ) (9912760881461,9912760881465) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (7949145/8388608:ℚ) (9182485442921,9182485442929) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw138,pw104,![pw376,pw377,pw378,pw379]⟩

private def shift_10010101010110 : Fin 3 → ℚ := ![(8223073/8388608:ℚ), (12037/16384:ℚ), (-192355/262144:ℚ)]

private def mixed_10010101010110 : ℚ := (7881/1024:ℚ)

private def form_10010101010110 : CornerBilinear := cornerBilinearOf 0 shift_10010101010110 mixed_10010101010110

private theorem check_10010101010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101010110) (cross:=mixed_10010101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101010110) (ps:=profiles) box_10010101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt68 pt69 pt73 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw105,pw105,pw17,pw28] (by decide +kernel) (gx:=gap12Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_10010101010111 : RayRectangle := box_1001010101011.half false true

private def box_100101010101110 : RayRectangle := box_10010101010111.half false false

private def box_1001010101011100 : RayRectangle := box_100101010101110.half true false

private def box_10010101010111000 : RayRectangle := box_1001010101011100.half false false

private def pw380 := cornerPower qLo qHi (3/128:ℚ) (26083779124,26083779128) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (249899/8388608:ℚ) (38147448078,38147448082) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (184363/8388608:ℚ) (23556274272,23556274276) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (8335317/8388608:ℚ) (9899498035972,9899498035976) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (8007637/8388608:ℚ) (9289807258541,9289807258548) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw138,pw380,![pw381,pw382,pw383,pw384]⟩

private def pw385 := cornerPower qLo qHi (498661/16777216:ℚ) (38009992845,38009992849) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (302053/16777216:ℚ) (17171814402,17171814405) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (16671771/16777216:ℚ) (9900568197112,9900568197116) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (16081947/16777216:ℚ) (9351179149003,9351179149010) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw343,pw380,![pw385,pw386,pw387,pw388]⟩

private def gap38Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (3/128:ℚ) pw181.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((3/128:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw181 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101010111000 : Fin 3 → ℚ := ![(16182941/16777216:ℚ), (-22175/65536:ℚ), (-1003/131072:ℚ)]

private def mixed_10010101010111000 : ℚ := (29995/512:ℚ)

private def form_10010101010111000 : CornerBilinear := cornerBilinearOf 0 shift_10010101010111000 mixed_10010101010111000

private theorem check_10010101010111000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101010111000) (cross:=mixed_10010101010111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101010111000) (ps:=profiles) box_10010101010111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt73 pt88 pt82 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw139,pw139,pw17,pw28] (by decide +kernel) (gx:=gap33Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel) hx hy)

private def box_10010101010111001 : RayRectangle := box_1001010101011100.half false true

private def box_100101010101110010 : RayRectangle := box_10010101010111001.half true false

private def pw389 := cornerPower qLo qHi (5/256:ℚ) (19537599744,19537599748) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (435643/16777216:ℚ) (30683199683,30683199687) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (304571/16777216:ℚ) (17399252987,17399252991) (by decide +kernel)

private def pw392 := cornerPower qLo qHi (16669253/16777216:ℚ) (9898198275862,9898198275866) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (16144965/16777216:ℚ) (9409323636998,9409323637005) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw343,pw389,![pw390,pw391,pw392,pw393]⟩

private def pw394 := cornerPower qLo qHi (228877/8388608:ℚ) (33187884627,33187884631) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (130573/8388608:ℚ) (13634741598,13634741602) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (8323571/8388608:ℚ) (9877396575647,9877396575651) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (8094195/8388608:ℚ) (9449467716949,9449467716956) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw180,pw389,![pw394,pw395,pw396,pw397]⟩

private def gap39Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (5/256:ℚ) pw181.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((5/256:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw181 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101010101110010 : Fin 3 → ℚ := ![(235631/262144:ℚ), (-184843/32768:ℚ), (12757/4096:ℚ)]

private def mixed_100101010101110010 : ℚ := (9775/32:ℚ)

private def form_100101010101110010 : CornerBilinear := cornerBilinearOf 0 shift_100101010101110010 mixed_100101010101110010

private theorem check_100101010101110010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010101110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010101110010) (cross:=mixed_100101010101110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010101110010) (ps:=profiles) box_100101010101110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt82 pt90 pt83 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw139,pw139,pw17,pw28] (by decide +kernel) (gx:=gap35Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel) hx hy)

private def box_100101010101110011 : RayRectangle := box_10010101010111001.half true true

private def pw398 := cornerPower qLo qHi (995387/33554432:ℚ) (37893173232,37893173236) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (471099/33554432:ℚ) (11578137514,11578137517) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (33345477/33554432:ℚ) (9901478855977,9901478855981) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (32296901/33554432:ℚ) (9412543465929,9412543465936) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw180,pw380,![pw398,pw399,pw400,pw401]⟩

private def pw402 := cornerPower (2-qHi) (2-qLo) (256/5:ℚ) (51216645477145,51216645479297) (by decide +kernel)

private def gap40Cap : ℚ := cornerBlendUpper qHi (5/256:ℚ) (3/128:ℚ) pw402.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((5/256:ℚ):ℝ) ((3/128:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw402 (B:=(5/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101010101110011 : Fin 3 → ℚ := ![(15711089/16777216:ℚ), (-209471/65536:ℚ), (77971/65536:ℚ)]

private def mixed_100101010101110011 : ℚ := (46157/256:ℚ)

private def form_100101010101110011 : CornerBilinear := cornerBilinearOf 0 shift_100101010101110011 mixed_100101010101110011

private theorem check_100101010101110011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010101110011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010101110011) (cross:=mixed_100101010101110011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010101110011) (ps:=profiles) box_100101010101110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt90 pt89 pt91 pt92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw139,pw139,pw17,pw28] (by decide +kernel) (gx:=gap35Cap) (gy:=gap40Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel) hx hy)

private theorem check_10010101010111001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010111001 :=
  adaptiveCornerCheck_split box_10010101010111001 true check_100101010101110010 check_100101010101110011

private theorem check_1001010101011100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101011100 :=
  adaptiveCornerCheck_split box_1001010101011100 false check_10010101010111000 check_10010101010111001

private def box_1001010101011101 : RayRectangle := box_100101010101110.half true true

private def pw403 := cornerPower qLo qHi (623659/16777216:ℚ) (54183104243,54183104248) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (230443/16777216:ℚ) (11182836473,11182836477) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (16677845/16777216:ℚ) (9906285858550,9906285858553) (by decide +kernel)

private def pw406 := cornerPower qLo qHi (16022485/16777216:ℚ) (9296437723787,9296437723795) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw180,pw104,![pw403,pw404,pw405,pw406]⟩

private def pw407 := cornerPower (2-qHi) (2-qLo) (128/3:ℚ) (47484070798580,47484070800483) (by decide +kernel)

private def gap41Cap : ℚ := cornerBlendUpper qHi (3/128:ℚ) (1/32:ℚ) pw407.cert.values.hi

private theorem gap41 : MomentBlendGap criticalQ ((3/128:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_separated pw407 (B:=(3/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010101011101 : Fin 3 → ℚ := ![(2074465/2097152:ℚ), (94585/65536:ℚ), (-69411/65536:ℚ)]

private def mixed_1001010101011101 : ℚ := (-17963/1024:ℚ)

private def form_1001010101011101 : CornerBilinear := cornerBilinearOf 0 shift_1001010101011101 mixed_1001010101011101

private theorem check_1001010101011101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101011101) (cross:=mixed_1001010101011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101011101) (ps:=profiles) box_1001010101011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt88 pt87 pt92 pt93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw105,pw139,pw17,pw28] (by decide +kernel) (gx:=gap30Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel) hx hy)

private theorem check_100101010101110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010101110 :=
  adaptiveCornerCheck_split box_100101010101110 true check_1001010101011100 check_1001010101011101

private def box_100101010101111 : RayRectangle := box_10010101010111.half false true

private def box_1001010101011110 : RayRectangle := box_100101010101111.half true false

private def box_10010101010111100 : RayRectangle := box_1001010101011110.half false false

private def box_100101010101111000 : RayRectangle := box_10010101010111100.half true false

private def pw408 := cornerPower qLo qHi (258849/8388608:ℚ) (40335444305,40335444309) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (127777/8388608:ℚ) (13174894997,13174895000) (by decide +kernel)

private def pw410 := cornerPower qLo qHi (8293599/8388608:ℚ) (9821083446972,9821083446976) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (8096991/8388608:ℚ) (9454641803806,9454641803813) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw298,pw389,![pw408,pw409,pw410,pw411]⟩

private def shift_100101010101111000 : Fin 3 → ℚ := ![(981847/1048576:ℚ), (-27551/32768:ℚ), (12003/16384:ℚ)]

private def mixed_100101010101111000 : ℚ := (75/128:ℚ)

private def form_100101010101111000 : CornerBilinear := cornerBilinearOf 0 shift_100101010101111000 mixed_100101010101111000

private theorem check_100101010101111000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010101111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010101111000) (cross:=mixed_100101010101111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010101111000) (ps:=profiles) box_100101010101111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt83 pt91 pt85 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw139,pw139,pw17,pw28] (by decide +kernel) (gx:=gap36Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel) hx hy)

private def box_100101010101111001 : RayRectangle := box_10010101010111100.half true true

private def pw412 := cornerPower qLo qHi (1055255/33554432:ℚ) (41568491927,41568491931) (by decide +kernel)

private def pw413 := cornerPower qLo qHi (399895/33554432:ℚ) (8929824669,8929824672) (by decide +kernel)

private def pw414 := cornerPower qLo qHi (33285609/33554432:ℚ) (9873317815312,9873317815316) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (32368105/33554432:ℚ) (9445455096063,9445455096070) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw298,pw380,![pw412,pw413,pw414,pw415]⟩

private def shift_100101010101111001 : Fin 3 → ℚ := ![(15421127/16777216:ℚ), (-88613/16384:ℚ), (105697/65536:ℚ)]

private def mixed_100101010101111001 : ℚ := (15005/64:ℚ)

private def form_100101010101111001 : CornerBilinear := cornerBilinearOf 0 shift_100101010101111001 mixed_100101010101111001

private theorem check_100101010101111001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010101111001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010101111001) (cross:=mixed_100101010101111001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010101111001) (ps:=profiles) box_100101010101111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt91 pt92 pt94 pt95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw105,pw139,pw17,pw28] (by decide +kernel) (gx:=gap36Cap) (gy:=gap40Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel) hx hy)

private theorem check_10010101010111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010111100 :=
  adaptiveCornerCheck_split box_10010101010111100 true check_100101010101111000 check_100101010101111001

private def box_10010101010111101 : RayRectangle := box_1001010101011110.half false true

private def pw416 := cornerPower qLo qHi (1172175/33554432:ℚ) (49101424257,49101424262) (by decide +kernel)

private def pw417 := cornerPower qLo qHi (385743/33554432:ℚ) (8434154746,8434154749) (by decide +kernel)

private def pw418 := cornerPower qLo qHi (33168689/33554432:ℚ) (9818405750244,9818405750249) (by decide +kernel)

private def pw419 := cornerPower qLo qHi (32382257/33554432:ℚ) (9452001426979,9452001426986) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw19,pw380,![pw416,pw417,pw418,pw419]⟩

private def shift_10010101010111101 : Fin 3 → ℚ := ![(3929191/4194304:ℚ), (-13065/16384:ℚ), (93831/131072:ℚ)]

private def mixed_10010101010111101 : ℚ := (73/128:ℚ)

private def form_10010101010111101 : CornerBilinear := cornerBilinearOf 0 shift_10010101010111101 mixed_10010101010111101

private theorem check_10010101010111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101010111101) (cross:=mixed_10010101010111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101010111101) (ps:=profiles) box_10010101010111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt85 pt95 pt86 pt96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw105,pw139,pw17,pw28] (by decide +kernel) (gx:=gap37Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel) hx hy)

private theorem check_1001010101011110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101011110 :=
  adaptiveCornerCheck_split box_1001010101011110 false check_10010101010111100 check_10010101010111101

private def box_1001010101011111 : RayRectangle := box_100101010101111.half true true

private def box_10010101010111110 : RayRectangle := box_1001010101011111.half false false

private def pw420 := cornerPower qLo qHi (1245815/33554432:ℚ) (54079658755,54079658760) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (328311/33554432:ℚ) (6532421326,6532421329) (by decide +kernel)

private def pw422 := cornerPower qLo qHi (33357193/33554432:ℚ) (9906993355582,9906993355586) (by decide +kernel)

private def pw423 := cornerPower qLo qHi (32177545/33554432:ℚ) (9357470372558,9357470372565) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw298,pw104,![pw420,pw421,pw422,pw423]⟩

private def shift_10010101010111110 : Fin 3 → ℚ := ![(4012415/4194304:ℚ), (-178445/65536:ℚ), (1883/131072:ℚ)]

private def mixed_10010101010111110 : ℚ := (61371/512:ℚ)

private def form_10010101010111110 : CornerBilinear := cornerBilinearOf 0 shift_10010101010111110 mixed_10010101010111110

private theorem check_10010101010111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101010111110) (cross:=mixed_10010101010111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101010111110) (ps:=profiles) box_10010101010111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt92 pt93 pt95 pt97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw105,pw139,pw17,pw28] (by decide +kernel) (gx:=gap36Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel) hx hy)

private def box_10010101010111111 : RayRectangle := box_1001010101011111.half false true

private def pw424 := cornerPower qLo qHi (38911/1048576:ℚ) (54034050307,54034050312) (by decide +kernel)

private def pw425 := cornerPower qLo qHi (6143/1048576:ℚ) (2897450069,2897450072) (by decide +kernel)

private def pw426 := cornerPower qLo qHi (1042433/1048576:ℚ) (9907305451019,9907305451023) (by decide +kernel)

private def pw427 := cornerPower qLo qHi (1009665/1048576:ℚ) (9418262193103,9418262193110) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw19,pw104,![pw424,pw425,pw426,pw427]⟩

private def shift_10010101010111111 : Fin 3 → ℚ := ![(3955993/4194304:ℚ), (-404133/65536:ℚ), (58095/131072:ℚ)]

private def mixed_10010101010111111 : ℚ := (117583/512:ℚ)

private def form_10010101010111111 : CornerBilinear := cornerBilinearOf 0 shift_10010101010111111 mixed_10010101010111111

private theorem check_10010101010111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101010111111) (cross:=mixed_10010101010111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101010111111) (ps:=profiles) box_10010101010111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt95 pt97 pt96 pt98 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw105,pw139,pw17,pw28] (by decide +kernel) (gx:=gap37Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel) hx hy)

private theorem check_1001010101011111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101011111 :=
  adaptiveCornerCheck_split box_1001010101011111 false check_10010101010111110 check_10010101010111111

private theorem check_100101010101111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010101111 :=
  adaptiveCornerCheck_split box_100101010101111 true check_1001010101011110 check_1001010101011111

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

private def pw428 := cornerPower qLo qHi (903735/16777216:ℚ) (97542006757,97542006763) (by decide +kernel)

private def pw429 := cornerPower qLo qHi (379447/16777216:ℚ) (24651037557,24651037561) (by decide +kernel)

private def pw430 := cornerPower qLo qHi (16922057/16777216:ℚ) (10137178023122,10137178023126) (by decide +kernel)

private def pw431 := cornerPower qLo qHi (15349193/16777216:ℚ) (8684923664007,8684923664018) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw104,pw61,![pw428,pw429,pw430,pw431]⟩

private def shift_100101010110 : Fin 3 → ℚ := ![(15861185/16777216:ℚ), (254907/524288:ℚ), (-177769/524288:ℚ)]

private def mixed_100101010110 : ℚ := (-121647/16384:ℚ)

private def form_100101010110 : CornerBilinear := cornerBilinearOf 0 shift_100101010110 mixed_100101010110

private theorem check_100101010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010110) (cross:=mixed_100101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010110) (ps:=profiles) box_100101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt63 pt65 pt69 pt99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw105,pw105,pw45,pw64] (by decide +kernel) (gx:=gap10Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private def box_100101010111 : RayRectangle := box_10010101011.half false true

private def box_1001010101110 : RayRectangle := box_100101010111.half false false

private def box_10010101011100 : RayRectangle := box_1001010101110.half true false

private def pw432 := cornerPower qLo qHi (3/64:ℚ) (78251337374,78251337380) (by decide +kernel)

private def pw433 := cornerPower qLo qHi (761883/16777216:ℚ) (74415302076,74415302081) (by decide +kernel)

private def pw434 := cornerPower qLo qHi (499739/16777216:ℚ) (38140310892,38140310897) (by decide +kernel)

private def pw435 := cornerPower qLo qHi (16801765/16777216:ℚ) (10023201640245,10023201640248) (by decide +kernel)

private def pw436 := cornerPower qLo qHi (15491045/16777216:ℚ) (8812481088262,8812481088272) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw104,pw432,![pw433,pw434,pw435,pw436]⟩

private def pw437 := cornerPower qLo qHi (1755435/33554432:ℚ) (93128864075,93128864081) (by decide +kernel)

private def pw438 := cornerPower qLo qHi (706859/33554432:ℚ) (22026310724,22026310728) (by decide +kernel)

private def pw439 := cornerPower qLo qHi (33371861/33554432:ℚ) (9913898903052,9913898903056) (by decide +kernel)

private def pw440 := cornerPower qLo qHi (31274709/33554432:ℚ) (8944764531942,8944764531952) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw138,pw432,![pw437,pw438,pw439,pw440]⟩

private def gap42Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (3/64:ℚ) pw139.cert.values.hi

private theorem gap42 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((3/64:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_separated pw139 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101011100 : Fin 3 → ℚ := ![(4257805/4194304:ℚ), (352985/131072:ℚ), (-121223/65536:ℚ)]

private def mixed_10010101011100 : ℚ := (-225165/4096:ℚ)

private def form_10010101011100 : CornerBilinear := cornerBilinearOf 0 shift_10010101011100 mixed_10010101011100

private theorem check_10010101011100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101011100) (cross:=mixed_10010101011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101011100) (ps:=profiles) box_10010101011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt69 pt100 pt87 pt101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw105,pw105,pw45,pw28] (by decide +kernel) (gx:=gap12Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel) hx hy)

private def box_10010101011101 : RayRectangle := box_1001010101110.half true true

private def pw441 := cornerPower qLo qHi (2100409/33554432:ℚ) (123760821921,123760821927) (by decide +kernel)

private def pw442 := cornerPower qLo qHi (527545/33554432:ℚ) (13852730225,13852730228) (by decide +kernel)

private def pw443 := cornerPower qLo qHi (33551175/33554432:ℚ) (9998461581376,9998461581379) (by decide +kernel)

private def pw444 := cornerPower qLo qHi (30929735/33554432:ℚ) (8788889896027,8788889896038) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw138,pw61,![pw441,pw442,pw443,pw444]⟩

private def pw445 := cornerPower (2-qHi) (2-qLo) (64/3:ℚ) (35613053098947,35613053100112) (by decide +kernel)

private def gap43Cap : ℚ := cornerBlendUpper qHi (3/64:ℚ) (1/16:ℚ) pw445.cert.values.hi

private theorem gap43 : MomentBlendGap criticalQ ((3/64:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_separated pw445 (B:=(3/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101011101 : Fin 3 → ℚ := ![(4002211/4194304:ℚ), (214285/262144:ℚ), (-36025/65536:ℚ)]

private def mixed_10010101011101 : ℚ := (-30635/2048:ℚ)

private def form_10010101011101 : CornerBilinear := cornerBilinearOf 0 shift_10010101011101 mixed_10010101011101

private theorem check_10010101011101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101011101) (cross:=mixed_10010101011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101011101) (ps:=profiles) box_10010101011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt100 pt99 pt101 pt102 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw139,pw45,pw64] (by decide +kernel) (gx:=gap12Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel) hx hy)

private theorem check_1001010101110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101110 :=
  adaptiveCornerCheck_split box_1001010101110 true check_10010101011100 check_10010101011101

private def box_1001010101111 : RayRectangle := box_100101010111.half false true

private def box_10010101011110 : RayRectangle := box_1001010101111.half false false

private def pw446 := cornerPower qLo qHi (1128719/16777216:ℚ) (138743123889,138743123896) (by decide +kernel)

private def pw447 := cornerPower qLo qHi (211215/16777216:ℚ) (9740448490,9740448493) (by decide +kernel)

private def pw448 := cornerPower qLo qHi (16697073/16777216:ℚ) (9924393856026,9924393856029) (by decide +kernel)

private def pw449 := cornerPower qLo qHi (15517425/16777216:ℚ) (8836278376470,8836278376480) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw180,pw61,![pw446,pw447,pw448,pw449]⟩

private def shift_10010101011110 : Fin 3 → ℚ := ![(16669539/16777216:ℚ), (260593/131072:ℚ), (-629107/524288:ℚ)]

private def mixed_10010101011110 : ℚ := (-143275/4096:ℚ)

private def form_10010101011110 : CornerBilinear := cornerBilinearOf 0 shift_10010101011110 mixed_10010101011110

private theorem check_10010101011110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101011110) (cross:=mixed_10010101011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101011110) (ps:=profiles) box_10010101011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt87 pt102 pt93 pt103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw139,pw17,pw28] (by decide +kernel) (gx:=gap30Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private def box_10010101011111 : RayRectangle := box_1001010101111.half false true

private def box_100101010111110 : RayRectangle := box_10010101011111.half true false

private def pw450 := cornerPower qLo qHi (1755487/33554432:ℚ) (93133236533,93133236539) (by decide +kernel)

private def pw451 := cornerPower qLo qHi (444767/33554432:ℚ) (10569317241,10569317244) (by decide +kernel)

private def pw452 := cornerPower qLo qHi (33371809/33554432:ℚ) (9913874418837,9913874418840) (by decide +kernel)

private def pw453 := cornerPower qLo qHi (31536801/33554432:ℚ) (9063864146089,9063864146098) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw180,pw432,![pw450,pw451,pw452,pw453]⟩

private def pw454 := cornerPower qLo qHi (439359/8388608:ℚ) (93297174252,93297174258) (by decide +kernel)

private def pw455 := cornerPower qLo qHi (46143/8388608:ℚ) (2622068156,2622068159) (by decide +kernel)

private def pw456 := cornerPower qLo qHi (8342465/8388608:ℚ) (9912956747692,9912956747695) (by decide +kernel)

private def pw457 := cornerPower qLo qHi (7949249/8388608:ℚ) (9182675854705,9182675854713) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw19,pw432,![pw454,pw455,pw456,pw457]⟩

private def shift_100101010111110 : Fin 3 → ℚ := ![(2069579/2097152:ℚ), (35367/32768:ℚ), (-62535/65536:ℚ)]

private def mixed_100101010111110 : ℚ := (-4115/2048:ℚ)

private def form_100101010111110 : CornerBilinear := cornerBilinearOf 0 shift_100101010111110 mixed_100101010111110

private theorem check_100101010111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010111110) (cross:=mixed_100101010111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010111110) (ps:=profiles) box_100101010111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt93 pt104 pt98 pt105 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw105,pw139,pw17,pw28] (by decide +kernel) (gx:=gap31Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel) hx hy)

private def box_100101010111111 : RayRectangle := box_10010101011111.half true true

private def pw458 := cornerPower qLo qHi (2268799/33554432:ℚ) (139851455049,139851455056) (by decide +kernel)

private def pw459 := cornerPower qLo qHi (171647/33554432:ℚ) (2337064729,2337064732) (by decide +kernel)

private def pw460 := cornerPower qLo qHi (33382785/33554432:ℚ) (9919042966527,9919042966531) (by decide +kernel)

private def pw461 := cornerPower qLo qHi (31285633/33554432:ℚ) (8949716988579,8949716988589) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw19,pw61,![pw458,pw459,pw460,pw461]⟩

private def shift_100101010111111 : Fin 3 → ℚ := ![(16553869/16777216:ℚ), (157359/131072:ℚ), (-249219/262144:ℚ)]

private def mixed_100101010111111 : ℚ := (-2353/512:ℚ)

private def form_100101010111111 : CornerBilinear := cornerBilinearOf 0 shift_100101010111111 mixed_100101010111111

private theorem check_100101010111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010111111) (cross:=mixed_100101010111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010111111) (ps:=profiles) box_100101010111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt104 pt103 pt105 pt106 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw139,pw17,pw28] (by decide +kernel) (gx:=gap31Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel) hx hy)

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

private def pw462 := cornerPower qLo qHi (1238065/16777216:ℚ) (160642248989,160642248996) (by decide +kernel)

private def pw463 := cornerPower qLo qHi (189489/16777216:ℚ) (8200920978,8200920982) (by decide +kernel)

private def pw464 := cornerPower qLo qHi (17636303/16777216:ℚ) (10823659489169,10823659489177) (by decide +kernel)

private def pw465 := cornerPower qLo qHi (14490575/16777216:ℚ) (7927605993925,7927605993940) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw61,pw43,![pw462,pw463,pw464,pw465]⟩

private def shift_1001010110 : Fin 3 → ℚ := ![(8113509/8388608:ℚ), (305919/524288:ℚ), (-473033/1048576:ℚ)]

private def mixed_1001010110 : ℚ := (-170137/32768:ℚ)

private def form_1001010110 : CornerBilinear := cornerBilinearOf 0 shift_1001010110 mixed_1001010110

private theorem check_1001010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010110) (cross:=mixed_1001010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010110) (ps:=profiles) box_1001010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt64 pt59 pt65 pt107 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw125,pw46,pw89] (by decide +kernel) (gx:=gap8Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_1001010111 : RayRectangle := box_100101011.half false true

private def box_10010101110 : RayRectangle := box_1001010111.half false false

private def pw466 := cornerPower qLo qHi (1607589/16777216:ℚ) (243021432000,243021432009) (by decide +kernel)

private def pw467 := cornerPower qLo qHi (34725/16777216:ℚ) (556977419,556977422) (by decide +kernel)

private def pw468 := cornerPower qLo qHi (17266779/16777216:ℚ) (10466427157920,10466427157926) (by decide +kernel)

private def pw469 := cornerPower qLo qHi (14645339/16777216:ℚ) (8062222376754,8062222376769) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw104,pw43,![pw466,pw467,pw468,pw469]⟩

private def shift_10010101110 : Fin 3 → ℚ := ![(1005697/1048576:ℚ), (118993/262144:ℚ), (-585505/1048576:ℚ)]

private def mixed_10010101110 : ℚ := (-226373/32768:ℚ)

private def form_10010101110 : CornerBilinear := cornerBilinearOf 0 shift_10010101110 mixed_10010101110

private theorem check_10010101110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101110) (cross:=mixed_10010101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101110) (ps:=profiles) box_10010101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt65 pt107 pt99 pt108 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw105,pw18,pw64] (by decide +kernel) (gx:=gap10Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_10010101111 : RayRectangle := box_1001010111.half false true

private def box_100101011110 : RayRectangle := box_10010101111.half false false

private def pw470 := cornerPower qLo qHi (458769/4194304:ℚ) (299741365838,299741365848) (by decide +kernel)

private def pw471 := cornerPower qLo qHi (17/4194304:ℚ) (28414,28417) (by decide +kernel)

private def pw472 := cornerPower qLo qHi (4259823/4194304:ℚ) (10248714899232,10248714899236) (by decide +kernel)

private def pw473 := cornerPower qLo qHi (3669999/4194304:ℚ) (8092482151391,8092482151406) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw138,pw43,![pw470,pw471,pw472,pw473]⟩

private def shift_100101011110 : Fin 3 → ℚ := ![(8057823/8388608:ℚ), (16405/32768:ℚ), (-341601/524288:ℚ)]

private def mixed_100101011110 : ℚ := (-162035/16384:ℚ)

private def form_100101011110 : CornerBilinear := cornerBilinearOf 0 shift_100101011110 mixed_100101011110

private theorem check_100101011110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101011110) (cross:=mixed_100101011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101011110) (ps:=profiles) box_100101011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt99 pt108 pt102 pt109 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw139,pw45,pw64] (by decide +kernel) (gx:=gap12Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_100101011111 : RayRectangle := box_10010101111.half false true

private def pw474 := cornerPower qLo qHi (4133929/33554432:ℚ) (361956099353,361956099364) (by decide +kernel)

private def pw475 := cornerPower qLo qHi (60375/33554432:ℚ) (446116129,446116132) (by decide +kernel)

private def pw476 := cornerPower qLo qHi (33614807/33554432:ℚ) (10028533475980,10028533475983) (by decide +kernel)

private def pw477 := cornerPower qLo qHi (29420503/33554432:ℚ) (8118933071278,8118933071292) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw19,pw43,![pw474,pw475,pw476,pw477]⟩

private def shift_100101011111 : Fin 3 → ℚ := ![(16373547/16777216:ℚ), (389141/262144:ℚ), (-408277/524288:ℚ)]

private def mixed_100101011111 : ℚ := (-295387/16384:ℚ)

private def form_100101011111 : CornerBilinear := cornerBilinearOf 0 shift_100101011111 mixed_100101011111

private theorem check_100101011111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101011111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101011111) (cross:=mixed_100101011111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101011111) (ps:=profiles) box_100101011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt102 pt109 pt106 pt110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw139,pw45,pw64] (by decide +kernel) (gx:=gap13Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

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

private def pw478 := cornerPower qLo qHi (4184759/33554432:ℚ) (369035368108,369035368119) (by decide +kernel)

private def pw479 := cornerPower qLo qHi (9545/33554432:ℚ) (23975309,23975312) (by decide +kernel)

private def pw480 := cornerPower qLo qHi (37758281/33554432:ℚ) (12057266468045,12057266468063) (by decide +kernel)

private def pw481 := cornerPower qLo qHi (25175369/33554432:ℚ) (6342169062262,6342169062285) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw43,pw13,![pw478,pw479,pw480,pw481]⟩

private def pw482 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (by decide +kernel)

private def shift_10010110 : Fin 3 → ℚ := ![(4603249/4194304:ℚ), (2265861/2097152:ℚ), (-1081471/1048576:ℚ)]

private def mixed_10010110 : ℚ := (-1434179/262144:ℚ)

private def form_10010110 : CornerBilinear := cornerBilinearOf 0 shift_10010110 mixed_10010110

private theorem check_10010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010110) (cross:=mixed_10010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010110) (ps:=profiles) box_10010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt58 pt57 pt59 pt111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw106,pw482,pw29] (by decide +kernel) (gx:=gap5Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_10010111 : RayRectangle := box_1001011.half false true

private def pw483 := cornerPower qLo qHi (1776319/8388608:ℚ) (854018959660,854018959678) (by decide +kernel)

private def pw484 := cornerPower qLo qHi (320833/8388608:ℚ) (56683534919,56683534924) (by decide +kernel)

private def pw485 := cornerPower qLo qHi (8709441/8388608:ℚ) (10612934721638,10612934721646) (by decide +kernel)

private def pw486 := cornerPower qLo qHi (6612289/8388608:ℚ) (6858245522971,6858245522992) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw19,pw13,![pw483,pw484,pw485,pw486]⟩

private def shift_10010111 : Fin 3 → ℚ := ![(7807317/8388608:ℚ), (-532501/2097152:ℚ), (-874195/2097152:ℚ)]

private def mixed_10010111 : ℚ := (-18179/32768:ℚ)

private def form_10010111 : CornerBilinear := cornerBilinearOf 0 shift_10010111 mixed_10010111

private theorem check_10010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010111) (cross:=mixed_10010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010111) (ps:=profiles) box_10010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt59 pt111 pt110 pt112 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw105,pw90,pw89] (by decide +kernel) (gx:=gap6Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_1001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001011 :=
  adaptiveCornerCheck_split box_1001011 false check_10010110 check_10010111

private theorem check_100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101 :=
  adaptiveCornerCheck_split box_100101 true check_1001010 check_1001011

private theorem check_10010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010 :=
  adaptiveCornerCheck_split box_10010 false check_100100 check_100101

private def box_10011 : RayRectangle := box_1001.half true true

private def box_100110 : RayRectangle := box_10011.half false false

private def pw487 := cornerPower qLo qHi (1855197/8388608:ℚ) (914901383204,914901383221) (by decide +kernel)

private def pw488 := cornerPower qLo qHi (241955/8388608:ℚ) (36243372131,36243372136) (by decide +kernel)

private def pw489 := cornerPower qLo qHi (10727715/8388608:ℚ) (14767312238276,14767312238318) (by decide +kernel)

private def pw490 := cornerPower qLo qHi (4436259/8388608:ℚ) (3643205418449,3643205418477) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw487,pw488,pw489,pw490]⟩

private def pw491 := cornerPower (2-qHi) (2-qLo) (32/47:ℚ) (8525313722457,8525313722495) (by decide +kernel)

private def shift_100110 : Fin 3 → ℚ := ![(23287525/16777216:ℚ), (6254045/4194304:ℚ), (-1404233/1048576:ℚ)]

private def mixed_100110 : ℚ := (-1937779/524288:ℚ)

private def form_100110 : CornerBilinear := cornerBilinearOf 0 shift_100110 mixed_100110

private theorem check_100110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100110) (cross:=mixed_100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100110) (ps:=profiles) box_100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt56 pt55 pt57 pt113 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw44,pw491,pw66] (by decide +kernel) (gx:=gap3Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_100111 : RayRectangle := box_10011.half false true

private def pw492 := cornerPower qLo qHi (12223315/33554432:ℚ) (2017889770138,2017889770163) (by decide +kernel)

private def pw493 := cornerPower qLo qHi (4553901/33554432:ℚ) (421946053881,421946053893) (by decide +kernel)

private def pw494 := cornerPower qLo qHi (38108333/33554432:ℚ) (12234915447868,12234915447887) (by decide +kernel)

private def pw495 := cornerPower qLo qHi (21331117/33554432:ℚ) (4877309907071,4877309907098) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw19,pw3,![pw492,pw493,pw494,pw495]⟩

private def shift_100111 : Fin 3 → ℚ := ![(14789979/16777216:ℚ), (-2243501/4194304:ℚ), (-923735/4194304:ℚ)]

private def mixed_100111 : ℚ := (817639/1048576:ℚ)

private def form_100111 : CornerBilinear := cornerBilinearOf 0 shift_100111 mixed_100111

private theorem check_100111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100111) (cross:=mixed_100111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100111) (ps:=profiles) box_100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt57 pt113 pt112 pt114 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw106,pw16,pw112] (by decide +kernel) (gx:=gap7Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_10011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10011 :=
  adaptiveCornerCheck_split box_10011 false check_100110 check_100111

private theorem check_1001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001 :=
  adaptiveCornerCheck_split box_1001 true check_10010 check_10011

private theorem check_100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100 :=
  adaptiveCornerCheck_split box_100 false check_1000 check_1001

private def box_101 : RayRectangle := box_10.half true true

private def pw496 := cornerPower qLo qHi (1056301/16777216:ℚ) (124901452579,124901452586) (by decide +kernel)

private def pw497 := cornerPower qLo qHi (32498131/16777216:ℚ) (28516993567085,28516993567289) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw496,pw496,pw497,pw496]⟩

private def pw498 := cornerPower qLo qHi (21756099/33554432:ℚ) (5032217513026,5032217513052) (by decide +kernel)

private def pw499 := cornerPower qLo qHi (11798333/33554432:ℚ) (1907827803204,1907827803228) (by decide +kernel)

private def pw500 := cornerPower qLo qHi (45352765/33554432:ℚ) (16121241718285,16121241718340) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw19,pw0,![pw498,pw499,pw500,pw499]⟩

private def gap44Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap44 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw501 := cornerPower (2-qHi) (2-qLo) (16/31:ℚ) (7599480737076,7599480737133) (by decide +kernel)

private def shift_101 : Fin 3 → ℚ := ![(14086685/16777216:ℚ), (7863085/16777216:ℚ), (-71511/524288:ℚ)]

private def mixed_101 : ℚ := (-5364683/8388608:ℚ)

private def form_101 : CornerBilinear := cornerBilinearOf 0 shift_101 mixed_101

private theorem check_101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101) (cross:=mixed_101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101) (ps:=profiles) box_101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt54 pt115 pt114 pt116 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw47,pw111,pw501,pw47] (by decide +kernel) (gx:=gap44Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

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

private def box_11000000000000 : RayRectangle := box_1100000000000.half false false

private def box_110000000000000 : RayRectangle := box_11000000000000.half true false

private def pw502 := cornerPower qLo qHi (1203567/33554432:ℚ) (51201890809,51201890814) (by decide +kernel)

private def pw503 := cornerPower qLo qHi (679279/33554432:ℚ) (20679798997,20679799001) (by decide +kernel)

private def pw504 := cornerPower qLo qHi (32350865/33554432:ℚ) (9437482602067,9437482602074) (by decide +kernel)

private def pw505 := cornerPower qLo qHi (32875153/33554432:ℚ) (9681043921535,9681043921540) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw138,pw19,![pw502,pw503,pw504,pw505]⟩

private def pw506 := cornerPower qLo qHi (335813/8388608:ℚ) (60935230948,60935230953) (by decide +kernel)

private def pw507 := cornerPower qLo qHi (139205/8388608:ℚ) (15090762041,15090762045) (by decide +kernel)

private def pw508 := cornerPower qLo qHi (8118331/8388608:ℚ) (9494166574064,9494166574070) (by decide +kernel)

private def pw509 := cornerPower qLo qHi (8183867/8388608:ℚ) (9615928657960,9615928657965) (by decide +kernel)

private def pt118 : CornerPoint qLo qHi := ⟨pw138,pw180,![pw506,pw507,pw508,pw509]⟩

private def shift_110000000000000 : Fin 3 → ℚ := ![(7911377/8388608:ℚ), (13039/262144:ℚ), (539/32768:ℚ)]

private def mixed_110000000000000 : ℚ := (-10769/2048:ℚ)

private def form_110000000000000 : CornerBilinear := cornerBilinearOf 0 shift_110000000000000 mixed_110000000000000

private theorem check_110000000000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000000) (cross:=mixed_110000000000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000000) (ps:=profiles) box_110000000000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt78 pt117 pt118 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw105,pw139,pw17,pw17] (by decide +kernel) (gx:=gap23Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private def box_110000000000001 : RayRectangle := box_11000000000000.half true true

private def pw510 := cornerPower qLo qHi (372825/8388608:ℚ) (71918013192,71918013198) (by decide +kernel)

private def pw511 := cornerPower qLo qHi (110681/8388608:ℚ) (10492471907,10492471911) (by decide +kernel)

private def pw512 := cornerPower qLo qHi (8146855/8388608:ℚ) (9547092122315,9547092122321) (by decide +kernel)

private def pt119 : CornerPoint qLo qHi := ⟨pw138,pw138,![pw510,pw511,pw512,pw512]⟩

private def shift_110000000000001 : Fin 3 → ℚ := ![(7872697/8388608:ℚ), (49381/131072:ℚ), (19879/32768:ℚ)]

private def mixed_110000000000001 : ℚ := (-24123/512:ℚ)

private def form_110000000000001 : CornerBilinear := cornerBilinearOf 0 shift_110000000000001 mixed_110000000000001

private theorem check_110000000000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000001) (cross:=mixed_110000000000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000001) (ps:=profiles) box_110000000000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt78 pt86 pt118 pt119 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw105,pw139,pw17,pw17] (by decide +kernel) (gx:=gap23Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private theorem check_11000000000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000000000 :=
  adaptiveCornerCheck_split box_11000000000000 true check_110000000000000 check_110000000000001

private def box_11000000000001 : RayRectangle := box_1100000000000.half false true

private def pw513 := cornerPower qLo qHi (185599/4194304:ℚ) (71421210222,71421210227) (by decide +kernel)

private def pw514 := cornerPower qLo qHi (54527/4194304:ℚ) (10249063149,10249063153) (by decide +kernel)

private def pw515 := cornerPower qLo qHi (4008705/4194304:ℚ) (9307783719208,9307783719216) (by decide +kernel)

private def pw516 := cornerPower qLo qHi (4139777/4194304:ℚ) (9794735796766,9794735796771) (by decide +kernel)

private def pt120 : CornerPoint qLo qHi := ⟨pw104,pw19,![pw513,pw514,pw515,pw516]⟩

private def pw517 := cornerPower qLo qHi (452403/8388608:ℚ) (97725284416,97725284422) (by decide +kernel)

private def pw518 := cornerPower qLo qHi (59187/8388608:ℚ) (3890549232,3890549235) (by decide +kernel)

private def pw519 := cornerPower qLo qHi (8067277/8388608:ℚ) (9399708603283,9399708603289) (by decide +kernel)

private def pw520 := cornerPower qLo qHi (8198349/8388608:ℚ) (9642912567267,9642912567273) (by decide +kernel)

private def pt121 : CornerPoint qLo qHi := ⟨pw104,pw138,![pw517,pw518,pw519,pw520]⟩

private def shift_11000000000001 : Fin 3 → ℚ := ![(7927437/8388608:ℚ), (-19081/262144:ℚ), (5749/131072:ℚ)]

private def mixed_11000000000001 : ℚ := (-37087/4096:ℚ)

private def form_11000000000001 : CornerBilinear := cornerBilinearOf 0 shift_11000000000001 mixed_11000000000001

private theorem check_11000000000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000001) (cross:=mixed_11000000000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000001) (ps:=profiles) box_11000000000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt117 pt119 pt120 pt121 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw105,pw139,pw17,pw17] (by decide +kernel) (gx:=gap24Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private theorem check_1100000000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000000000 :=
  adaptiveCornerCheck_split box_1100000000000 false check_11000000000000 check_11000000000001

private def box_1100000000001 : RayRectangle := box_110000000000.half true true

private def box_11000000000010 : RayRectangle := box_1100000000001.half false false

private def pw521 := cornerPower qLo qHi (1715469/33554432:ℚ) (89790771484,89790771490) (by decide +kernel)

private def pw522 := cornerPower qLo qHi (142605/33554432:ℚ) (1742123499,1742123502) (by decide +kernel)

private def pw523 := cornerPower qLo qHi (32887539/33554432:ℚ) (9686825578582,9686825578587) (by decide +kernel)

private def pw524 := cornerPower qLo qHi (32363251/33554432:ℚ) (9443210153017,9443210153023) (by decide +kernel)

private def pt122 : CornerPoint qLo qHi := ⟨pw138,pw104,![pw521,pw522,pw523,pw524]⟩

private def shift_11000000000010 : Fin 3 → ℚ := ![(3938125/4194304:ℚ), (19729/262144:ℚ), (75963/131072:ℚ)]

private def mixed_11000000000010 : ℚ := (-113951/4096:ℚ)

private def form_11000000000010 : CornerBilinear := cornerBilinearOf 0 shift_11000000000010 mixed_11000000000010

private theorem check_11000000000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000010) (cross:=mixed_11000000000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000010) (ps:=profiles) box_11000000000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt86 pt98 pt119 pt122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw105,pw139,pw17,pw17] (by decide +kernel) (gx:=gap23Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_11000000000011 : RayRectangle := box_1100000000001.half false true

private def pw525 := cornerPower qLo qHi (271139/4194304:ℚ) (130238072314,130238072321) (by decide +kernel)

private def pw526 := cornerPower qLo qHi (8995/4194304:ℚ) (589217957,589217960) (by decide +kernel)

private def pw527 := cornerPower qLo qHi (4054237/4194304:ℚ) (9475902420059,9475902420065) (by decide +kernel)

private def pt123 : CornerPoint qLo qHi := ⟨pw104,pw104,![pw525,pw526,pw527,pw527]⟩

private def shift_11000000000011 : Fin 3 → ℚ := ![(7846533/8388608:ℚ), (79163/262144:ℚ), (86653/131072:ℚ)]

private def mixed_11000000000011 : ℚ := (-135331/4096:ℚ)

private def form_11000000000011 : CornerBilinear := cornerBilinearOf 0 shift_11000000000011 mixed_11000000000011

private theorem check_11000000000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000011) (cross:=mixed_11000000000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000011) (ps:=profiles) box_11000000000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt119 pt122 pt121 pt123 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw139,pw17,pw17] (by decide +kernel) (gx:=gap24Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_1100000000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000000001 :=
  adaptiveCornerCheck_split box_1100000000001 false check_11000000000010 check_11000000000011

private theorem check_110000000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000000 :=
  adaptiveCornerCheck_split box_110000000000 true check_1100000000000 check_1100000000001

private def box_110000000001 : RayRectangle := box_11000000000.half false true

private def pw528 := cornerPower qLo qHi (94673/1048576:ℚ) (221160076480,221160076489) (by decide +kernel)

private def pw529 := cornerPower qLo qHi (3631/1048576:ℚ) (1259166066,1259166069) (by decide +kernel)

private def pw530 := cornerPower qLo qHi (986671/1048576:ℚ) (9080574480761,9080574480770) (by decide +kernel)

private def pw531 := cornerPower qLo qHi (1019439/1048576:ℚ) (9563176433681,9563176433687) (by decide +kernel)

private def pt124 : CornerPoint qLo qHi := ⟨pw61,pw104,![pw528,pw529,pw530,pw531]⟩

private def gap45Cap : ℚ := 4*(pw138.cert.values.hi)

private theorem gap45 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_uniform pw138 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000001 : Fin 3 → ℚ := ![(7989699/8388608:ℚ), (-81343/262144:ℚ), (6709/262144:ℚ)]

private def mixed_110000000001 : ℚ := (-86725/8192:ℚ)

private def form_110000000001 : CornerBilinear := cornerBilinearOf 0 shift_110000000001 mixed_110000000001

private theorem check_110000000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000001) (cross:=mixed_110000000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000001) (ps:=profiles) box_110000000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt120 pt123 pt49 pt124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw139,pw28,pw17] (by decide +kernel) (gx:=gap25Cap) (gy:=gap45Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel) hx hy)

private theorem check_11000000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000000 :=
  adaptiveCornerCheck_split box_11000000000 false check_110000000000 check_110000000001

private def box_11000000001 : RayRectangle := box_1100000000.half true true

private def box_110000000010 : RayRectangle := box_11000000001.half false false

private def box_1100000000100 : RayRectangle := box_110000000010.half false false

private def box_11000000001000 : RayRectangle := box_1100000000100.half false false

private def pw532 := cornerPower qLo qHi (1465689/33554432:ℚ) (69970295497,69970295503) (by decide +kernel)

private def pw533 := cornerPower qLo qHi (154969/33554432:ℚ) (1987522518,1987522521) (by decide +kernel)

private def pw534 := cornerPower qLo qHi (33137319/33554432:ℚ) (9803691910811,9803691910815) (by decide +kernel)

private def pw535 := cornerPower qLo qHi (32350887/33554432:ℚ) (9437492774200,9437492774207) (by decide +kernel)

private def pt125 : CornerPoint qLo qHi := ⟨pw180,pw104,![pw532,pw533,pw534,pw535]⟩

private def pw536 := cornerPower qLo qHi (1149725/16777216:ℚ) (142857836615,142857836622) (by decide +kernel)

private def pw537 := cornerPower qLo qHi (29923/16777216:ℚ) (439936680,439936683) (by decide +kernel)

private def pw538 := cornerPower qLo qHi (16676067/16777216:ℚ) (9904612040955,9904612040959) (by decide +kernel)

private def pw539 := cornerPower qLo qHi (15758563/16777216:ℚ) (9054903275159,9054903275168) (by decide +kernel)

private def pt126 : CornerPoint qLo qHi := ⟨pw180,pw61,![pw536,pw537,pw538,pw539]⟩

private def shift_11000000001000 : Fin 3 → ℚ := ![(16555711/16777216:ℚ), (-279351/131072:ℚ), (-499359/524288:ℚ)]

private def mixed_11000000001000 : ℚ := (94943/2048:ℚ)

private def form_11000000001000 : CornerBilinear := cornerBilinearOf 0 shift_11000000001000 mixed_11000000001000

private theorem check_11000000001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001000) (cross:=mixed_11000000001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001000) (ps:=profiles) box_11000000001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt98 pt106 pt125 pt126 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw139,pw17,pw28] (by decide +kernel) (gx:=gap26Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private def box_11000000001001 : RayRectangle := box_1100000000100.half false true

private def pw540 := cornerPower qLo qHi (2498833/33554432:ℚ) (162982972881,162982972889) (by decide +kernel)

private def pw541 := cornerPower qLo qHi (122607/33554432:ℚ) (1371116991,1371116994) (by decide +kernel)

private def pw542 := cornerPower qLo qHi (33152751/33554432:ℚ) (9810929145212,9810929145217) (by decide +kernel)

private def pw543 := cornerPower qLo qHi (31579887/33554432:ℚ) (9083498851581,9083498851590) (by decide +kernel)

private def pt127 : CornerPoint qLo qHi := ⟨pw138,pw61,![pw540,pw541,pw542,pw543]⟩

private def shift_11000000001001 : Fin 3 → ℚ := ![(16445465/16777216:ℚ), (-169105/131072:ℚ), (-179935/262144:ℚ)]

private def mixed_11000000001001 : ℚ := (50397/4096:ℚ)

private def form_11000000001001 : CornerBilinear := cornerBilinearOf 0 shift_11000000001001 mixed_11000000001001

private theorem check_11000000001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001001) (cross:=mixed_11000000001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001001) (ps:=profiles) box_11000000001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt125 pt126 pt122 pt127 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw139,pw17,pw28] (by decide +kernel) (gx:=gap27Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private theorem check_1100000000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000000100 :=
  adaptiveCornerCheck_split box_1100000000100 false check_11000000001000 check_11000000001001

private def box_1100000000101 : RayRectangle := box_110000000010.half false true

private def pw544 := cornerPower qLo qHi (2869269/33554432:ℚ) (202905550391,202905550399) (by decide +kernel)

private def pw545 := cornerPower qLo qHi (276459/33554432:ℚ) (4974498292,4974498295) (by decide +kernel)

private def pw546 := cornerPower qLo qHi (32782315/33554432:ℚ) (9637748678767,9637748678772) (by decide +kernel)

private def pw547 := cornerPower qLo qHi (31733739/33554432:ℚ) (9153738561693,9153738561701) (by decide +kernel)

private def pt128 : CornerPoint qLo qHi := ⟨pw104,pw61,![pw544,pw545,pw546,pw547]⟩

private def shift_1100000000101 : Fin 3 → ℚ := ![(16381961/16777216:ℚ), (-137353/131072:ℚ), (-342283/524288:ℚ)]

private def mixed_1100000000101 : ℚ := (83207/8192:ℚ)

private def form_1100000000101 : CornerBilinear := cornerBilinearOf 0 shift_1100000000101 mixed_1100000000101

private theorem check_1100000000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000101) (cross:=mixed_1100000000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000101) (ps:=profiles) box_1100000000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt122 pt127 pt123 pt128 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw139,pw17,pw28] (by decide +kernel) (gx:=gap24Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private theorem check_110000000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000010 :=
  adaptiveCornerCheck_split box_110000000010 false check_1100000000100 check_1100000000101

private def box_110000000011 : RayRectangle := box_11000000001.half false true

private def pw548 := cornerPower qLo qHi (3546643/33554432:ℚ) (283911978892,283911978902) (by decide +kernel)

private def pw549 := cornerPower qLo qHi (647661/33554432:ℚ) (19175066913,19175066917) (by decide +kernel)

private def pw550 := cornerPower qLo qHi (32104941/33554432:ℚ) (9324027906057,9324027906064) (by decide +kernel)

private def pt129 : CornerPoint qLo qHi := ⟨pw61,pw61,![pw548,pw549,pw550,pw550]⟩

private def shift_110000000011 : Fin 3 → ℚ := ![(16351735/16777216:ℚ), (-259593/262144:ℚ), (-358919/524288:ℚ)]

private def mixed_110000000011 : ℚ := (91525/8192:ℚ)

private def form_110000000011 : CornerBilinear := cornerBilinearOf 0 shift_110000000011 mixed_110000000011

private theorem check_110000000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000011) (cross:=mixed_110000000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000011) (ps:=profiles) box_110000000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt123 pt128 pt124 pt129 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw139,pw17,pw17] (by decide +kernel) (gx:=gap25Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private theorem check_11000000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000001 :=
  adaptiveCornerCheck_split box_11000000001 false check_110000000010 check_110000000011

private theorem check_1100000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000000 :=
  adaptiveCornerCheck_split box_1100000000 true check_11000000000 check_11000000001

private def box_1100000001 : RayRectangle := box_110000000.half false true

private def pw551 := cornerPower qLo qHi (5060625/33554432:ℚ) (498747598366,498747598379) (by decide +kernel)

private def pw552 := cornerPower qLo qHi (1230831/33554432:ℚ) (53052366244,53052366248) (by decide +kernel)

private def pw553 := cornerPower qLo qHi (30590959/33554432:ℚ) (8636802297635,8636802297647) (by decide +kernel)

private def pw554 := cornerPower qLo qHi (32688111/33554432:ℚ) (9593889651198,9593889651203) (by decide +kernel)

private def pt130 : CornerPoint qLo qHi := ⟨pw43,pw61,![pw551,pw552,pw553,pw554]⟩

private def shift_1100000001 : Fin 3 → ℚ := ![(8123757/8388608:ℚ), (-37093/65536:ℚ), (-454383/1048576:ℚ)]

private def mixed_1100000001 : ℚ := (64041/32768:ℚ)

private def form_1100000001 : CornerBilinear := cornerBilinearOf 0 shift_1100000001 mixed_1100000001

private theorem check_1100000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000001) (cross:=mixed_1100000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000001) (ps:=profiles) box_1100000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt129 pt50 pt130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw106,pw105,pw28,pw45] (by decide +kernel) (gx:=gap19Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_110000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000 :=
  adaptiveCornerCheck_split box_110000000 false check_1100000000 check_1100000001

private def box_110000001 : RayRectangle := box_11000000.half true true

private def box_1100000010 : RayRectangle := box_110000001.half false false

private def box_11000000100 : RayRectangle := box_1100000010.half false false

private def box_110000001000 : RayRectangle := box_11000000100.half false false

private def pw555 := cornerPower qLo qHi (1070551/8388608:ℚ) (382747800337,382747800348) (by decide +kernel)

private def pw556 := cornerPower qLo qHi (109097/8388608:ℚ) (10255469048,10255469052) (by decide +kernel)

private def pw557 := cornerPower qLo qHi (8366633/8388608:ℚ) (9958511763587,9958511763591) (by decide +kernel)

private def pw558 := cornerPower qLo qHi (7449129/8388608:ℚ) (8284010722707,8284010722721) (by decide +kernel)

private def pt131 : CornerPoint qLo qHi := ⟨pw138,pw43,![pw555,pw556,pw557,pw558]⟩

private def shift_110000001000 : Fin 3 → ℚ := ![(16373547/16777216:ℚ), (-49649/262144:ℚ), (-408277/524288:ℚ)]

private def mixed_110000001000 : ℚ := (81759/16384:ℚ)

private def form_110000001000 : CornerBilinear := cornerBilinearOf 0 shift_110000001000 mixed_110000001000

private theorem check_110000001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000001000) (cross:=mixed_110000001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000001000) (ps:=profiles) box_110000001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt106 pt110 pt127 pt131 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw106,pw139,pw45,pw28] (by decide +kernel) (gx:=gap23Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_110000001001 : RayRectangle := box_11000000100.half false true

private def pw559 := cornerPower qLo qHi (2184507/16777216:ℚ) (395118504196,395118504208) (by decide +kernel)

private def pw560 := cornerPower qLo qHi (436933/16777216:ℚ) (30827329696,30827329700) (by decide +kernel)

private def pw561 := cornerPower qLo qHi (16689861/16777216:ℚ) (9917600513966,9917600513969) (by decide +kernel)

private def pw562 := cornerPower qLo qHi (15116997/16777216:ℚ) (8477611726682,8477611726695) (by decide +kernel)

private def pt132 : CornerPoint qLo qHi := ⟨pw104,pw43,![pw559,pw560,pw561,pw562]⟩

private def shift_110000001001 : Fin 3 → ℚ := ![(2089477/2097152:ℚ), (-195959/131072:ℚ), (-1018421/1048576:ℚ)]

private def mixed_110000001001 : ℚ := (141813/8192:ℚ)

private def form_110000001001 : CornerBilinear := cornerBilinearOf 0 shift_110000001001 mixed_110000001001

private theorem check_110000001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000001001) (cross:=mixed_110000001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000001001) (ps:=profiles) box_110000001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt127 pt131 pt128 pt132 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw106,pw139,pw17,pw28] (by decide +kernel) (gx:=gap24Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private theorem check_11000000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000100 :=
  adaptiveCornerCheck_split box_11000000100 false check_110000001000 check_110000001001

private def box_11000000101 : RayRectangle := box_1100000010.half false true

private def pw563 := cornerPower qLo qHi (4833851/33554432:ℚ) (463791507585,463791507598) (by decide +kernel)

private def pw564 := cornerPower qLo qHi (1457605/33554432:ℚ) (69359612991,69359612997) (by decide +kernel)

private def pw565 := cornerPower qLo qHi (32914885/33554432:ℚ) (9699594920013,9699594920018) (by decide +kernel)

private def pw566 := cornerPower qLo qHi (30817733/33554432:ℚ) (8738500152621,8738500152632) (by decide +kernel)

private def pt133 : CornerPoint qLo qHi := ⟨pw61,pw43,![pw563,pw564,pw565,pw566]⟩

private def shift_11000000101 : Fin 3 → ℚ := ![(16297603/16777216:ℚ), (-365623/524288:ℚ), (-331853/524288:ℚ)]

private def mixed_11000000101 : ℚ := (212537/32768:ℚ)

private def form_11000000101 : CornerBilinear := cornerBilinearOf 0 shift_11000000101 mixed_11000000101

private theorem check_11000000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000101) (cross:=mixed_11000000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000101) (ps:=profiles) box_11000000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt128 pt132 pt129 pt133 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw106,pw105,pw17,pw28] (by decide +kernel) (gx:=gap25Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private theorem check_1100000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000010 :=
  adaptiveCornerCheck_split box_1100000010 false check_11000000100 check_11000000101

private def box_1100000011 : RayRectangle := box_110000001.half false true

private def pw567 := cornerPower qLo qHi (1497163/8388608:ℚ) (651299993904,651299993919) (by decide +kernel)

private def pw568 := cornerPower qLo qHi (599989/8388608:ℚ) (152880317894,152880317901) (by decide +kernel)

private def pw569 := cornerPower qLo qHi (7940021/8388608:ℚ) (9165786143433,9165786143442) (by decide +kernel)

private def pt134 : CornerPoint qLo qHi := ⟨pw43,pw43,![pw567,pw568,pw569,pw569]⟩

private def shift_1100000011 : Fin 3 → ℚ := ![(512217/524288:ℚ), (-824587/1048576:ℚ), (-597813/1048576:ℚ)]

private def mixed_1100000011 : ℚ := (359181/65536:ℚ)

private def form_1100000011 : CornerBilinear := cornerBilinearOf 0 shift_1100000011 mixed_1100000011

private theorem check_1100000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000011) (cross:=mixed_1100000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000011) (ps:=profiles) box_1100000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt129 pt133 pt130 pt134 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw156,pw125,pw17,pw17] (by decide +kernel) (gx:=gap19Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private theorem check_110000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000001 :=
  adaptiveCornerCheck_split box_110000001 false check_1100000010 check_1100000011

private theorem check_11000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000 :=
  adaptiveCornerCheck_split box_11000000 true check_110000000 check_110000001

private def box_11000001 : RayRectangle := box_1100000.half false true

private def pw570 := cornerPower qLo qHi (4248485/16777216:ℚ) (1133945975982,1133945976002) (by decide +kernel)

private def pw571 := cornerPower qLo qHi (2042971/16777216:ℚ) (355319339714,355319339725) (by decide +kernel)

private def pw572 := cornerPower qLo qHi (14625883/16777216:ℚ) (8045253266080,8045253266095) (by decide +kernel)

private def pw573 := cornerPower qLo qHi (16723035/16777216:ℚ) (9948862967585,9948862967588) (by decide +kernel)

private def pt135 : CornerPoint qLo qHi := ⟨pw13,pw43,![pw570,pw571,pw572,pw573]⟩

private def shift_11000001 : Fin 3 → ℚ := ![(15401525/16777216:ℚ), (-340987/2097152:ℚ), (-7491/2097152:ℚ)]

private def mixed_11000001 : ℚ := (-70179/262144:ℚ)

private def form_11000001 : CornerBilinear := cornerBilinearOf 0 shift_11000001 mixed_11000001

private theorem check_11000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000001) (cross:=mixed_11000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000001) (ps:=profiles) box_11000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt134 pt51 pt135 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw140,pw62,pw28,pw46] (by decide +kernel) (gx:=gap20Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private theorem check_1100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000 :=
  adaptiveCornerCheck_split box_1100000 false check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half true true

private def box_11000010 : RayRectangle := box_1100001.half false false

private def box_110000100 : RayRectangle := box_11000010.half false false

private def box_1100001000 : RayRectangle := box_110000100.half false false

private def pw574 := cornerPower qLo qHi (7730705/33554432:ℚ) (976197304257,976197304276) (by decide +kernel)

private def pw575 := cornerPower qLo qHi (1706479/33554432:ℚ) (89046106648,89046106654) (by decide +kernel)

private def pw576 := cornerPower qLo qHi (34212335/33554432:ℚ) (10312541524405,10312541524410) (by decide +kernel)

private def pw577 := cornerPower qLo qHi (26872303/33554432:ℚ) (7032962237697,7032962237717) (by decide +kernel)

private def pt136 : CornerPoint qLo qHi := ⟨pw104,pw13,![pw574,pw575,pw576,pw577]⟩

private def shift_1100001000 : Fin 3 → ℚ := ![(7807317/8388608:ℚ), (679547/524288:ℚ), (-874195/2097152:ℚ)]

private def mixed_1100001000 : ℚ := (-48793/8192:ℚ)

private def form_1100001000 : CornerBilinear := cornerBilinearOf 0 shift_1100001000 mixed_1100001000

private theorem check_1100001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100001000) (cross:=mixed_1100001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100001000) (ps:=profiles) box_1100001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt110 pt112 pt132 pt136 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw105,pw18,pw89] (by decide +kernel) (gx:=gap45Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_1100001001 : RayRectangle := box_110000100.half false true

private def pw578 := cornerPower qLo qHi (8226147/33554432:ℚ) (1077198439933,1077198439952) (by decide +kernel)

private def pw579 := cornerPower qLo qHi (2259613/33554432:ℚ) (138955055745,138955055752) (by decide +kernel)

private def pw580 := cornerPower qLo qHi (33716893/33554432:ℚ) (10076847967472,10076847967476) (by decide +kernel)

private def pw581 := cornerPower qLo qHi (27425437/33554432:ℚ) (7263786880604,7263786880622) (by decide +kernel)

private def pt137 : CornerPoint qLo qHi := ⟨pw61,pw13,![pw578,pw579,pw580,pw581]⟩

private def shift_1100001001 : Fin 3 → ℚ := ![(16204125/16777216:ℚ), (11257/65536:ℚ), (-616967/1048576:ℚ)]

private def mixed_1100001001 : ℚ := (-30605/65536:ℚ)

private def form_1100001001 : CornerBilinear := cornerBilinearOf 0 shift_1100001001 mixed_1100001001

private theorem check_1100001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100001001) (cross:=mixed_1100001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100001001) (ps:=profiles) box_1100001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt132 pt136 pt133 pt137 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw125,pw45,pw64] (by decide +kernel) (gx:=gap25Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_110000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000100 :=
  adaptiveCornerCheck_split box_110000100 false check_1100001000 check_1100001001

private def box_110000101 : RayRectangle := box_11000010.half false true

private def box_1100001010 : RayRectangle := box_110000101.half true false

private def pw582 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw583 := cornerPower qLo qHi (1555/8192:ℚ) (718119425103,718119425119) (by decide +kernel)

private def pw584 := cornerPower qLo qHi (493/8192:ℚ) (116274659361,116274659368) (by decide +kernel)

private def pw585 := cornerPower qLo qHi (8173/8192:ℚ) (9963264340139,9963264340142) (by decide +kernel)

private def pw586 := cornerPower qLo qHi (7149/8192:ℚ) (8058569449879,8058569449894) (by decide +kernel)

private def pt138 : CornerPoint qLo qHi := ⟨pw61,pw582,![pw583,pw584,pw585,pw586]⟩

private def pw587 := cornerPower qLo qHi (1791429/8388608:ℚ) (865561672815,865561672832) (by decide +kernel)

private def pw588 := cornerPower qLo qHi (830011/8388608:ℚ) (255703739429,255703739438) (by decide +kernel)

private def pw589 := cornerPower qLo qHi (8170043/8388608:ℚ) (9590196825273,9590196825279) (by decide +kernel)

private def pw590 := cornerPower qLo qHi (7645755/8388608:ℚ) (8633249980650,8633249980662) (by decide +kernel)

private def pt139 : CornerPoint qLo qHi := ⟨pw43,pw582,![pw587,pw588,pw589,pw590]⟩

private def gap46Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (3/16:ℚ) pw62.cert.values.hi

private theorem gap46 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentBlendGap_rational_separated pw62 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100001010 : Fin 3 → ℚ := ![(8442877/8388608:ℚ), (-822955/1048576:ℚ), (-422609/524288:ℚ)]

private def mixed_1100001010 : ℚ := (358365/65536:ℚ)

private def form_1100001010 : CornerBilinear := cornerBilinearOf 0 shift_1100001010 mixed_1100001010

private theorem check_1100001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100001010) (cross:=mixed_1100001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100001010) (ps:=profiles) box_1100001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt133 pt138 pt134 pt139 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw62,pw17,pw28] (by decide +kernel) (gx:=gap19Cap) (gy:=gap46Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel) hx hy)

private def box_1100001011 : RayRectangle := box_110000101.half true true

private def pw591 := cornerPower qLo qHi (4329045/16777216:ℚ) (1168214266828,1168214266848) (by decide +kernel)

private def pw592 := cornerPower qLo qHi (1962411/16777216:ℚ) (333369614946,333369614957) (by decide +kernel)

private def pw593 := cornerPower qLo qHi (16642475/16777216:ℚ) (9873007995989,9873007995993) (by decide +kernel)

private def pw594 := cornerPower qLo qHi (14545323/16777216:ℚ) (7975131099351,7975131099366) (by decide +kernel)

private def pt140 : CornerPoint qLo qHi := ⟨pw43,pw13,![pw591,pw592,pw593,pw594]⟩

private def gap47Cap : ℚ := cornerBlendUpper qHi (3/16:ℚ) (1/4:ℚ) pw156.cert.values.hi

private theorem gap47 : MomentBlendGap criticalQ ((3/16:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentBlendGap_rational_separated pw156 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100001011 : Fin 3 → ℚ := ![(4467113/4194304:ℚ), (-841339/1048576:ℚ), (-73299/65536:ℚ)]

private def mixed_1100001011 : ℚ := (364493/65536:ℚ)

private def form_1100001011 : CornerBilinear := cornerBilinearOf 0 shift_1100001011 mixed_1100001011

private theorem check_1100001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100001011) (cross:=mixed_1100001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100001011) (ps:=profiles) box_1100001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt138 pt137 pt139 pt140 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw140,pw62,pw45,pw64] (by decide +kernel) (gx:=gap19Cap) (gy:=gap47Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel) hx hy)

private theorem check_110000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000101 :=
  adaptiveCornerCheck_split box_110000101 true check_1100001010 check_1100001011

private theorem check_11000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000010 :=
  adaptiveCornerCheck_split box_11000010 false check_110000100 check_110000101

private def box_11000011 : RayRectangle := box_1100001.half false true

private def box_110000110 : RayRectangle := box_11000011.half true false

private def pw595 := cornerPower qLo qHi (4810461/16777216:ℚ) (1380718760689,1380718760710) (by decide +kernel)

private def pw596 := cornerPower qLo qHi (2529571/16777216:ℚ) (498515965822,498515965835) (by decide +kernel)

private def pw597 := cornerPower qLo qHi (15112483/16777216:ℚ) (8473599821978,8473599821990) (by decide +kernel)

private def pw598 := cornerPower qLo qHi (16161059/16777216:ℚ) (9424194318541,9424194318548) (by decide +kernel)

private def pt141 : CornerPoint qLo qHi := ⟨pw13,pw582,![pw595,pw596,pw597,pw598]⟩

private def shift_110000110 : Fin 3 → ℚ := ![(7878617/8388608:ℚ), (-258695/1048576:ℚ), (-5675/32768:ℚ)]

private def mixed_110000110 : ℚ := (6639/16384:ℚ)

private def form_110000110 : CornerBilinear := cornerBilinearOf 0 shift_110000110 mixed_110000110

private theorem check_110000110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000110) (cross:=mixed_110000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000110) (ps:=profiles) box_110000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt134 pt139 pt135 pt141 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw74,pw106,pw17,pw17] (by decide +kernel) (gx:=gap20Cap) (gy:=gap46Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel) hx hy)

private def box_110000111 : RayRectangle := box_11000011.half true true

private def pw599 := cornerPower qLo qHi (10410769/33554432:ℚ) (1564644708281,1564644708304) (by decide +kernel)

private def pw600 := cornerPower qLo qHi (6366447/33554432:ℚ) (717613232968,717613232983) (by decide +kernel)

private def pw601 := cornerPower qLo qHi (31532271/33554432:ℚ) (9061800692540,9061800692549) (by decide +kernel)

private def pt142 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw599,pw600,pw601,pw601]⟩

private def shift_110000111 : Fin 3 → ℚ := ![(18651409/16777216:ℚ), (-2465635/2097152:ℚ), (-1146325/1048576:ℚ)]

private def mixed_110000111 : ℚ := (702527/131072:ℚ)

private def form_110000111 : CornerBilinear := cornerBilinearOf 0 shift_110000111 mixed_110000111

private theorem check_110000111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000111) (cross:=mixed_110000111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000111) (ps:=profiles) box_110000111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt139 pt140 pt141 pt142 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw74,pw95,pw17,pw28] (by decide +kernel) (gx:=gap20Cap) (gy:=gap47Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel) hx hy)

private theorem check_11000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000011 :=
  adaptiveCornerCheck_split box_11000011 true check_110000110 check_110000111

private theorem check_1100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100001 :=
  adaptiveCornerCheck_split box_1100001 false check_11000010 check_11000011

private theorem check_110000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000 :=
  adaptiveCornerCheck_split box_110000 true check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half false true

private def box_1100010 : RayRectangle := box_110001.half true false

private def pw602 := cornerPower qLo qHi (1573353/4194304:ℚ) (2113827303243,2113827303268) (by decide +kernel)

private def pw603 := cornerPower qLo qHi (1048087/4194304:ℚ) (1110289954139,1110289954159) (by decide +kernel)

private def pw604 := cornerPower qLo qHi (3145239/4194304:ℚ) (6336796749282,6336796749304) (by decide +kernel)

private def pw605 := cornerPower qLo qHi (4718103/4194304:ℚ) (12050456287693,12050456287712) (by decide +kernel)

private def pt143 : CornerPoint qLo qHi := ⟨pw3,pw43,![pw602,pw603,pw604,pw605]⟩

private def shift_1100010 : Fin 3 → ℚ := ![(7343739/8388608:ℚ), (32073/4194304:ℚ), (-110113/1048576:ℚ)]

private def mixed_1100010 : ℚ := (72377/524288:ℚ)

private def form_1100010 : CornerBilinear := cornerBilinearOf 0 shift_1100010 mixed_1100010

private theorem check_1100010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100010) (cross:=mixed_1100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100010) (ps:=profiles) box_1100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt51 pt135 pt52 pt143 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw52,pw44,pw53,pw482] (by decide +kernel) (gx:=gap21Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_1100011 : RayRectangle := box_110001.half true true

private def pw606 := cornerPower qLo qHi (14732797/33554432:ℚ) (2712888072599,2712888072626) (by decide +kernel)

private def pw607 := cornerPower qLo qHi (10433027/33554432:ℚ) (1569950002360,1569950002383) (by decide +kernel)

private def pw608 := cornerPower qLo qHi (27210243/33554432:ℚ) (7173658873805,7173658873824) (by decide +kernel)

private def pw609 := cornerPower qLo qHi (35598851/33554432:ℚ) (10982759868767,10982759868777) (by decide +kernel)

private def pt144 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw606,pw607,pw608,pw609]⟩

private def shift_1100011 : Fin 3 → ℚ := ![(14051725/16777216:ℚ), (21039/262144:ℚ), (415527/2097152:ℚ)]

private def mixed_1100011 : ℚ := (-116087/262144:ℚ)

private def form_1100011 : CornerBilinear := cornerBilinearOf 0 shift_1100011 mixed_1100011

private theorem check_1100011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100011) (cross:=mixed_1100011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100011) (ps:=profiles) box_1100011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt135 pt142 pt143 pt144 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw111,pw74,pw28,pw219] (by decide +kernel) (gx:=gap21Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_110001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110001 :=
  adaptiveCornerCheck_split box_110001 true check_1100010 check_1100011

private theorem check_11000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000 :=
  adaptiveCornerCheck_split box_11000 false check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half true true

private def box_110010 : RayRectangle := box_11001.half false false

private def box_1100100 : RayRectangle := box_110010.half false false

private def box_11001000 : RayRectangle := box_1100100.half false false

private def pw610 := cornerPower qLo qHi (13319659/33554432:ℚ) (2312187465090,2312187465116) (by decide +kernel)

private def pw611 := cornerPower qLo qHi (5554709/33554432:ℚ) (578101227715,578101227729) (by decide +kernel)

private def pw612 := cornerPower qLo qHi (37011989/33554432:ℚ) (11681740844547,11681740844562) (by decide +kernel)

private def pw613 := cornerPower qLo qHi (22331925/33554432:ℚ) (5244945951303,5244945951328) (by decide +kernel)

private def pt145 : CornerPoint qLo qHi := ⟨pw61,pw3,![pw610,pw611,pw612,pw613]⟩

private def shift_11001000 : Fin 3 → ℚ := ![(14789979/16777216:ℚ), (-48411/524288:ℚ), (-923735/4194304:ℚ)]

private def mixed_11001000 : ℚ := (24527/262144:ℚ)

private def form_11001000 : CornerBilinear := cornerBilinearOf 0 shift_11001000 mixed_11001000

private theorem check_11001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11001000) (cross:=mixed_11001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11001000) (ps:=profiles) box_11001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt112 pt114 pt137 pt145 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw52,pw156,pw90,pw29] (by decide +kernel) (gx:=gap18Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_11001001 : RayRectangle := box_1100100.half false true

private def pw614 := cornerPower qLo qHi (3597717/8388608:ℚ) (2613774324422,2613774324449) (by decide +kernel)

private def pw615 := cornerPower qLo qHi (1645163/8388608:ℚ) (756256634797,756256634813) (by decide +kernel)

private def pw616 := cornerPower qLo qHi (8985195/8388608:ℚ) (11150426707621,11150426707632) (by decide +kernel)

private def pw617 := cornerPower qLo qHi (5839467/8388608:ℚ) (5631951974743,5631951974768) (by decide +kernel)

private def pt146 : CornerPoint qLo qHi := ⟨pw43,pw3,![pw614,pw615,pw616,pw617]⟩

private def shift_11001001 : Fin 3 → ℚ := ![(6718629/8388608:ℚ), (1255899/1048576:ℚ), (-129971/2097152:ℚ)]

private def mixed_11001001 : ℚ := (-319633/131072:ℚ)

private def form_11001001 : CornerBilinear := cornerBilinearOf 0 shift_11001001 mixed_11001001

private theorem check_11001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11001001) (cross:=mixed_11001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11001001) (ps:=profiles) box_11001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt137 pt145 pt140 pt146 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw259,pw95,pw219,pw53] (by decide +kernel) (gx:=gap19Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_1100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100100 :=
  adaptiveCornerCheck_split box_1100100 false check_11001000 check_11001001

private def box_1100101 : RayRectangle := box_110010.half false true

private def box_11001010 : RayRectangle := box_1100101.half true false

private def box_110010100 : RayRectangle := box_11001010.half false false

private def pw618 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw619 := cornerPower qLo qHi (11975531/33554432:ℚ) (1953441573725,1953441573749) (by decide +kernel)

private def pw620 := cornerPower qLo qHi (4801685/33554432:ℚ) (458909496910,458909496922) (by decide +kernel)

private def pw621 := cornerPower qLo qHi (34161813/33554432:ℚ) (10288414994387,10288414994392) (by decide +kernel)

private def pw622 := cornerPower qLo qHi (25773205/33554432:ℚ) (6582527424258,6582527424279) (by decide +kernel)

private def pt147 : CornerPoint qLo qHi := ⟨pw43,pw618,![pw619,pw620,pw621,pw622]⟩

private def pw623 := cornerPower qLo qHi (9376291/33554432:ℚ) (1325489963842,1325489963863) (by decide +kernel)

private def pw624 := cornerPower qLo qHi (5303773/33554432:ℚ) (537258847326,537258847339) (by decide +kernel)

private def pw625 := cornerPower qLo qHi (32566749/33554432:ℚ) (9537495442054,9537495442060) (by decide +kernel)

private def pw626 := cornerPower qLo qHi (30469597/33554432:ℚ) (8582557623962,8582557623974) (by decide +kernel)

private def pt148 : CornerPoint qLo qHi := ⟨pw582,pw13,![pw623,pw624,pw625,pw626]⟩

private def pw627 := cornerPower qLo qHi (12273919/33554432:ℚ) (2031146534128,2031146534153) (by decide +kernel)

private def pw628 := cornerPower qLo qHi (6600449/33554432:ℚ) (759865747567,759865747583) (by decide +kernel)

private def pw629 := cornerPower qLo qHi (33863425/33554432:ℚ) (10146347195668,10146347195672) (by decide +kernel)

private def pw630 := cornerPower qLo qHi (27571969/33554432:ℚ) (7325395099059,7325395099077) (by decide +kernel)

private def pt149 : CornerPoint qLo qHi := ⟨pw582,pw618,![pw627,pw628,pw629,pw630]⟩

private def gap48Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw44.cert.values.hi

private theorem gap48 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap48Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110010100 : Fin 3 → ℚ := ![(8934831/8388608:ℚ), (-509251/1048576:ℚ), (-2059915/2097152:ℚ)]

private def mixed_110010100 : ℚ := (419813/131072:ℚ)

private def form_110010100 : CornerBilinear := cornerBilinearOf 0 shift_110010100 mixed_110010100

private theorem check_110010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110010100) (cross:=mixed_110010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110010100) (ps:=profiles) box_110010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt140 pt147 pt148 pt149 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw95,pw45,pw64] (by decide +kernel) (gx:=gap46Cap) (gy:=gap48Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel) hx hy)

private def box_110010101 : RayRectangle := box_11001010.half false true

private def pw631 := cornerPower qLo qHi (3238995/8388608:ℚ) (2212928060267,2212928060293) (by decide +kernel)

private def pw632 := cornerPower qLo qHi (2003885/8388608:ℚ) (1033815894233,1033815894252) (by decide +kernel)

private def pw633 := cornerPower qLo qHi (8295341/8388608:ℚ) (9824353164148,9824353164152) (by decide +kernel)

private def pw634 := cornerPower qLo qHi (7246765/8388608:ℚ) (7930168464086,7930168464101) (by decide +kernel)

private def pt150 : CornerPoint qLo qHi := ⟨pw13,pw618,![pw631,pw632,pw633,pw634]⟩

private def shift_110010101 : Fin 3 → ℚ := ![(18414117/16777216:ℚ), (-43171/65536:ℚ), (-1857727/2097152:ℚ)]

private def mixed_110010101 : ℚ := (352417/131072:ℚ)

private def form_110010101 : CornerBilinear := cornerBilinearOf 0 shift_110010101 mixed_110010101

private theorem check_110010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110010101) (cross:=mixed_110010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110010101) (ps:=profiles) box_110010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt148 pt149 pt142 pt150 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw52,pw44,pw45,pw28] (by decide +kernel) (gx:=gap47Cap) (gy:=gap48Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel) hx hy)

private theorem check_11001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001010 :=
  adaptiveCornerCheck_split box_11001010 false check_110010100 check_110010101

private def box_11001011 : RayRectangle := box_1100101.half true true

private def pw635 := cornerPower qLo qHi (16212463/33554432:ℚ) (3157249692467,3157249692494) (by decide +kernel)

private def pw636 := cornerPower qLo qHi (8953361/33554432:ℚ) (1231986358762,1231986358782) (by decide +kernel)

private def pw637 := cornerPower qLo qHi (34119185/33554432:ℚ) (10268074432188,10268074432193) (by decide +kernel)

private def pw638 := cornerPower qLo qHi (25730577/33554432:ℚ) (6565279850653,6565279850675) (by decide +kernel)

private def pt151 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw635,pw636,pw637,pw638]⟩

private def gap49Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw120.cert.values.hi

private theorem gap49 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap49Cap:ℝ) :=
  momentBlendGap_rational_separated pw120 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11001011 : Fin 3 → ℚ := ![(10504707/16777216:ℚ), (3640141/2097152:ℚ), (522961/2097152:ℚ)]

private def mixed_11001011 : ℚ := (-420573/131072:ℚ)

private def form_11001011 : CornerBilinear := cornerBilinearOf 0 shift_11001011 mixed_11001011

private theorem check_11001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11001011) (cross:=mixed_11001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11001011) (ps:=profiles) box_11001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt147 pt146 pt150 pt151 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw14,pw140,pw46,pw53] (by decide +kernel) (gx:=gap20Cap) (gy:=gap49Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel) hx hy)

private theorem check_1100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100101 :=
  adaptiveCornerCheck_split box_1100101 true check_11001010 check_11001011

private theorem check_110010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110010 :=
  adaptiveCornerCheck_split box_110010 false check_1100100 check_1100101

private def box_110011 : RayRectangle := box_11001.half false true

private def box_1100110 : RayRectangle := box_110011.half true false

private def box_11001100 : RayRectangle := box_1100110.half false false

private def pw639 := cornerPower qLo qHi (12759447/33554432:ℚ) (2159959730023,2159959730048) (by decide +kernel)

private def pw640 := cornerPower qLo qHi (8212073/33554432:ℚ) (1074278873511,1074278873530) (by decide +kernel)

private def pw641 := cornerPower qLo qHi (29183593/33554432:ℚ) (8015555567445,8015555567460) (by decide +kernel)

private def pw642 := cornerPower qLo qHi (33377897/33554432:ℚ) (9916741107116,9916741107120) (by decide +kernel)

private def pt152 : CornerPoint qLo qHi := ⟨pw618,pw13,![pw639,pw640,pw641,pw642]⟩

private def pw643 := cornerPower qLo qHi (14616479/33554432:ℚ) (2679018675988,2679018676015) (by decide +kernel)

private def pw644 := cornerPower qLo qHi (10549345/33554432:ℚ) (1597782559997,1597782560020) (by decide +kernel)

private def pw645 := cornerPower qLo qHi (31520865/33554432:ℚ) (9056605930453,9056605930462) (by decide +kernel)

private def pt153 : CornerPoint qLo qHi := ⟨pw618,pw618,![pw643,pw644,pw645,pw645]⟩

private def shift_11001100 : Fin 3 → ℚ := ![(18906941/16777216:ℚ), (-406971/524288:ℚ), (-1824417/2097152:ℚ)]

private def mixed_11001100 : ℚ := (688179/262144:ℚ)

private def form_11001100 : CornerBilinear := cornerBilinearOf 0 shift_11001100 mixed_11001100

private theorem check_11001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11001100) (cross:=mixed_11001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11001100) (ps:=profiles) box_11001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt142 pt150 pt152 pt153 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw259,pw63,pw17,pw17] (by decide +kernel) (gx:=gap48Cap) (gy:=gap48Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel) hx hy)

private def box_11001101 : RayRectangle := box_1100110.half false true

private def pw646 := cornerPower qLo qHi (8429489/16777216:ℚ) (3359117168940,3359117168968) (by decide +kernel)

private def pw647 := cornerPower qLo qHi (6250575/16777216:ℚ) (2091068202429,2091068202454) (by decide +kernel)

private def pw648 := cornerPower qLo qHi (14639183/16777216:ℚ) (8056851817066,8056851817080) (by decide +kernel)

private def pw649 := cornerPower qLo qHi (16736335/16777216:ℚ) (9961406792474,9961406792477) (by decide +kernel)

private def pt154 : CornerPoint qLo qHi := ⟨pw3,pw618,![pw646,pw647,pw648,pw649]⟩

private def shift_11001101 : Fin 3 → ℚ := ![(12036989/16777216:ℚ), (165525/524288:ℚ), (1047567/2097152:ℚ)]

private def mixed_11001101 : ℚ := (-269149/262144:ℚ)

private def form_11001101 : CornerBilinear := cornerBilinearOf 0 shift_11001101 mixed_11001101

private theorem check_11001101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11001101) (cross:=mixed_11001101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11001101) (ps:=profiles) box_11001101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt152 pt153 pt144 pt154 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw120,pw28,pw18] (by decide +kernel) (gx:=gap49Cap) (gy:=gap48Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel) hx hy)

private theorem check_1100110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100110 :=
  adaptiveCornerCheck_split box_1100110 false check_11001100 check_11001101

private def box_1100111 : RayRectangle := box_110011.half true true

private def box_11001110 : RayRectangle := box_1100111.half false false

private def box_110011100 : RayRectangle := box_11001110.half false false

private def pw650 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (by decide +kernel)

private def pw651 := cornerPower qLo qHi (6814017/16777216:ℚ) (2397605527773,2397605527799) (by decide +kernel)

private def pw652 := cornerPower qLo qHi (4720319/16777216:ℚ) (1339936465412,1339936465433) (by decide +kernel)

private def pw653 := cornerPower qLo qHi (16254655/16777216:ℚ) (9510847624190,9510847624196) (by decide +kernel)

private def pw654 := cornerPower qLo qHi (15206079/16777216:ℚ) (8556928350387,8556928350399) (by decide +kernel)

private def pt155 : CornerPoint qLo qHi := ⟨pw650,pw618,![pw651,pw652,pw653,pw654]⟩

private def pw655 := cornerPower qLo qHi (8179339/16777216:ℚ) (3202499163024,3202499163051) (by decide +kernel)

private def pw656 := cornerPower qLo qHi (5452149/16777216:ℚ) (1683825569620,1683825569643) (by decide +kernel)

private def pw657 := cornerPower qLo qHi (16986485/16777216:ℚ) (10198418795251,10198418795256) (by decide +kernel)

private def pw658 := cornerPower qLo qHi (13840757/16777216:ℚ) (7371577756891,7371577756909) (by decide +kernel)

private def pt156 : CornerPoint qLo qHi := ⟨pw650,pw3,![pw655,pw656,pw657,pw658]⟩

private def gap50Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (5/16:ℚ) pw44.cert.values.hi

private theorem gap50 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((5/16:ℚ):ℝ) (gap50Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110011100 : Fin 3 → ℚ := ![(22588969/16777216:ℚ), (-1200995/1048576:ℚ), (-3262687/2097152:ℚ)]

private def mixed_110011100 : ℚ := (525839/131072:ℚ)

private def form_110011100 : CornerBilinear := cornerBilinearOf 0 shift_110011100 mixed_110011100

private theorem check_110011100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110011100) (cross:=mixed_110011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110011100) (ps:=profiles) box_110011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt150 pt151 pt155 pt156 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw14,pw63,pw45,pw64] (by decide +kernel) (gx:=gap50Cap) (gy:=gap49Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel) hx hy)

private def box_110011101 : RayRectangle := box_11001110.half false true

private def pw659 := cornerPower qLo qHi (17087883/33554432:ℚ) (3431692031818,3431692031846) (by decide +kernel)

private def pw660 := cornerPower qLo qHi (12272245/33554432:ℚ) (2030707482974,2030707482999) (by decide +kernel)

private def pw661 := cornerPower qLo qHi (33243765/33554432:ℚ) (9853652584223,9853652584227) (by decide +kernel)

private def pw662 := cornerPower qLo qHi (29049461/33554432:ℚ) (7957243064911,7957243064927) (by decide +kernel)

private def pt157 : CornerPoint qLo qHi := ⟨pw618,pw3,![pw659,pw660,pw661,pw662]⟩

private def gap51Cap : ℚ := cornerBlendUpper qHi (5/16:ℚ) (3/8:ℚ) pw74.cert.values.hi

private theorem gap51 : MomentBlendGap criticalQ ((5/16:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap51Cap:ℝ) :=
  momentBlendGap_rational_separated pw74 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110011101 : Fin 3 → ℚ := ![(20171939/16777216:ℚ), (-717589/1048576:ℚ), (-482423/524288:ℚ)]

private def mixed_110011101 : ℚ := (32405/16384:ℚ)

private def form_110011101 : CornerBilinear := cornerBilinearOf 0 shift_110011101 mixed_110011101

private theorem check_110011101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110011101) (cross:=mixed_110011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110011101) (ps:=profiles) box_110011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt155 pt156 pt153 pt157 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw120,pw45,pw28] (by decide +kernel) (gx:=gap51Cap) (gy:=gap49Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel) hx hy)

private theorem check_11001110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001110 :=
  adaptiveCornerCheck_split box_11001110 false check_110011100 check_110011101

private def box_11001111 : RayRectangle := box_1100111.half false true

private def pw663 := cornerPower qLo qHi (18893887/33554432:ℚ) (4024065649497,4024065649524) (by decide +kernel)

private def pw664 := cornerPower qLo qHi (14660545/33554432:ℚ) (2691831304036,2691831304063) (by decide +kernel)

private def pw665 := cornerPower qLo qHi (31437761/33554432:ℚ) (9018790145542,9018790145551) (by decide +kernel)

private def pt158 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw663,pw664,pw665,pw665]⟩

private def shift_11001111 : Fin 3 → ℚ := ![(20230901/16777216:ℚ), (-90927/131072:ℚ), (-1683737/2097152:ℚ)]

private def mixed_11001111 : ℚ := (436495/262144:ℚ)

private def form_11001111 : CornerBilinear := cornerBilinearOf 0 shift_11001111 mixed_11001111

private theorem check_11001111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11001111) (cross:=mixed_11001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11001111) (ps:=profiles) box_11001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt153 pt157 pt154 pt158 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw251,pw259,pw17,pw17] (by decide +kernel) (gx:=gap49Cap) (gy:=gap49Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel) hx hy)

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

private def pw666 := cornerPower qLo qHi (11124445/16777216:ℚ) (5214069865569,5214069865595) (by decide +kernel)

private def pw667 := cornerPower qLo qHi (9847075/16777216:ℚ) (4297537027255,4297537027282) (by decide +kernel)

private def pw668 := cornerPower qLo qHi (22429987/16777216:ℚ) (15844488936968,15844488937020) (by decide +kernel)

private def pt159 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw666,pw667,pw667,pw668]⟩

private def shift_11010 : Fin 3 → ℚ := ![(3497461/4194304:ℚ), (190445/2097152:ℚ), (-58757/1048576:ℚ)]

private def mixed_11010 : ℚ := (110735/2097152:ℚ)

private def form_11010 : CornerBilinear := cornerBilinearOf 0 shift_11010 mixed_11010

private theorem check_11010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11010) (cross:=mixed_11010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11010) (ps:=profiles) box_11010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt52 pt144 pt53 pt159 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw83,pw251,pw112,pw491] (by decide +kernel) (gx:=gap22Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_11011 : RayRectangle := box_1101.half true true

private def pw669 := cornerPower qLo qHi (26425469/33554432:ℚ) (6848513200836,6848513200856) (by decide +kernel)

private def pw670 := cornerPower qLo qHi (23906179/33554432:ℚ) (5842928312008,5842928312032) (by decide +kernel)

private def pw671 := cornerPower qLo qHi (40683395/33554432:ℚ) (13570927371597,13570927371628) (by decide +kernel)

private def pt160 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw669,pw670,pw670,pw671]⟩

private def shift_11011 : Fin 3 → ℚ := ![(13706113/16777216:ℚ), (222001/2097152:ℚ), (48703/4194304:ℚ)]

private def mixed_11011 : ℚ := (-15489/2097152:ℚ)

private def form_11011 : CornerBilinear := cornerBilinearOf 0 shift_11011 mixed_11011

private theorem check_11011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11011) (cross:=mixed_11011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11011) (ps:=profiles) box_11011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt144 pt158 pt159 pt160 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw112,pw66,pw64,pw30] (by decide +kernel) (gx:=gap22Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_1101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1101 :=
  adaptiveCornerCheck_split box_1101 true check_11010 check_11011

private theorem check_110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110 :=
  adaptiveCornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half true true

private def box_1110 : RayRectangle := box_111.half false false

private def box_11100 : RayRectangle := box_1110.half false false

private def box_111000 : RayRectangle := box_11100.half false false

private def pw672 := cornerPower qLo qHi (743055/1048576:ℚ) (5793259327629,5793259327654) (by decide +kernel)

private def pw673 := cornerPower qLo qHi (436593/1048576:ℚ) (2493934737843,2493934737869) (by decide +kernel)

private def pw674 := cornerPower qLo qHi (1354097/1048576:ℚ) (14997189115275,14997189115319) (by decide +kernel)

private def pt161 : CornerPoint qLo qHi := ⟨pw43,pw0,![pw672,pw673,pw674,pw673]⟩

private def pw675 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (by decide +kernel)

private def shift_111000 : Fin 3 → ℚ := ![(14086685/16777216:ℚ), (-216293/2097152:ℚ), (-71511/524288:ℚ)]

private def mixed_111000 : ℚ := (36473/262144:ℚ)

private def form_111000 : CornerBilinear := cornerBilinearOf 0 shift_111000 mixed_111000

private theorem check_111000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111000) (cross:=mixed_111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111000) (ps:=profiles) box_111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt114 pt116 pt146 pt161 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw66,pw259,pw675,pw66] (by decide +kernel) (gx:=gap17Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private def box_111001 : RayRectangle := box_11100.half false true

private def pw676 := cornerPower qLo qHi (25758281/33554432:ℚ) (6576487174231,6576487174252) (by decide +kernel)

private def pw677 := cornerPower qLo qHi (16184759/33554432:ℚ) (3148702878755,3148702878782) (by decide +kernel)

private def pw678 := cornerPower qLo qHi (41350583/33554432:ℚ) (13925359445600,13925359445634) (by decide +kernel)

private def pt162 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw676,pw677,pw678,pw677]⟩

private def pw679 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (by decide +kernel)

private def shift_111001 : Fin 3 → ℚ := ![(13435909/16777216:ℚ), (434483/2097152:ℚ), (-419679/4194304:ℚ)]

private def mixed_111001 : ℚ := (-79463/524288:ℚ)

private def form_111001 : CornerBilinear := cornerBilinearOf 0 shift_111001 mixed_111001

private theorem check_111001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111001) (cross:=mixed_111001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111001) (ps:=profiles) box_111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt146 pt161 pt151 pt162 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw249,pw14,pw679,pw249] (by decide +kernel) (gx:=gap20Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private theorem check_11100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11100 :=
  adaptiveCornerCheck_split box_11100 false check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half false true

private def box_111010 : RayRectangle := box_11101.half true false

private def box_1110100 : RayRectangle := box_111010.half false false

private def pw680 := cornerPower qLo qHi (2642739/4194304:ℚ) (4808920503217,4808920503244) (by decide +kernel)

private def pw681 := cornerPower qLo qHi (1551565/4194304:ℚ) (2067619674185,2067619674210) (by decide +kernel)

private def pw682 := cornerPower qLo qHi (4697293/4194304:ℚ) (11966323324615,11966323324633) (by decide +kernel)

private def pw683 := cornerPower qLo qHi (2600141/4194304:ℚ) (4686643552340,4686643552367) (by decide +kernel)

private def pt163 : CornerPoint qLo qHi := ⟨pw13,pw34,![pw680,pw681,pw682,pw683]⟩

private def pw684 := cornerPower qLo qHi (23113763/33554432:ℚ) (5538950470932,5538950470957) (by decide +kernel)

private def pw685 := cornerPower qLo qHi (14634973/33554432:ℚ) (2684393242990,2684393243017) (by decide +kernel)

private def pw686 := cornerPower qLo qHi (35606493/33554432:ℚ) (10986496917820,10986496917830) (by decide +kernel)

private def pw687 := cornerPower qLo qHi (23023581/33554432:ℚ) (5504736811464,5504736811489) (by decide +kernel)

private def pt164 : CornerPoint qLo qHi := ⟨pw618,pw34,![pw684,pw685,pw686,pw687]⟩

private def gap52Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw14.cert.values.hi

private theorem gap52 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap52Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1110100 : Fin 3 → ℚ := ![(7788767/16777216:ℚ), (1707297/1048576:ℚ), (1457717/4194304:ℚ)]

private def mixed_1110100 : ℚ := (-1096431/524288:ℚ)

private def form_1110100 : CornerBilinear := cornerBilinearOf 0 shift_1110100 mixed_1110100

private theorem check_1110100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110100) (cross:=mixed_1110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110100) (ps:=profiles) box_1110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt151 pt163 pt157 pt164 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw66,pw259,pw219,pw53] (by decide +kernel) (gx:=gap48Cap) (gy:=gap52Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) hp (by decide +kernel) hx hy)

private def box_1110101 : RayRectangle := box_111010.half false true

private def box_11101010 : RayRectangle := box_1110101.half true false

private def box_111010100 : RayRectangle := box_11101010.half true false

private def pw688 := cornerPower qLo qHi (9/16:ℚ) (4017478628693,4017478628721) (by decide +kernel)

private def pw689 := cornerPower qLo qHi (9204379/16777216:ℚ) (3861535334933,3861535334960) (by decide +kernel)

private def pw690 := cornerPower qLo qHi (6524261/16777216:ℚ) (2238033068072,2238033068097) (by decide +kernel)

private def pw691 := cornerPower qLo qHi (17010021/16777216:ℚ) (10220824411807,10220824411812) (by decide +kernel)

private def pw692 := cornerPower qLo qHi (13864293/16777216:ℚ) (7391455549273,7391455549291) (by decide +kernel)

private def pt165 : CornerPoint qLo qHi := ⟨pw618,pw688,![pw689,pw690,pw691,pw692]⟩

private def pw693 := cornerPower qLo qHi (19798279/33554432:ℚ) (4333606822427,4333606822455) (by decide +kernel)

private def pw694 := cornerPower qLo qHi (15853305/33554432:ℚ) (3047112856435,3047112856462) (by decide +kernel)

private def pw695 := cornerPower qLo qHi (32630521/33554432:ℚ) (9567113567111,9567113567117) (by decide +kernel)

private def pw696 := cornerPower qLo qHi (30533369/33554432:ℚ) (8611045806545,8611045806556) (by decide +kernel)

private def pt166 : CornerPoint qLo qHi := ⟨pw3,pw688,![pw693,pw694,pw695,pw696]⟩

private def gap53Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (9/16:ℚ) pw14.cert.values.hi

private theorem gap53 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((9/16:ℚ):ℝ) (gap53Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111010100 : Fin 3 → ℚ := ![(25669937/16777216:ℚ), (-760179/524288:ℚ), (-380437/262144:ℚ)]

private def mixed_111010100 : ℚ := (416483/131072:ℚ)

private def form_111010100 : CornerBilinear := cornerBilinearOf 0 shift_111010100 mixed_111010100

private theorem check_111010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010100) (cross:=mixed_111010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010100) (ps:=profiles) box_111010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt157 pt165 pt158 pt166 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw251,pw14,pw45,pw64] (by decide +kernel) (gx:=gap49Cap) (gy:=gap53Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) hp (by decide +kernel) hx hy)

private def box_111010101 : RayRectangle := box_11101010.half true true

private def pw697 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw698 := cornerPower qLo qHi (20290749/33554432:ℚ) (4505697885361,4505697885388) (by decide +kernel)

private def pw699 := cornerPower qLo qHi (13263683/33554432:ℚ) (2296805340190,2296805340216) (by decide +kernel)

private def pw700 := cornerPower qLo qHi (34235203/33554432:ℚ) (10323468879528,10323468879534) (by decide +kernel)

private def pw701 := cornerPower qLo qHi (25846595/33554432:ℚ) (6612260616400,6612260616422) (by decide +kernel)

private def pt167 : CornerPoint qLo qHi := ⟨pw618,pw697,![pw698,pw699,pw700,pw701]⟩

private def pw702 := cornerPower qLo qHi (21123421/33554432:ℚ) (4802255941357,4802255941384) (by decide +kernel)

private def pw703 := cornerPower qLo qHi (16625315/33554432:ℚ) (3285625968060,3285625968088) (by decide +kernel)

private def pw704 := cornerPower qLo qHi (33402531/33554432:ℚ) (9928343769664,9928343769668) (by decide +kernel)

private def pw705 := cornerPower qLo qHi (29208227/33554432:ℚ) (8026282016954,8026282016969) (by decide +kernel)

private def pt168 : CornerPoint qLo qHi := ⟨pw3,pw697,![pw702,pw703,pw704,pw705]⟩

private def gap54Cap : ℚ := cornerBlendUpper qHi (9/16:ℚ) (5/8:ℚ) pw27.cert.values.hi

private theorem gap54 : MomentBlendGap criticalQ ((9/16:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap54Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111010101 : Fin 3 → ℚ := ![(34509863/16777216:ℚ), (-2152005/1048576:ℚ), (-1251981/524288:ℚ)]

private def mixed_111010101 : ℚ := (556849/131072:ℚ)

private def form_111010101 : CornerBilinear := cornerBilinearOf 0 shift_111010101 mixed_111010101

private theorem check_111010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010101) (cross:=mixed_111010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010101) (ps:=profiles) box_111010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt165 pt167 pt166 pt168 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw47,pw14,pw45,pw64] (by decide +kernel) (gx:=gap49Cap) (gy:=gap54Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap54) hp (by decide +kernel) hx hy)

private theorem check_11101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11101010 :=
  adaptiveCornerCheck_split box_11101010 true check_111010100 check_111010101

private def box_11101011 : RayRectangle := box_1110101.half true true

private def pw706 := cornerPower qLo qHi (6096623/8388608:ℚ) (6030083273487,6030083273510) (by decide +kernel)

private def pw707 := cornerPower qLo qHi (4389137/8388608:ℚ) (3582061096161,3582061096189) (by decide +kernel)

private def pw708 := cornerPower qLo qHi (8583441/8388608:ℚ) (10370614594929,10370614594934) (by decide +kernel)

private def pw709 := cornerPower qLo qHi (6486289/8388608:ℚ) (6652269328400,6652269328422) (by decide +kernel)

private def pt169 : CornerPoint qLo qHi := ⟨pw3,pw34,![pw706,pw707,pw708,pw709]⟩

private def pw710 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def gap55Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw710.cert.values.hi

private theorem gap55 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap55Cap:ℝ) :=
  momentBlendGap_rational_separated pw710 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11101011 : Fin 3 → ℚ := ![(3249349/8388608:ℚ), (3464765/2097152:ℚ), (594309/2097152:ℚ)]

private def mixed_11101011 : ℚ := (-440057/262144:ℚ)

private def form_11101011 : CornerBilinear := cornerBilinearOf 0 shift_11101011 mixed_11101011

private theorem check_11101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101011) (cross:=mixed_11101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101011) (ps:=profiles) box_11101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt167 pt164 pt168 pt169 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw88,pw18,pw53] (by decide +kernel) (gx:=gap49Cap) (gy:=gap55Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap55) hp (by decide +kernel) hx hy)

private theorem check_1110101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1110101 :=
  adaptiveCornerCheck_split box_1110101 true check_11101010 check_11101011

private theorem check_111010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111010 :=
  adaptiveCornerCheck_split box_111010 false check_1110100 check_1110101

private def box_111011 : RayRectangle := box_11101.half true true

private def pw711 := cornerPower qLo qHi (7403705/8388608:ℚ) (8204089226904,8204089226918) (by decide +kernel)

private def pw712 := cornerPower qLo qHi (5179207/8388608:ℚ) (4656575435622,4656575435649) (by decide +kernel)

private def pw713 := cornerPower qLo qHi (9373511/8388608:ℚ) (11923804179207,11923804179224) (by decide +kernel)

private def pt170 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw711,pw712,pw713,pw712]⟩

private def gap56Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw15.cert.values.hi

private theorem gap56 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap56Cap:ℝ) :=
  momentBlendGap_rational_separated pw15 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111011 : Fin 3 → ℚ := ![(5446557/8388608:ℚ), (2785601/4194304:ℚ), (94947/2097152:ℚ)]

private def mixed_111011 : ℚ := (-611959/1048576:ℚ)

private def form_111011 : CornerBilinear := cornerBilinearOf 0 shift_111011 mixed_111011

private theorem check_111011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111011) (cross:=mixed_111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111011) (ps:=profiles) box_111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt163 pt162 pt169 pt170 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw89,pw710,pw75,pw249] (by decide +kernel) (gx:=gap21Cap) (gy:=gap56Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) hp (by decide +kernel) hx hy)

private theorem check_11101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11101 :=
  adaptiveCornerCheck_split box_11101 true check_111010 check_111011

private theorem check_1110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1110 :=
  adaptiveCornerCheck_split box_1110 false check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def box_111100 : RayRectangle := box_11110.half false false

private def box_1111000 : RayRectangle := box_111100.half true false

private def pw714 := cornerPower qLo qHi (22746929/33554432:ℚ) (5400268413473,5400268413498) (by decide +kernel)

private def pw715 := cornerPower qLo qHi (19196111/33554432:ℚ) (4126563400942,4126563400970) (by decide +kernel)

private def pw716 := cornerPower qLo qHi (27584719/33554432:ℚ) (7330764813359,7330764813378) (by decide +kernel)

private def pw717 := cornerPower qLo qHi (35973327/33554432:ℚ) (11166435145082,11166435145093) (by decide +kernel)

private def pt171 : CornerPoint qLo qHi := ⟨pw34,pw3,![pw714,pw715,pw716,pw717]⟩

private def pw718 := cornerPower qLo qHi (24829661/33554432:ℚ) (6204689146731,6204689146754) (by decide +kernel)

private def pw719 := cornerPower qLo qHi (21307683/33554432:ℚ) (4868820202413,4868820202440) (by decide +kernel)

private def pw720 := cornerPower qLo qHi (29696291/33554432:ℚ) (8239890006668,8239890006682) (by decide +kernel)

private def pw721 := cornerPower qLo qHi (33890595/33554432:ℚ) (10159253127308,10159253127312) (by decide +kernel)

private def pt172 : CornerPoint qLo qHi := ⟨pw34,pw697,![pw718,pw719,pw720,pw721]⟩

private def gap57Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw14.cert.values.hi

private theorem gap57 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap57Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1111000 : Fin 3 → ℚ := ![(15681965/16777216:ℚ), (-122973/2097152:ℚ), (-212993/1048576:ℚ)]

private def mixed_1111000 : ℚ := (73401/262144:ℚ)

private def form_1111000 : CornerBilinear := cornerBilinearOf 0 shift_1111000 mixed_1111000

private theorem check_1111000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111000) (cross:=mixed_1111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111000) (ps:=profiles) box_1111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt158 pt168 pt171 pt172 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw47,pw17,pw46] (by decide +kernel) (gx:=gap52Cap) (gy:=gap57Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) hp (by decide +kernel) hx hy)

private def box_1111001 : RayRectangle := box_111100.half true true

private def box_11110010 : RayRectangle := box_1111001.half false false

private def box_111100100 : RayRectangle := box_11110010.half true false

private def pw722 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (by decide +kernel)

private def pw723 := cornerPower qLo qHi (5629757/8388608:ℚ) (5314765382095,5314765382120) (by decide +kernel)

private def pw724 := cornerPower qLo qHi (4331715/8388608:ℚ) (3508069375493,3508069375521) (by decide +kernel)

private def pw725 := cornerPower qLo qHi (8526019/8388608:ℚ) (10260868522488,10260868522493) (by decide +kernel)

private def pw726 := cornerPower qLo qHi (6953155/8388608:ℚ) (7426990923786,7426990923804) (by decide +kernel)

private def pt173 : CornerPoint qLo qHi := ⟨pw3,pw722,![pw723,pw724,pw725,pw726]⟩

private def pw727 := cornerPower qLo qHi (22960289/33554432:ℚ) (5480771557434,5480771557460) (by decide +kernel)

private def pw728 := cornerPower qLo qHi (18982751/33554432:ℚ) (4054104632487,4054104632515) (by decide +kernel)

private def pw729 := cornerPower qLo qHi (31565663/33554432:ℚ) (9077015103851,9077015103860) (by decide +kernel)

private def pt174 : CornerPoint qLo qHi := ⟨pw697,pw697,![pw727,pw728,pw729,pw729]⟩

private def pw730 := cornerPower qLo qHi (24001051/33554432:ℚ) (5879722647385,5879722647409) (by decide +kernel)

private def pw731 := cornerPower qLo qHi (20039141/33554432:ℚ) (4417465760667,4417465760694) (by decide +kernel)

private def pw732 := cornerPower qLo qHi (32622053/33554432:ℚ) (9563178756846,9563178756852) (by decide +kernel)

private def pw733 := cornerPower qLo qHi (30524901/33554432:ℚ) (8607260981723,8607260981734) (by decide +kernel)

private def pt175 : CornerPoint qLo qHi := ⟨pw697,pw722,![pw730,pw731,pw732,pw733]⟩

private def gap58Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (11/16:ℚ) pw710.cert.values.hi

private theorem gap58 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((11/16:ℚ):ℝ) (gap58Cap:ℝ) :=
  momentBlendGap_rational_separated pw710 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111100100 : Fin 3 → ℚ := ![(31151137/16777216:ℚ), (-1644083/1048576:ℚ), (-1766411/1048576:ℚ)]

private def mixed_111100100 : ℚ := (354845/131072:ℚ)

private def form_111100100 : CornerBilinear := cornerBilinearOf 0 shift_111100100 mixed_111100100

private theorem check_111100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111100100) (cross:=mixed_111100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111100100) (ps:=profiles) box_111100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt168 pt173 pt174 pt175 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw66,pw710,pw45,pw28] (by decide +kernel) (gx:=gap57Cap) (gy:=gap58Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap58) hp (by decide +kernel) hx hy)

private def box_111100101 : RayRectangle := box_11110010.half true true

private def pw734 := cornerPower qLo qHi (12550235/16777216:ℚ) (6312289188689,6312289188712) (by decide +kernel)

private def pw735 := cornerPower qLo qHi (10518437/16777216:ℚ) (4771107880794,4771107880821) (by decide +kernel)

private def pw736 := cornerPower qLo qHi (16809893/16777216:ℚ) (10030887911158,10030887911161) (by decide +kernel)

private def pw737 := cornerPower qLo qHi (14712741/16777216:ℚ) (8121110938915,8121110938929) (by decide +kernel)

private def pt176 : CornerPoint qLo qHi := ⟨pw697,pw34,![pw734,pw735,pw736,pw737]⟩

private def gap59Cap : ℚ := cornerBlendUpper qHi (11/16:ℚ) (3/4:ℚ) pw83.cert.values.hi

private theorem gap59 : MomentBlendGap criticalQ ((11/16:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap59Cap:ℝ) :=
  momentBlendGap_rational_separated pw83 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111100101 : Fin 3 → ℚ := ![(13630591/4194304:ℚ), (-3916683/1048576:ℚ), (-972767/262144:ℚ)]

private def mixed_111100101 : ℚ := (768045/131072:ℚ)

private def form_111100101 : CornerBilinear := cornerBilinearOf 0 shift_111100101 mixed_111100101

private theorem check_111100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111100101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111100101) (cross:=mixed_111100101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111100101) (ps:=profiles) box_111100101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt173 pt169 pt175 pt176 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw47,pw45,pw64] (by decide +kernel) (gx:=gap57Cap) (gy:=gap59Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap59) hp (by decide +kernel) hx hy)

private theorem check_11110010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11110010 :=
  adaptiveCornerCheck_split box_11110010 true check_111100100 check_111100101

private def box_11110011 : RayRectangle := box_1111001.half false true

private def pw738 := cornerPower qLo qHi (26904619/33554432:ℚ) (7046372049763,7046372049782) (by decide +kernel)

private def pw739 := cornerPower qLo qHi (23427029/33554432:ℚ) (5658405392364,5658405392389) (by decide +kernel)

private def pw740 := cornerPower qLo qHi (31815637/33554432:ℚ) (9191209720616,9191209720625) (by decide +kernel)

private def pt177 : CornerPoint qLo qHi := ⟨pw34,pw34,![pw738,pw739,pw740,pw740]⟩

private def shift_11110011 : Fin 3 → ℚ := ![(15495267/16777216:ℚ), (-98335/2097152:ℚ), (-46143/262144:ℚ)]

private def mixed_11110011 : ℚ := (65223/262144:ℚ)

private def form_11110011 : CornerBilinear := cornerBilinearOf 0 shift_11110011 mixed_11110011

private theorem check_11110011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11110011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11110011) (cross:=mixed_11110011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11110011) (ps:=profiles) box_11110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt174 pt176 pt172 pt177 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw112,pw66,pw45,pw45] (by decide +kernel) (gx:=gap55Cap) (gy:=gap55Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap55) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap55) hp (by decide +kernel) hx hy)

private theorem check_1111001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111001 :=
  adaptiveCornerCheck_split box_1111001 false check_11110010 check_11110011

private theorem check_111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111100 :=
  adaptiveCornerCheck_split box_111100 true check_1111000 check_1111001

private def box_111101 : RayRectangle := box_11110.half false true

private def pw741 := cornerPower qLo qHi (30575439/33554432:ℚ) (8629858354722,8629858354733) (by decide +kernel)

private def pw742 := cornerPower qLo qHi (28144817/33554432:ℚ) (7568081411142,7568081411159) (by decide +kernel)

private def pw743 := cornerPower qLo qHi (36533425/33554432:ℚ) (11443247820618,11443247820632) (by decide +kernel)

private def pt178 : CornerPoint qLo qHi := ⟨pw0,pw34,![pw741,pw742,pw742,pw743]⟩

private def shift_111101 : Fin 3 → ℚ := ![(13427607/16777216:ℚ), (125081/1048576:ℚ), (6727/2097152:ℚ)]

private def mixed_111101 : ℚ := (965/131072:ℚ)

private def form_111101 : CornerBilinear := cornerBilinearOf 0 shift_111101 mixed_111101

private theorem check_111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111101) (cross:=mixed_111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111101) (ps:=profiles) box_111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt171 pt177 pt160 pt178 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw64,pw29,pw28,pw482] (by decide +kernel) (gx:=gap56Cap) (gy:=gap52Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) hp (by decide +kernel) hx hy)

private theorem check_11110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11110 :=
  adaptiveCornerCheck_split box_11110 false check_111100 check_111101

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half false false

private def box_1111100 : RayRectangle := box_111110.half false false

private def pw744 := cornerPower qLo qHi (31497459/33554432:ℚ) (9045949317443,9045949317452) (by decide +kernel)

private def pw745 := cornerPower qLo qHi (23028493/33554432:ℚ) (5506598333298,5506598333323) (by decide +kernel)

private def pw746 := cornerPower qLo qHi (35611405/33554432:ℚ) (10988899204923,10988899204933) (by decide +kernel)

private def pt179 : CornerPoint qLo qHi := ⟨pw697,pw0,![pw744,pw745,pw746,pw745]⟩

private def shift_1111100 : Fin 3 → ℚ := ![(-386539/2097152:ℚ), (4889157/2097152:ℚ), (910155/1048576:ℚ)]

private def mixed_1111100 : ℚ := (-1168661/524288:ℚ)

private def form_1111100 : CornerBilinear := cornerBilinearOf 0 shift_1111100 mixed_1111100

private theorem check_1111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111100) (cross:=mixed_1111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111100) (ps:=profiles) box_1111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt169 pt170 pt176 pt179 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw28,pw83,pw219,pw89] (by decide +kernel) (gx:=gap57Cap) (gy:=gap56Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) hp (by decide +kernel) hx hy)

private def box_1111101 : RayRectangle := box_111110.half false true

private def box_11111010 : RayRectangle := box_1111101.half true false

private def box_111110100 : RayRectangle := box_11111010.half true false

private def pw747 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw748 := cornerPower qLo qHi (26638929/33554432:ℚ) (6936401853549,6936401853569) (by decide +kernel)

private def pw749 := cornerPower qLo qHi (21595567/33554432:ℚ) (4973492956462,4973492956489) (by decide +kernel)

private def pw750 := cornerPower qLo qHi (34178479/33554432:ℚ) (10296371454534,10296371454539) (by decide +kernel)

private def pw751 := cornerPower qLo qHi (27887023/33554432:ℚ) (7458506117222,7458506117240) (by decide +kernel)

private def pt180 : CornerPoint qLo qHi := ⟨pw697,pw747,![pw748,pw749,pw750,pw751]⟩

private def pw752 := cornerPower qLo qHi (13969669/16777216:ℚ) (7480694879626,7480694879643) (by decide +kernel)

private def pw753 := cornerPower qLo qHi (12244731/16777216:ℚ) (6070488670968,6070488670991) (by decide +kernel)

private def pw754 := cornerPower qLo qHi (16439035/16777216:ℚ) (9682405432360,9682405432366) (by decide +kernel)

private def pw755 := cornerPower qLo qHi (15390459/16777216:ℚ) (8721960430361,8721960430372) (by decide +kernel)

private def pt181 : CornerPoint qLo qHi := ⟨pw34,pw747,![pw752,pw753,pw754,pw755]⟩

private def gap60Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (13/16:ℚ) pw15.cert.values.hi

private theorem gap60 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((13/16:ℚ):ℝ) (gap60Cap:ℝ) :=
  momentBlendGap_rational_separated pw15 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111110100 : Fin 3 → ℚ := ![(49383399/16777216:ℚ), (-5751877/2097152:ℚ), (-3008583/1048576:ℚ)]

private def mixed_111110100 : ℚ := (125935/32768:ℚ)

private def form_111110100 : CornerBilinear := cornerBilinearOf 0 shift_111110100 mixed_111110100

private theorem check_111110100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111110100) (cross:=mixed_111110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111110100) (ps:=profiles) box_111110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt176 pt180 pt177 pt181 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw15,pw45,pw28] (by decide +kernel) (gx:=gap55Cap) (gy:=gap60Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap55) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap60) hp (by decide +kernel) hx hy)

private def box_111110101 : RayRectangle := box_11111010.half true true

private def pw756 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw757 := cornerPower qLo qHi (14246957/16777216:ℚ) (7717402959047,7717402959063) (by decide +kernel)

private def pw758 := cornerPower qLo qHi (10918867/16777216:ℚ) (5062178070146,5062178070172) (by decide +kernel)

private def pw759 := cornerPower qLo qHi (17210323/16777216:ℚ) (10412239483160,10412239483166) (by decide +kernel)

private def pw760 := cornerPower qLo qHi (13016019/16777216:ℚ) (6687611016793,6687611016815) (by decide +kernel)

private def pt182 : CornerPoint qLo qHi := ⟨pw697,pw756,![pw757,pw758,pw759,pw760]⟩

private def pw761 := cornerPower qLo qHi (14510691/16777216:ℚ) (7945055909177,7945055909193) (by decide +kernel)

private def pw762 := cornerPower qLo qHi (12752285/16777216:ℚ) (6474115281886,6474115281908) (by decide +kernel)

private def pw763 := cornerPower qLo qHi (16946589/16777216:ℚ) (10160480384728,10160480384732) (by decide +kernel)

private def pw764 := cornerPower qLo qHi (14849437/16777216:ℚ) (8241025994423,8241025994437) (by decide +kernel)

private def pt183 : CornerPoint qLo qHi := ⟨pw34,pw756,![pw761,pw762,pw763,pw764]⟩

private def gap61Cap : ℚ := cornerBlendUpper qHi (13/16:ℚ) (7/8:ℚ) pw112.cert.values.hi

private theorem gap61 : MomentBlendGap criticalQ ((13/16:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap61Cap:ℝ) :=
  momentBlendGap_rational_separated pw112 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111110101 : Fin 3 → ℚ := ![(35498151/8388608:ℚ), (-4625745/1048576:ℚ), (-2335557/524288:ℚ)]

private def mixed_111110101 : ℚ := (772941/131072:ℚ)

private def form_111110101 : CornerBilinear := cornerBilinearOf 0 shift_111110101 mixed_111110101

private theorem check_111110101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111110101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111110101) (cross:=mixed_111110101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111110101) (ps:=profiles) box_111110101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt180 pt182 pt181 pt183 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw53,pw249,pw45,pw64] (by decide +kernel) (gx:=gap55Cap) (gy:=gap61Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap55) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap61) hp (by decide +kernel) hx hy)

private theorem check_11111010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11111010 :=
  adaptiveCornerCheck_split box_11111010 true check_111110100 check_111110101

private def box_11111011 : RayRectangle := box_1111101.half true true

private def pw765 := cornerPower qLo qHi (32450817/33554432:ℚ) (9483739111295,9483739111302) (by decide +kernel)

private def pw766 := cornerPower qLo qHi (26269439/33554432:ℚ) (6784532437274,6784532437295) (by decide +kernel)

private def pw767 := cornerPower qLo qHi (34658047/33554432:ℚ) (10526290992396,10526290992403) (by decide +kernel)

private def pt184 : CornerPoint qLo qHi := ⟨pw34,pw0,![pw765,pw766,pw767,pw766]⟩

private def gap62Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw53.cert.values.hi

private theorem gap62 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap62Cap:ℝ) :=
  momentBlendGap_rational_separated pw53 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11111011 : Fin 3 → ℚ := ![(-2960693/16777216:ℚ), (2275457/1048576:ℚ), (1223057/2097152:ℚ)]

private def mixed_11111011 : ℚ := (-212945/131072:ℚ)

private def form_11111011 : CornerBilinear := cornerBilinearOf 0 shift_11111011 mixed_11111011

private theorem check_11111011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111011) (cross:=mixed_11111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111011) (ps:=profiles) box_11111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt182 pt179 pt183 pt184 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw28,pw112,pw18,pw89] (by decide +kernel) (gx:=gap55Cap) (gy:=gap62Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap55) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) hp (by decide +kernel) hx hy)

private theorem check_1111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111101 :=
  adaptiveCornerCheck_split box_1111101 true check_11111010 check_11111011

private theorem check_111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111110 :=
  adaptiveCornerCheck_split box_111110 false check_1111100 check_1111101

private def box_111111 : RayRectangle := box_11111.half false true

private def box_1111110 : RayRectangle := box_111111.half true false

private def box_11111100 : RayRectangle := box_1111110.half false false

private def pw768 := cornerPower qLo qHi (28749511/33554432:ℚ) (7827412496676,7827412496692) (by decide +kernel)

private def pw769 := cornerPower qLo qHi (25776441/33554432:ℚ) (6583837413417,6583837413438) (by decide +kernel)

private def pw770 := cornerPower qLo qHi (29970745/33554432:ℚ) (8360915994113,8360915994126) (by decide +kernel)

private def pw771 := cornerPower qLo qHi (34165049/33554432:ℚ) (10289959704888,10289959704893) (by decide +kernel)

private def pt185 : CornerPoint qLo qHi := ⟨pw756,pw34,![pw768,pw769,pw770,pw771]⟩

private def pw772 := cornerPower qLo qHi (7703895/8388608:ℚ) (8737532564881,8737532564892) (by decide +kernel)

private def pw773 := cornerPower qLo qHi (6976169/8388608:ℚ) (7465990700096,7465990700114) (by decide +kernel)

private def pw774 := cornerPower qLo qHi (8024745/8388608:ℚ) (9321284145453,9321284145461) (by decide +kernel)

private def pt186 : CornerPoint qLo qHi := ⟨pw756,pw756,![pw772,pw773,pw774,pw774]⟩

private def gap63Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw15.cert.values.hi

private theorem gap63 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap63Cap:ℝ) :=
  momentBlendGap_rational_separated pw15 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11111100 : Fin 3 → ℚ := ![(15467511/16777216:ℚ), (-811/32768:ℚ), (-323775/2097152:ℚ)]

private def mixed_11111100 : ℚ := (25347/131072:ℚ)

private def form_11111100 : CornerBilinear := cornerBilinearOf 0 shift_11111100 mixed_11111100

private theorem check_11111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111100) (cross:=mixed_11111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111100) (ps:=profiles) box_11111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt177 pt183 pt185 pt186 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw64,pw29,pw45,pw45] (by decide +kernel) (gx:=gap63Cap) (gy:=gap63Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) hp (by decide +kernel) hx hy)

private def box_11111101 : RayRectangle := box_1111110.half false true

private def pw775 := cornerPower qLo qHi (16286969/16777216:ℚ) (9540832589916,9540832589922) (by decide +kernel)

private def pw776 := cornerPower qLo qHi (15170311/16777216:ℚ) (8525048570394,8525048570406) (by decide +kernel)

private def pw777 := cornerPower qLo qHi (17267463/16777216:ℚ) (10467084312062,10467084312069) (by decide +kernel)

private def pt187 : CornerPoint qLo qHi := ⟨pw0,pw756,![pw775,pw776,pw776,pw777]⟩

private def shift_11111101 : Fin 3 → ℚ := ![(16043555/16777216:ℚ), (-33549/524288:ℚ), (-441907/2097152:ℚ)]

private def mixed_11111101 : ℚ := (33785/131072:ℚ)

private def form_11111101 : CornerBilinear := cornerBilinearOf 0 shift_11111101 mixed_11111101

private theorem check_11111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111101) (cross:=mixed_11111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111101) (ps:=profiles) box_11111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt185 pt186 pt178 pt187 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw89,pw28,pw46] (by decide +kernel) (gx:=gap62Cap) (gy:=gap63Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) hp (by decide +kernel) hx hy)

private theorem check_1111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111110 :=
  adaptiveCornerCheck_split box_1111110 false check_11111100 check_11111101

private def box_1111111 : RayRectangle := box_111111.half true true

private def box_11111110 : RayRectangle := box_1111111.half false false

private def box_111111100 : RayRectangle := box_11111110.half false false

private def pw778 := cornerPower qLo qHi (7474045/8388608:ℚ) (8327970647032,8327970647045) (by decide +kernel)

private def pw779 := cornerPower qLo qHi (6681731/8388608:ℚ) (6972752627926,6972752627946) (by decide +kernel)

private def pw780 := cornerPower qLo qHi (8254595/8388608:ℚ) (9747978573591,9747978573596) (by decide +kernel)

private def pw781 := cornerPower qLo qHi (7730307/8388608:ℚ) (8785058841709,8785058841720) (by decide +kernel)

private def pt188 : CornerPoint qLo qHi := ⟨pw747,pw756,![pw778,pw779,pw780,pw781]⟩

private def pw782 := cornerPower qLo qHi (16344899/16777216:ℚ) (9594674426857,9594674426863) (by decide +kernel)

private def pw783 := cornerPower qLo qHi (14063805/16777216:ℚ) (7560749218882,7560749218900) (by decide +kernel)

private def pw784 := cornerPower qLo qHi (17209533/16777216:ℚ) (10411481960935,10411481960941) (by decide +kernel)

private def pt189 : CornerPoint qLo qHi := ⟨pw747,pw0,![pw782,pw783,pw784,pw783]⟩

private def shift_111111100 : Fin 3 → ℚ := ![(75668083/16777216:ℚ), (-4276941/1048576:ℚ), (-8962087/2097152:ℚ)]

private def mixed_111111100 : ℚ := (635817/131072:ℚ)

private def form_111111100 : CornerBilinear := cornerBilinearOf 0 shift_111111100 mixed_111111100

private theorem check_111111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111111100) (cross:=mixed_111111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111111100) (ps:=profiles) box_111111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt183 pt184 pt188 pt189 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw29,pw18,pw64] (by decide +kernel) (gx:=gap60Cap) (gy:=gap62Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap60) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) hp (by decide +kernel) hx hy)

private def box_111111101 : RayRectangle := box_11111110.half false true

private def pw785 := cornerPower qLo qHi (16621671/16777216:ℚ) (9853453862755,9853453862759) (by decide +kernel)

private def pw786 := cornerPower qLo qHi (14835609/16777216:ℚ) (8228866056963,8228866056977) (by decide +kernel)

private def pw787 := cornerPower qLo qHi (16932761/16777216:ℚ) (10147343069053,10147343069057) (by decide +kernel)

private def pt190 : CornerPoint qLo qHi := ⟨pw756,pw0,![pw785,pw786,pw787,pw786]⟩

private def shift_111111101 : Fin 3 → ℚ := ![(25840729/8388608:ℚ), (-303977/131072:ℚ), (-2726297/1048576:ℚ)]

private def mixed_111111101 : ℚ := (11433/4096:ℚ)

private def form_111111101 : CornerBilinear := cornerBilinearOf 0 shift_111111101 mixed_111111101

private theorem check_111111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111111101) (cross:=mixed_111111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111111101) (ps:=profiles) box_111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt188 pt189 pt186 pt190 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw89,pw45,pw28] (by decide +kernel) (gx:=gap61Cap) (gy:=gap62Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap61) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) hp (by decide +kernel) hx hy)

private theorem check_11111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11111110 :=
  adaptiveCornerCheck_split box_11111110 false check_111111100 check_111111101

private def box_11111111 : RayRectangle := box_1111111.half false true

private def box_111111110 : RayRectangle := box_11111111.half true false

private def pw788 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw789 := cornerPower qLo qHi (15923127/16777216:ℚ) (9205232557509,9205232557517) (by decide +kernel)

private def pw790 := cornerPower qLo qHi (14485577/16777216:ℚ) (7923272603041,7923272603057) (by decide +kernel)

private def pw791 := cornerPower qLo qHi (16582729/16777216:ℚ) (9816889900185,9816889900189) (by decide +kernel)

private def pw792 := cornerPower qLo qHi (15534153/16777216:ℚ) (8851380904006,8851380904016) (by decide +kernel)

private def pt191 : CornerPoint qLo qHi := ⟨pw756,pw788,![pw789,pw790,pw791,pw792]⟩

private def pw793 := cornerPower qLo qHi (2102371/2097152:ℚ) (10039472284908,10039472284911) (by decide +kernel)

private def pw794 := cornerPower qLo qHi (1960861/2097152:ℚ) (8989714112025,8989714112035) (by decide +kernel)

private def pw795 := cornerPower qLo qHi (2091933/2097152:ℚ) (9960585134922,9960585134925) (by decide +kernel)

private def pt192 : CornerPoint qLo qHi := ⟨pw0,pw788,![pw793,pw794,pw794,pw795]⟩

private def gap64Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw53.cert.values.hi

private theorem gap64 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap64Cap:ℝ) :=
  momentBlendGap_rational_separated pw53 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111111110 : Fin 3 → ℚ := ![(4716913/8388608:ℚ), (402665/1048576:ℚ), (125585/524288:ℚ)]

private def mixed_111111110 : ℚ := (-8331/32768:ℚ)

private def form_111111110 : CornerBilinear := cornerBilinearOf 0 shift_111111110 mixed_111111110

private theorem check_111111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111111110) (cross:=mixed_111111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111111110) (ps:=profiles) box_111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt186 pt191 pt187 pt192 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw64,pw17,pw45] (by decide +kernel) (gx:=gap62Cap) (gy:=gap64Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap64) hp (by decide +kernel) hx hy)

private def box_111111111 : RayRectangle := box_11111111.half true true

private def pw796 := cornerPower qLo qHi (8675343/8388608:ℚ) (10547154512249,10547154512256) (by decide +kernel)

private def pw797 := cornerPower qLo qHi (8101873/8388608:ℚ) (9463678605749,9463678605756) (by decide +kernel)

private def pt193 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw796,pw797,pw797,pw797]⟩

private def gap65Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (1:ℚ) pw64.cert.values.hi

private theorem gap65 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap65Cap:ℝ) :=
  momentBlendGap_rational_separated pw64 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111111111 : Fin 3 → ℚ := ![(13365629/4194304:ℚ), (-2349655/1048576:ℚ), (-671019/262144:ℚ)]

private def mixed_111111111 : ℚ := (83413/32768:ℚ)

private def form_111111111 : CornerBilinear := cornerBilinearOf 0 shift_111111111 mixed_111111111

private theorem check_111111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111111111) (cross:=mixed_111111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111111111) (ps:=profiles) box_111111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt191 pt190 pt192 pt193 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw28,pw45,pw17] (by decide +kernel) (gx:=gap62Cap) (gy:=gap65Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap65) hp (by decide +kernel) hx hy)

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

def weights : Fin 10 → Fin 4 → ℚ := ![![(47/100:ℚ), (321/800:ℚ), (79/800:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (321/800:ℚ), (19/160:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (167/400:ℚ), (33/400:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (671/1600:ℚ), (33/400:ℚ), (9/320:ℚ)], ![(47/100:ℚ), (671/1600:ℚ), (161/1600:ℚ), (1/100:ℚ)], ![(389/800:ℚ), (321/800:ℚ), (33/400:ℚ), (3/100:ℚ)], ![(781/1600:ℚ), (671/1600:ℚ), (33/400:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (321/800:ℚ), (33/400:ℚ), (21/800:ℚ)], ![(49/100:ℚ), (321/800:ℚ), (79/800:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (167/400:ℚ), (33/400:ℚ), (1/100:ℚ)]]

def coeffs : Fin 10 → Fin 3 → ℚ := ![![(3175287/25000000:ℚ), (422966803/1000000000:ℚ), (450021717/1000000000:ℚ)], ![(127877991/1000000000:ℚ), (403133553/1000000000:ℚ), (58623557/125000000:ℚ)], ![(22180207/200000000:ℚ), (109083047/250000000:ℚ), (452766777/1000000000:ℚ)], ![(109143043/1000000000:ℚ), (109196929/250000000:ℚ), (454069241/1000000000:ℚ)], ![(109927381/1000000000:ℚ), (421358783/1000000000:ℚ), (117178459/250000000:ℚ)], ![(6934579/62500000:ℚ), (85639579/200000000:ℚ), (460848841/1000000000:ℚ)], ![(92050901/1000000000:ℚ), (42550079/100000000:ℚ), (482448309/1000000000:ℚ)], ![(53717079/500000000:ℚ), (425004009/1000000000:ℚ), (467561833/1000000000:ℚ)], ![(10817041/100000000:ℚ), (408008231/1000000000:ℚ), (483821359/1000000000:ℚ)], ![(23003049/250000000:ℚ), (423385413/1000000000:ℚ), (484602391/1000000000:ℚ)]]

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


end HlawkaSeamThinStrip111110Chart0
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 10 → Fin 4 → ℚ := ![![(47/100:ℚ), (321/800:ℚ), (79/800:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (321/800:ℚ), (19/160:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (167/400:ℚ), (33/400:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (671/1600:ℚ), (33/400:ℚ), (9/320:ℚ)], ![(47/100:ℚ), (671/1600:ℚ), (161/1600:ℚ), (1/100:ℚ)], ![(389/800:ℚ), (321/800:ℚ), (33/400:ℚ), (3/100:ℚ)], ![(781/1600:ℚ), (671/1600:ℚ), (33/400:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (321/800:ℚ), (33/400:ℚ), (21/800:ℚ)], ![(49/100:ℚ), (321/800:ℚ), (79/800:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (167/400:ℚ), (33/400:ℚ), (1/100:ℚ)]]
      let A : Fin 10 → Fin 3 → ℚ := ![![(3175287/25000000:ℚ), (422966803/1000000000:ℚ), (450021717/1000000000:ℚ)], ![(127877991/1000000000:ℚ), (403133553/1000000000:ℚ), (58623557/125000000:ℚ)], ![(22180207/200000000:ℚ), (109083047/250000000:ℚ), (452766777/1000000000:ℚ)], ![(109143043/1000000000:ℚ), (109196929/250000000:ℚ), (454069241/1000000000:ℚ)], ![(109927381/1000000000:ℚ), (421358783/1000000000:ℚ), (117178459/250000000:ℚ)], ![(6934579/62500000:ℚ), (85639579/200000000:ℚ), (460848841/1000000000:ℚ)], ![(92050901/1000000000:ℚ), (42550079/100000000:ℚ), (482448309/1000000000:ℚ)], ![(53717079/500000000:ℚ), (425004009/1000000000:ℚ), (467561833/1000000000:ℚ)], ![(10817041/100000000:ℚ), (408008231/1000000000:ℚ), (483821359/1000000000:ℚ)], ![(23003049/250000000:ℚ), (423385413/1000000000:ℚ), (484602391/1000000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 10,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  obtain ⟨h,H⟩ := HlawkaSeamThinStrip111110Chart0.verified x y hx hy
  refine ⟨h,?_⟩
  intro j
  have Hj := H j
  fin_cases j <;> exact Hj


#print axioms solution

