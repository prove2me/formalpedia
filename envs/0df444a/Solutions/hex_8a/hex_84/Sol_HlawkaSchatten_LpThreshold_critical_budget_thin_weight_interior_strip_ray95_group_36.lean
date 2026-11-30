-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_budget_thin_weight_interior_strip_ray95_group_36
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:33:43.211461+00:00
-- url     : https://prove2.me/submissions/e2007229-9dd2-4546-82f2-62c153ed893c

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

namespace HlawkaSeamThinStrip111100Chart1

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

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (1056301/16777216:ℚ) (124901452579,124901452586) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (32498131/16777216:ℚ) (28516993567085,28516993567289) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw2,pw1]⟩

private def pw3 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (6996683/33554432:ℚ) (833424161613,833424161630) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (26557749/33554432:ℚ) (6902928587044,6902928587064) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (40551115/33554432:ℚ) (13501057149270,13501057149300) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (87871/16777216:ℚ) (2426049861,2426049864) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (33466561/16777216:ℚ) (29875576322498,29875576322721) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw7,pw7,pw7,pw8]⟩

private def pw9 := cornerPower qLo qHi (4535179/8388608:ℚ) (3772799277645,3772799277672) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (3853429/8388608:ℚ) (2914286502195,2914286502222) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (12242037/8388608:ℚ) (18205115858317,18205115858393) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw9,pw10,pw10,pw11]⟩

private def gap0Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw12 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def gap1Cap : ℚ := 4*(pw12.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw12 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw13 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def pw14 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw15 := cornerPower (2-qHi) (2-qLo) (16/31:ℚ) (7599480737076,7599480737133) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def shift_0 : Fin 3 → ℚ := ![(22410399/33554432:ℚ), (8417033/33554432:ℚ), (6480173/33554432:ℚ)]

private def mixed_0 : ℚ := (-8855689/33554432:ℚ)

private def form_0 : CornerBilinear := cornerBilinearOf 1 shift_0 mixed_0

private theorem check_0 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0) (cross:=mixed_0)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0) (ps:=profiles) box_0 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw13,pw14,pw15,pw16] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_1 : RayRectangle := box_root.half true true

private def box_10 : RayRectangle := box_1.half true false

private def box_100 : RayRectangle := box_10.half false false

private def box_1000 : RayRectangle := box_100.half true false

private def box_10000 : RayRectangle := box_1000.half false false

private def pw17 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (2731209/8388608:ℚ) (1688854963469,1688854963492) (by decide +kernel)

private def pw19 := cornerPower qLo qHi (7754551/8388608:ℚ) (8828767675360,8828767675370) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (9022665/8388608:ℚ) (11224216408206,11224216408218) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw17,![pw18,pw19,pw20,pw18]⟩

private def pw21 := cornerPower qLo qHi (545383/2097152:ℚ) (1182797939291,1182797939311) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (1551769/2097152:ℚ) (6204151692935,6204151692958) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (1593959/2097152:ℚ) (6473622033380,6473622033402) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (503193/2097152:ℚ) (1041092137407,1041092137426) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw12,pw3,![pw21,pw22,pw23,pw24]⟩

private def pw25 := cornerPower qLo qHi (3028657/8388608:ℚ) (1989525429073,1989525429098) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (7457103/8388608:ℚ) (8298070107318,8298070107331) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (5125809/8388608:ℚ) (4580711759928,4580711759955) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (1165647/8388608:ℚ) (438018470398,438018470411) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw12,pw17,![pw25,pw26,pw27,pw28]⟩

private def pw29 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap2Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw29.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw29 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw30 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def gap3Cap : ℚ := 4*(pw30.cert.values.hi)

private theorem gap3 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_uniform pw30 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw31 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def pw32 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw33 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (by decide +kernel)

private def pw34 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def shift_10000 : Fin 3 → ℚ := ![(6659163/8388608:ℚ), (6321643/16777216:ℚ), (1345457/4194304:ℚ)]

private def mixed_10000 : ℚ := (539653/2097152:ℚ)

private def form_10000 : CornerBilinear := cornerBilinearOf 1 shift_10000 mixed_10000

private theorem check_10000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10000) (cross:=mixed_10000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10000) (ps:=profiles) box_10000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw31,pw32,pw33,pw34] (by decide +kernel) (gx:=gap2Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_10001 : RayRectangle := box_1000.half false true

private def pw35 := cornerPower qLo qHi (10723285/33554432:ℚ) (1639738674435,1639738674458) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (22831147/33554432:ℚ) (5431992292375,5431992292400) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw35,pw36,pw35,pw36]⟩

private def pw37 := cornerPower qLo qHi (7299099/16777216:ℚ) (2673709917252,2673709917279) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (13672421/16777216:ℚ) (7229983274392,7229983274411) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (3104795/16777216:ℚ) (689792764797,689792764813) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (9478117/16777216:ℚ) (4045132376140,4045132376168) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw3,pw17,![pw37,pw38,pw39,pw40]⟩

private def gap4Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw41 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def pw42 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw43 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def pw44 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def shift_10001 : Fin 3 → ℚ := ![(6391451/8388608:ℚ), (6053931/16777216:ℚ), (319391/4194304:ℚ)]

private def mixed_10001 : ℚ := (-486413/2097152:ℚ)

private def form_10001 : CornerBilinear := cornerBilinearOf 1 shift_10001 mixed_10001

private theorem check_10001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10001) (cross:=mixed_10001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10001) (ps:=profiles) box_10001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt6 pt7 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw41,pw42,pw43,pw44] (by decide +kernel) (gx:=gap4Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private theorem check_1000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1000 :=
  adaptiveCornerCheck_split box_1000 false check_10000 check_10001

private def box_1001 : RayRectangle := box_100.half true true

private def box_10010 : RayRectangle := box_1001.half false false

private def pw45 := cornerPower qLo qHi (14942265/33554432:ℚ) (2774275872968,2774275872995) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (35389383/33554432:ℚ) (10880509822906,10880509822915) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (31719481/33554432:ℚ) (9147220810436,9147220810445) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw45,pw46,pw47,pw45]⟩

private def pw48 := cornerPower qLo qHi (4291403/8388608:ℚ) (3456466205016,3456466205044) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (8291509/8388608:ℚ) (9817161067265,9817161067270) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (97099/8388608:ℚ) (8526278508,8526278511) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw48,pw49,pw48,pw50]⟩

private def pw51 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap5Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw51.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw51 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw52 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def pw53 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def pw54 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def pw55 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def shift_10010 : Fin 3 → ℚ := ![(8232371/8388608:ℚ), (9557335/16777216:ℚ), (-1890235/4194304:ℚ)]

private def mixed_10010 : ℚ := (-1033555/2097152:ℚ)

private def form_10010 : CornerBilinear := cornerBilinearOf 1 shift_10010 mixed_10010

private theorem check_10010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010) (cross:=mixed_10010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010) (ps:=profiles) box_10010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt9 pt6 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw52,pw53,pw54,pw55] (by decide +kernel) (gx:=gap2Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_10011 : RayRectangle := box_1001.half false true

private def box_100110 : RayRectangle := box_10011.half false false

private def pw56 := cornerPower qLo qHi (13243663/33554432:ℚ) (2291313077371,2291313077397) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (28699377/33554432:ℚ) (7805789419820,7805789419836) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (11922161/33554432:ℚ) (1939661389204,1939661389229) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw17,pw17,![pw56,pw57,pw56,pw58]⟩

private def pw59 := cornerPower qLo qHi (18439965/33554432:ℚ) (3871915918426,3871915918454) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (31891683/33554432:ℚ) (9226053946835,9226053946843) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (10051357/33554432:ℚ) (1479899421882,1479899421904) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (6725859/33554432:ℚ) (782875665236,782875665253) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw17,pw12,![pw59,pw60,pw61,pw62]⟩

private def gap6Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw51.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw51 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw63 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw64 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def shift_100110 : Fin 3 → ℚ := ![(3210587/4194304:ℚ), (3873069/8388608:ℚ), (-286829/1048576:ℚ)]

private def mixed_100110 : ℚ := (-72659/524288:ℚ)

private def form_100110 : CornerBilinear := cornerBilinearOf 1 shift_100110 mixed_100110

private theorem check_100110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100110) (cross:=mixed_100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100110) (ps:=profiles) box_100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt10 pt11 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw13,pw63,pw64,pw31] (by decide +kernel) (gx:=gap6Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_100111 : RayRectangle := box_10011.half false true

private def box_1001110 : RayRectangle := box_100111.half true false

private def pw65 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (15122969/33554432:ℚ) (2827640177989,2827640178016) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (31014375/33554432:ℚ) (8827040358079,8827040358089) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (10928665/33554432:ℚ) (1689793230166,1689793230189) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (10042855/33554432:ℚ) (1477915885707,1477915885729) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw17,pw65,![pw66,pw67,pw68,pw69]⟩

private def pw70 := cornerPower qLo qHi (16667785/33554432:ℚ) (3298938900916,3298938900943) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (29469559/33554432:ℚ) (8140400087834,8140400087849) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (4084873/33554432:ℚ) (355172010080,355172010091) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (16886647/33554432:ℚ) (3367859248142,3367859248170) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw3,pw65,![pw70,pw71,pw72,pw73]⟩

private def gap7Cap : ℚ := 4*(pw30.cert.values.hi)

private theorem gap7 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_uniform pw30 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw74 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def gap8Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw51.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw51 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw75 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def pw76 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def shift_1001110 : Fin 3 → ℚ := ![(3220331/4194304:ℚ), (394887/1048576:ℚ), (27565/2097152:ℚ)]

private def mixed_1001110 : ℚ := (-190281/524288:ℚ)

private def form_1001110 : CornerBilinear := cornerBilinearOf 1 shift_1001110 mixed_1001110

private theorem check_1001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001110) (cross:=mixed_1001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001110) (ps:=profiles) box_1001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt13 pt8 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw32,pw75,pw76] (by decide +kernel) (gx:=gap7Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_1001111 : RayRectangle := box_100111.half true true

private def box_10011110 : RayRectangle := box_1001111.half false false

private def pw77 := cornerPower qLo qHi (7918057/16777216:ℚ) (3041877441920,3041877441947) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (15150615/16777216:ℚ) (8507512413322,8507512413334) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (3723753/16777216:ℚ) (920127800297,920127800315) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (6762007/16777216:ℚ) (2368664849154,2368664849180) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw30,pw65,![pw77,pw78,pw79,pw80]⟩

private def pw81 := cornerPower qLo qHi (1152503/2097152:ℚ) (3871943540958,3871943540986) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (1993225/2097152:ℚ) (9226015889769,9226015889777) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (366071/2097152:ℚ) (628776153027,628776153042) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (682505/2097152:ℚ) (1687689810460,1687689810484) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw30,pw12,![pw81,pw82,pw83,pw84]⟩

private def pw85 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap9Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw85.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw85 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap10Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw31.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw31 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw86 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def shift_10011110 : Fin 3 → ℚ := ![(-755179/2097152:ℚ), (5900573/16777216:ℚ), (25785/262144:ℚ)]

private def mixed_10011110 : ℚ := (356531/131072:ℚ)

private def form_10011110 : CornerBilinear := cornerBilinearOf 1 shift_10011110 mixed_10011110

private theorem check_10011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011110) (cross:=mixed_10011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011110) (ps:=profiles) box_10011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt12 pt15 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw13,pw86,pw34,pw75] (by decide +kernel) (gx:=gap9Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_10011111 : RayRectangle := box_1001111.half false true

private def pw87 := cornerPower qLo qHi (9434467/16777216:ℚ) (4015645541138,4015645541166) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (15731357/16777216:ℚ) (9030138665626,9030138665635) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (1045859/16777216:ℚ) (122950156134,122950156141) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (7342749/16777216:ℚ) (2699096637916,2699096637942) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw3,pw12,![pw87,pw88,pw89,pw90]⟩

private def gap11Cap : ℚ := 4*(pw74.cert.values.hi)

private theorem gap11 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_uniform pw74 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_10011111 : Fin 3 → ℚ := ![(28563/1048576:ℚ), (3356439/8388608:ℚ), (-103997/2097152:ℚ)]

private def mixed_10011111 : ℚ := (402785/262144:ℚ)

private def form_10011111 : CornerBilinear := cornerBilinearOf 1 shift_10011111 mixed_10011111

private theorem check_10011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10011111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011111) (cross:=mixed_10011111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011111) (ps:=profiles) box_10011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt16 pt14 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw13,pw86,pw51,pw52] (by decide +kernel) (gx:=gap11Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_1001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1001111 :=
  adaptiveCornerCheck_split box_1001111 false check_10011110 check_10011111

private theorem check_100111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100111 :=
  adaptiveCornerCheck_split box_100111 true check_1001110 check_1001111

private theorem check_10011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10011 :=
  adaptiveCornerCheck_split box_10011 false check_100110 check_100111

private theorem check_1001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1001 :=
  adaptiveCornerCheck_split box_1001 false check_10010 check_10011

private theorem check_100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100 :=
  adaptiveCornerCheck_split box_100 true check_1000 check_1001

private def box_101 : RayRectangle := box_10.half false true

private def box_1010 : RayRectangle := box_101.half true false

private def pw91 := cornerPower qLo qHi (22329637/33554432:ℚ) (5244094270508,5244094270534) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (19613403/33554432:ℚ) (4269643311953,4269643311981) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (44779227/33554432:ℚ) (15799310016479,15799310016531) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw0,pw17,![pw91,pw92,pw92,pw93]⟩

private def gap12Cap : ℚ := 4*(pw12.cert.values.hi)

private theorem gap12 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_uniform pw12 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw94 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw95 := cornerPower (2-qHi) (2-qLo) (32/47:ℚ) (8525313722457,8525313722495) (by decide +kernel)

private def shift_1010 : Fin 3 → ℚ := ![(9359785/16777216:ℚ), (6053931/16777216:ℚ), (319391/4194304:ℚ)]

private def mixed_1010 : ℚ := (-39251/524288:ℚ)

private def form_1010 : CornerBilinear := cornerBilinearOf 1 shift_1010 mixed_1010

private theorem check_1010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010) (cross:=mixed_1010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010) (ps:=profiles) box_1010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt8 pt3 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw94,pw76,pw95] (by decide +kernel) (gx:=gap12Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_1011 : RayRectangle := box_101.half true true

private def box_10110 : RayRectangle := box_1011.half false false

private def pw96 := cornerPower qLo qHi (19443943/33554432:ℚ) (4211322354005,4211322354032) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (22499097/33554432:ℚ) (5307311713414,5307311713439) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (5721881/33554432:ℚ) (605918567560,605918567575) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (30887705/33554432:ℚ) (8769968048889,8769968048900) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw12,pw17,![pw96,pw97,pw98,pw99]⟩

private def pw100 := cornerPower qLo qHi (23697825/33554432:ℚ) (5762421727553,5762421727577) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (26633823/33554432:ℚ) (6934294715744,6934294715765) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (9856607/33554432:ℚ) (1434710794867,1434710794889) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw100,pw101,pw102,pw101]⟩

private def gap13Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap13 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw103 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def pw104 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def shift_10110 : Fin 3 → ℚ := ![(3526009/8388608:ℚ), (3224877/8388608:ℚ), (-4777/262144:ℚ)]

private def mixed_10110 : ℚ := (8427/1048576:ℚ)

private def form_10110 : CornerBilinear := cornerBilinearOf 1 shift_10110 mixed_10110

private theorem check_10110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10110) (cross:=mixed_10110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10110) (ps:=profiles) box_10110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt17 pt19 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw86,pw104,pw32] (by decide +kernel) (gx:=gap13Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_10111 : RayRectangle := box_1011.half false true

private def pw105 := cornerPower qLo qHi (13241431/16777216:ℚ) (6872103161670,6872103161690) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (11924393/16777216:ℚ) (5820710916384,5820710916408) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (20313001/16777216:ℚ) (13540596073967,13540596073997) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw105,pw106,pw106,pw107]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw29.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw29 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw108 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def shift_10111 : Fin 3 → ℚ := ![(5402257/8388608:ℚ), (2286753/8388608:ℚ), (-160235/4194304:ℚ)]

private def mixed_10111 : ℚ := (100657/2097152:ℚ)

private def form_10111 : CornerBilinear := cornerBilinearOf 1 shift_10111 mixed_10111

private theorem check_10111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10111) (cross:=mixed_10111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10111) (ps:=profiles) box_10111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt20 pt18 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw14,pw14,pw103,pw108] (by decide +kernel) (gx:=gap14Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_1011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1011 :=
  adaptiveCornerCheck_split box_1011 false check_10110 check_10111

private theorem check_101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_101 :=
  adaptiveCornerCheck_split box_101 true check_1010 check_1011

private theorem check_10 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10 :=
  adaptiveCornerCheck_split box_10 false check_100 check_101

private def box_11 : RayRectangle := box_1.half true true

private def box_110 : RayRectangle := box_11.half false false

private def box_1100 : RayRectangle := box_110.half false false

private def pw109 := cornerPower qLo qHi (11251265/16777216:ℚ) (5308595289695,5308595289721) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (22303167/16777216:ℚ) (15702734519069,15702734519120) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw109,pw110,pw109,pw109]⟩

private def pw111 := cornerPower qLo qHi (6326843/8388608:ℚ) (6394956404426,6394956404448) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (10450373/8388608:ℚ) (14166801834960,14166801834996) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (2132539/8388608:ℚ) (1140973425486,1140973425505) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw111,pw112,pw113,pw113]⟩

private def shift_1100 : Fin 3 → ℚ := ![(1686689/2097152:ℚ), (763939/2097152:ℚ), (-334647/8388608:ℚ)]

private def mixed_1100 : ℚ := (-581495/4194304:ℚ)

private def form_1100 : CornerBilinear := cornerBilinearOf 1 shift_1100 mixed_1100

private theorem check_1100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100) (cross:=mixed_1100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100) (ps:=profiles) box_1100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt22 pt10 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw43,pw108,pw86,pw44] (by decide +kernel) (gx:=gap2Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_1101 : RayRectangle := box_110.half false true

private def box_11010 : RayRectangle := box_1101.half true false

private def box_110100 : RayRectangle := box_11010.half false false

private def pw114 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (21119607/33554432:ℚ) (4800881716526,4800881716552) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (37600649/33554432:ℚ) (11977582839970,11977582839988) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (12730999/33554432:ℚ) (2152331897534,2152331897559) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (4342391/33554432:ℚ) (391309209745,391309209757) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw12,pw114,![pw115,pw116,pw117,pw118]⟩

private def pw119 := cornerPower qLo qHi (11430505/16777216:ℚ) (5443257778163,5443257778188) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (17929623/16777216:ℚ) (11110360947759,11110360947770) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (3041897/16777216:ℚ) (667776010517,667776010532) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (1152407/16777216:ℚ) (143386384054,143386384061) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw17,pw114,![pw119,pw120,pw121,pw122]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw29.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw29 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw123 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def pw124 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def shift_110100 : Fin 3 → ℚ := ![(3854051/4194304:ℚ), (427443/1048576:ℚ), (-693791/4194304:ℚ)]

private def mixed_110100 : ℚ := (-233525/524288:ℚ)

private def form_110100 : CornerBilinear := cornerBilinearOf 1 shift_110100 mixed_110100

private theorem check_110100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110100) (cross:=mixed_110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110100) (ps:=profiles) box_110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt24 pt12 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw123,pw52,pw124] (by decide +kernel) (gx:=gap6Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_110101 : RayRectangle := box_11010.half false true

private def box_1101010 : RayRectangle := box_110101.half false false

private def box_11010100 : RayRectangle := box_1101010.half true false

private def pw125 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (20706493/33554432:ℚ) (4652894065544,4652894065571) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (33819459/33554432:ℚ) (10125475880989,10125475880993) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (8123581/33554432:ℚ) (1055988851006,1055988851025) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (4459331/33554432:ℚ) (408142461137,408142461149) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw17,pw125,![pw126,pw127,pw128,pw129]⟩

private def pw130 := cornerPower qLo qHi (21584473/33554432:ℚ) (4969444040285,4969444040312) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (32941479/33554432:ℚ) (9712019065190,9712019065195) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (4807257/33554432:ℚ) (459753824208,459753824220) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (7775655/33554432:ℚ) (985208958978,985208958996) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw30,pw125,![pw130,pw131,pw132,pw133]⟩

private def gap16Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw29.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw29 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw134 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def pw135 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def shift_11010100 : Fin 3 → ℚ := ![(5608657/2097152:ℚ), (14426373/16777216:ℚ), (-962585/1048576:ℚ)]

private def mixed_11010100 : ℚ := (-877897/262144:ℚ)

private def form_11010100 : CornerBilinear := cornerBilinearOf 1 shift_11010100 mixed_11010100

private theorem check_11010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11010100) (cross:=mixed_11010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11010100) (ps:=profiles) box_11010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt26 pt16 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw134,pw135,pw104,pw34] (by decide +kernel) (gx:=gap9Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_11010101 : RayRectangle := box_1101010.half true true

private def pw136 := cornerPower qLo qHi (23881489/33554432:ℚ) (5833366741189,5833366741214) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (34838767/33554432:ℚ) (10613419015318,10613419015326) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (2909969/33554432:ℚ) (207486237484,207486237492) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (5478639/33554432:ℚ) (565603569915,565603569929) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw30,pw114,![pw136,pw137,pw138,pw139]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw64.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw64 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11010101 : Fin 3 → ℚ := ![(1931667/2097152:ℚ), (3256169/8388608:ℚ), (-342363/2097152:ℚ)]

private def mixed_11010101 : ℚ := (-142499/262144:ℚ)

private def form_11010101 : CornerBilinear := cornerBilinearOf 1 shift_11010101 mixed_11010101

private theorem check_11010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11010101) (cross:=mixed_11010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11010101) (ps:=profiles) box_11010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt25 pt27 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw54,pw51,pw51] (by decide +kernel) (gx:=gap9Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private theorem check_1101010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101010 :=
  adaptiveCornerCheck_split box_1101010 true check_11010100 check_11010101

private def box_1101011 : RayRectangle := box_110101.half false true

private def box_11010110 : RayRectangle := box_1101011.half true false

private def box_110101100 : RayRectangle := box_11010110.half false false

private def pw140 := cornerPower qLo qHi (4610019/8388608:ℚ) (3871952859419,3871952859447) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (7972893/8388608:ℚ) (9226003051254,9226003051262) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (940003/8388608:ℚ) (311456212669,311456212680) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (3254301/8388608:ℚ) (2229525349612,2229525349638) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw74,pw12,![pw140,pw141,pw142,pw143]⟩

private def pw144 := cornerPower qLo qHi (11043923/16777216:ℚ) (5154378610777,5154378610803) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (16219053/16777216:ℚ) (9477851990963,9477851990969) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (1606739/16777216:ℚ) (242817802688,242817802697) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (4684717/16777216:ℚ) (1323953912987,1323953913008) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw74,pw125,![pw144,pw145,pw146,pw147]⟩

private def pw148 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw149 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap18Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw149.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw149 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw150 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def shift_110101100 : Fin 3 → ℚ := ![(382741/131072:ℚ), (3735393/4194304:ℚ), (-2053963/2097152:ℚ)]

private def mixed_110101100 : ℚ := (-503345/131072:ℚ)

private def form_110101100 : CornerBilinear := cornerBilinearOf 1 shift_110101100 mixed_110101100

private theorem check_110101100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110101100) (cross:=mixed_110101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110101100) (ps:=profiles) box_110101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt27 pt29 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw63,pw150,pw75] (by decide +kernel) (gx:=gap18Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_110101101 : RayRectangle := box_11010110.half false true

private def pw151 := cornerPower qLo qHi (2776805/4194304:ℚ) (5201279588661,5201279588687) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (4038939/4194304:ℚ) (9419293446645,9419293446651) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (155365/4194304:ℚ) (53880613157,53880613162) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (1417499/4194304:ℚ) (1791700005307,1791700005331) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw3,pw125,![pw151,pw152,pw153,pw154]⟩

private def gap19Cap : ℚ := 4*(pw148.cert.values.hi)

private theorem gap19 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_uniform pw148 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_110101101 : Fin 3 → ℚ := ![(-294669/524288:ℚ), (5645153/8388608:ℚ), (-624177/1048576:ℚ)]

private def mixed_110101101 : ℚ := (37783/16384:ℚ)

private def form_110101101 : CornerBilinear := cornerBilinearOf 1 shift_110101101 mixed_110101101

private theorem check_110101101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110101101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110101101) (cross:=mixed_110101101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110101101) (ps:=profiles) box_110101101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt30 pt17 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw86,pw85,pw55] (by decide +kernel) (gx:=gap19Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_11010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11010110 :=
  adaptiveCornerCheck_split box_11010110 false check_110101100 check_110101101

private def box_11010111 : RayRectangle := box_1101011.half true true

private def box_110101110 : RayRectangle := box_11010111.half false false

private def pw155 := cornerPower qLo qHi (24503715/33554432:ℚ) (6076089387612,6076089387636) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (34216541/33554432:ℚ) (10314551019127,10314551019132) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (1435043/33554432:ℚ) (67665710075,67665710081) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (6953565/33554432:ℚ) (825298339397,825298339414) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw74,pw114,![pw155,pw156,pw157,pw158]⟩

private def pw159 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def pw160 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def pw161 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def shift_110101110 : Fin 3 → ℚ := ![(284867/262144:ℚ), (6859607/16777216:ℚ), (-218785/1048576:ℚ)]

private def mixed_110101110 : ℚ := (-118853/131072:ℚ)

private def form_110101110 : CornerBilinear := cornerBilinearOf 1 shift_110101110 mixed_110101110

private theorem check_110101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110101110) (cross:=mixed_110101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110101110) (ps:=profiles) box_110101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt28 pt30 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw159,pw53,pw160,pw161] (by decide +kernel) (gx:=gap18Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_110101111 : RayRectangle := box_11010111.half false true

private def box_1101011110 : RayRectangle := box_110101111.half true false

private def pw162 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (5818109/8388608:ℚ) (5599338262589,5599338262614) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (8337667/8388608:ℚ) (9903922021683,9903922021687) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (575229/8388608:ℚ) (143002218939,143002218946) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (2046211/8388608:ℚ) (1068638688558,1068638688577) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw74,pw162,![pw163,pw164,pw165,pw166]⟩

private def pw167 := cornerPower qLo qHi (23945107/33554432:ℚ) (5858015497091,5858015497115) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (32677997/33554432:ℚ) (9589185215572,9589185215578) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (876435/33554432:ℚ) (30971092744,30971092748) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (9609325/33554432:ℚ) (1378081822100,1378081822122) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw3,pw162,![pw167,pw168,pw169,pw170]⟩

private def gap20Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (11/16:ℚ) pw64.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((11/16:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw64 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1101011110 : Fin 3 → ℚ := ![(199461/32768:ℚ), (5934723/8388608:ℚ), (-682091/1048576:ℚ)]

private def mixed_1101011110 : ℚ := (-546077/65536:ℚ)

private def form_1101011110 : CornerBilinear := cornerBilinearOf 1 shift_1101011110 mixed_1101011110

private theorem check_1101011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1101011110) (cross:=mixed_1101011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1101011110) (ps:=profiles) box_1101011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt33 pt31 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw63,pw85,pw34] (by decide +kernel) (gx:=gap19Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_1101011111 : RayRectangle := box_110101111.half true true

private def pw171 := cornerPower qLo qHi (12671997/16777216:ℚ) (6409629958839,6409629958861) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (16688131/16777216:ℚ) (9915971196104,9915971196108) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (89085/16777216:ℚ) (2479388249,2479388252) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (4105219/16777216:ℚ) (1073939892250,1073939892269) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw3,pw114,![pw171,pw172,pw173,pw174]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (11/16:ℚ) (3/4:ℚ) pw44.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((11/16:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw175 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def shift_1101011111 : Fin 3 → ℚ := ![(2219593/1048576:ℚ), (4109933/8388608:ℚ), (-350311/1048576:ℚ)]

private def mixed_1101011111 : ℚ := (-20951/8192:ℚ)

private def form_1101011111 : CornerBilinear := cornerBilinearOf 1 shift_1101011111 mixed_1101011111

private theorem check_1101011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101011111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1101011111) (cross:=mixed_1101011111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1101011111) (ps:=profiles) box_1101011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt32 pt34 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw43,pw135,pw175,pw104] (by decide +kernel) (gx:=gap19Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_110101111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110101111 :=
  adaptiveCornerCheck_split box_110101111 true check_1101011110 check_1101011111

private theorem check_11010111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11010111 :=
  adaptiveCornerCheck_split box_11010111 false check_110101110 check_110101111

private theorem check_1101011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101011 :=
  adaptiveCornerCheck_split box_1101011 true check_11010110 check_11010111

private theorem check_110101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110101 :=
  adaptiveCornerCheck_split box_110101 false check_1101010 check_1101011

private theorem check_11010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11010 :=
  adaptiveCornerCheck_split box_11010 false check_110100 check_110101

private def box_11011 : RayRectangle := box_1101.half true true

private def box_110110 : RayRectangle := box_11011.half false false

private def pw176 := cornerPower qLo qHi (6838071/8388608:ℚ) (7233102200592,7233102200611) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (9939145/8388608:ℚ) (13084193339004,13084193339030) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (546615/8388608:ℚ) (131892843615,131892843622) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw17,pw0,![pw176,pw177,pw178,pw178]⟩

private def gap22Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw159.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw159 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw179 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (by decide +kernel)

private def shift_110110 : Fin 3 → ℚ := ![(840857/1048576:ℚ), (409947/1048576:ℚ), (-600479/4194304:ℚ)]

private def mixed_110110 : ℚ := (-303509/1048576:ℚ)

private def form_110110 : CornerBilinear := cornerBilinearOf 1 shift_110110 mixed_110110

private theorem check_110110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110110) (cross:=mixed_110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110110) (ps:=profiles) box_110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt23 pt25 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw94,pw179,pw75,pw161] (by decide +kernel) (gx:=gap6Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private def box_110111 : RayRectangle := box_11011.half false true

private def box_1101110 : RayRectangle := box_110111.half false false

private def pw180 := cornerPower qLo qHi (29284173/33554432:ℚ) (8059384696689,8059384696704) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (37824691/33554432:ℚ) (12090895348962,12090895348981) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (75955/33554432:ℚ) (641900120,641900123) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw30,pw0,![pw180,pw181,pw182,pw182]⟩

private def pw183 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw184 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private def shift_1101110 : Fin 3 → ℚ := ![(3810903/2097152:ℚ), (5408765/8388608:ℚ), (-1059895/2097152:ℚ)]

private def mixed_1101110 : ℚ := (-455705/262144:ℚ)

private def form_1101110 : CornerBilinear := cornerBilinearOf 1 shift_1101110 mixed_1101110

private theorem check_1101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1101110) (cross:=mixed_1101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1101110) (ps:=profiles) box_1101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt36 pt28 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw183,pw184,pw150,pw150] (by decide +kernel) (gx:=gap9Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private def box_1101111 : RayRectangle := box_110111.half false true

private def box_11011110 : RayRectangle := box_1101111.half true false

private def box_110111100 : RayRectangle := box_11011110.half false false

private def pw185 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (26331581/33554432:ℚ) (6809987467780,6809987467800) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (36582979/33554432:ℚ) (11467858797358,11467858797372) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (1165757/33554432:ℚ) (48675998515,48675998520) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (3028547/33554432:ℚ) (221045655826,221045655835) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw30,pw185,![pw186,pw187,pw188,pw189]⟩

private def pw190 := cornerPower qLo qHi (27293221/33554432:ℚ) (7208362693458,7208362693477) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (35621339/33554432:ℚ) (10993758168677,10993758168687) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (30245/33554432:ℚ) (149154563,149154566) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (4164059/33554432:ℚ) (366146300751,366146300762) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw74,pw185,![pw190,pw191,pw192,pw193]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw159.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw159 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110111100 : Fin 3 → ℚ := ![(1231417/524288:ℚ), (10424795/16777216:ℚ), (-128971/262144:ℚ)]

private def mixed_110111100 : ℚ := (-169707/65536:ℚ)

private def form_110111100 : CornerBilinear := cornerBilinearOf 1 shift_110111100 mixed_110111100

private theorem check_110111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110111100) (cross:=mixed_110111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110111100) (ps:=profiles) box_110111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt38 pt32 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw94,pw54,pw175,pw124] (by decide +kernel) (gx:=gap18Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private def box_110111101 : RayRectangle := box_11011110.half false true

private def pw194 := cornerPower qLo qHi (14196199/16777216:ℚ) (7673869863598,7673869863615) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (17261081/16777216:ℚ) (10460953386723,10460953386729) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (483865/16777216:ℚ) (36238030380,36238030384) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (2581017/16777216:ℚ) (514680803518,514680803532) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw3,pw185,![pw194,pw195,pw196,pw197]⟩

private def shift_110111101 : Fin 3 → ℚ := ![(1761685/1048576:ℚ), (4861823/8388608:ℚ), (-237813/524288:ℚ)]

private def mixed_110111101 : ℚ := (-129449/65536:ℚ)

private def form_110111101 : CornerBilinear := cornerBilinearOf 1 shift_110111101 mixed_110111101

private theorem check_110111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110111101) (cross:=mixed_110111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110111101) (ps:=profiles) box_110111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt39 pt35 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw183,pw53,pw149,pw51] (by decide +kernel) (gx:=gap19Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private theorem check_11011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11011110 :=
  adaptiveCornerCheck_split box_11011110 false check_110111100 check_110111101

private def box_11011111 : RayRectangle := box_1101111.half true true

private def pw198 := cornerPower qLo qHi (30938485/33554432:ℚ) (8792831026396,8792831026406) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (36170379/33554432:ℚ) (11263537216802,11263537216814) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (2615947/33554432:ℚ) (175254769787,175254769794) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw198,pw199,pw200,pw200]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw183.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw183 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw201 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private def shift_11011111 : Fin 3 → ℚ := ![(-175575/131072:ℚ), (6207427/16777216:ℚ), (-448935/2097152:ℚ)]

private def mixed_11011111 : ℚ := (406505/262144:ℚ)

private def form_11011111 : CornerBilinear := cornerBilinearOf 1 shift_11011111 mixed_11011111

private theorem check_11011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11011111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11011111) (cross:=mixed_11011111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11011111) (ps:=profiles) box_11011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt37 pt40 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw32,pw201,pw175,pw160] (by decide +kernel) (gx:=gap11Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_1101111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101111 :=
  adaptiveCornerCheck_split box_1101111 true check_11011110 check_11011111

private theorem check_110111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110111 :=
  adaptiveCornerCheck_split box_110111 false check_1101110 check_1101111

private theorem check_11011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11011 :=
  adaptiveCornerCheck_split box_11011 false check_110110 check_110111

private theorem check_1101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101 :=
  adaptiveCornerCheck_split box_1101 true check_11010 check_11011

private theorem check_110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110 :=
  adaptiveCornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half false true

private def box_1110 : RayRectangle := box_111.half false false

private def box_11100 : RayRectangle := box_1110.half true false

private def box_111000 : RayRectangle := box_11100.half false false

private def box_1110000 : RayRectangle := box_111000.half false false

private def box_11100000 : RayRectangle := box_1110000.half true false

private def pw202 := cornerPower qLo qHi (322931/524288:ℚ) (4639044158375,4639044158402) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (463501/524288:ℚ) (8225721627060,8225721627074) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (4749/524288:ℚ) (5780597478,5780597481) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (266893/524288:ℚ) (3429549789540,3429549789568) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw30,pw12,![pw202,pw203,pw204,pw205]⟩

private def pw206 := cornerPower qLo qHi (23203451/33554432:ℚ) (5573054249437,5573054249461) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (31322501/33554432:ℚ) (8966438770831,8966438770840) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (1962373/33554432:ℚ) (111119794506,111119794512) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (14545285/33554432:ℚ) (2658366025444,2658366025470) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw30,pw125,![pw206,pw207,pw208,pw209]⟩

private def gap25Cap : ℚ := 4*(pw74.cert.values.hi)

private theorem gap25 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_uniform pw74 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_11100000 : Fin 3 → ℚ := ![(-1470027/1048576:ℚ), (5645153/8388608:ℚ), (-624177/1048576:ℚ)]

private def mixed_11100000 : ℚ := (809639/262144:ℚ)

private def form_11100000 : CornerBilinear := cornerBilinearOf 1 shift_11100000 mixed_11100000

private theorem check_11100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11100000) (cross:=mixed_11100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11100000) (ps:=profiles) box_11100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt31 pt42 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw86,pw149,pw52] (by decide +kernel) (gx:=gap25Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_11100001 : RayRectangle := box_1110000.half true true

private def box_111000010 : RayRectangle := box_11100001.half false false

private def pw210 := cornerPower qLo qHi (22494909/33554432:ℚ) (5305746002688,5305746002713) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (32031043/33554432:ℚ) (9290034804165,9290034804172) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (573763/33554432:ℚ) (15825001411,15825001415) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (13156675/33554432:ℚ) (2267505304840,2267505304866) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw74,pw125,![pw210,pw211,pw212,pw213]⟩

private def pw214 := cornerPower qLo qHi (25993103/33554432:ℚ) (6671764568357,6671764568378) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (32727153/33554432:ℚ) (9612057671461,9612057671467) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (1269873/33554432:ℚ) (55744214995,55744215000) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (9658481/33554432:ℚ) (1389271729296,1389271729317) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw74,pw114,![pw214,pw215,pw216,pw217]⟩

private def gap26Cap : ℚ := 4*(pw148.cert.values.hi)

private theorem gap26 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_uniform pw148 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_111000010 : Fin 3 → ℚ := ![(2611307/1048576:ℚ), (5105273/8388608:ℚ), (-516201/1048576:ℚ)]

private def mixed_111000010 : ℚ := (-45/16:ℚ)

private def form_111000010 : CornerBilinear := cornerBilinearOf 1 shift_111000010 mixed_111000010

private theorem check_111000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111000010) (cross:=mixed_111000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111000010) (ps:=profiles) box_111000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt35 pt44 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw43,pw63,pw149,pw75] (by decide +kernel) (gx:=gap26Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_111000011 : RayRectangle := box_11100001.half false true

private def pw218 := cornerPower qLo qHi (12996539/16777216:ℚ) (6671754397877,6671754397898) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (16363589/16777216:ℚ) (9612069309163,9612069309169) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (1683525/16777216:ℚ) (261465520419,261465520428) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (5877829/16777216:ℚ) (1896902056578,1896902056602) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw30,pw114,![pw218,pw219,pw220,pw221]⟩

private def gap27Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw149.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw149 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111000011 : Fin 3 → ℚ := ![(-3202801/1048576:ℚ), (8012327/8388608:ℚ), (-2109609/2097152:ℚ)]

private def mixed_111000011 : ℚ := (708567/131072:ℚ)

private def form_111000011 : CornerBilinear := cornerBilinearOf 1 shift_111000011 mixed_111000011

private theorem check_111000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111000011) (cross:=mixed_111000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111000011) (ps:=profiles) box_111000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt45 pt43 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw43,pw63,pw85,pw41] (by decide +kernel) (gx:=gap27Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private theorem check_11100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100001 :=
  adaptiveCornerCheck_split box_11100001 false check_111000010 check_111000011

private theorem check_1110000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110000 :=
  adaptiveCornerCheck_split box_1110000 true check_11100000 check_11100001

private def box_1110001 : RayRectangle := box_111000.half false true

private def pw222 := cornerPower qLo qHi (10994813/16777216:ℚ) (5118097856191,5118097856217) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (14171011/16777216:ℚ) (7652300886982,7652300886999) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (1588099/16777216:ℚ) (238368196361,238368196370) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (9976707/16777216:ℚ) (4387550923438,4387550923465) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw17,pw12,![pw222,pw223,pw224,pw225]⟩

private def pw226 := cornerPower qLo qHi (1654841/2097152:ℚ) (6869879883239,6869879883259) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (2015175/2097152:ℚ) (9387565472495,9387565472501) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (442311/2097152:ℚ) (848633962414,848633962431) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (966599/2097152:ℚ) (2929845098639,2929845098666) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw17,pw114,![pw226,pw227,pw228,pw229]⟩

private def gap28Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw85.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw85 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1110001 : Fin 3 → ℚ := ![(-450109/1048576:ℚ), (4878995/8388608:ℚ), (-984427/2097152:ℚ)]

private def mixed_1110001 : ℚ := (26177/16384:ℚ)

private def form_1110001 : CornerBilinear := cornerBilinearOf 1 shift_1110001 mixed_1110001

private theorem check_1110001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110001) (cross:=mixed_1110001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110001) (ps:=profiles) box_1110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt46 pt47 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw14,pw63,pw124,pw64] (by decide +kernel) (gx:=gap28Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_111000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111000 :=
  adaptiveCornerCheck_split box_111000 false check_1110000 check_1110001

private def box_111001 : RayRectangle := box_11100.half false true

private def pw230 := cornerPower qLo qHi (28011069/33554432:ℚ) (7511158224365,7511158224382) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (30709187/33554432:ℚ) (8689767373726,8689767373737) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (13931971/33554432:ℚ) (2482908110452,2482908110478) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (22320579/33554432:ℚ) (5240723038806,5240723038832) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw12,pw114,![pw230,pw231,pw232,pw233]⟩

private def shift_111001 : Fin 3 → ℚ := ![(2136933/4194304:ℚ), (5820621/16777216:ℚ), (-29257/262144:ℚ)]

private def mixed_111001 : ℚ := (87293/524288:ℚ)

private def form_111001 : CornerBilinear := cornerBilinearOf 1 shift_111001 mixed_111001

private theorem check_111001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111001) (cross:=mixed_111001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111001) (ps:=profiles) box_111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt48 pt20 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw94,pw86,pw41,pw14] (by decide +kernel) (gx:=gap5Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_11100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100 :=
  adaptiveCornerCheck_split box_11100 false check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half true true

private def box_111010 : RayRectangle := box_11101.half false false

private def box_1110100 : RayRectangle := box_111010.half false false

private def box_11101000 : RayRectangle := box_1110100.half true false

private def box_111010000 : RayRectangle := box_11101000.half false false

private def box_1110100000 : RayRectangle := box_111010000.half false false

private def pw234 := cornerPower qLo qHi (25993111/33554432:ℚ) (6671767822912,6671767822933) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (32727145/33554432:ℚ) (9612053947397,9612053947403) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (221289/33554432:ℚ) (3495662730,3495662734) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (8609897/33554432:ℚ) (1157924744824,1157924744844) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw148,pw114,![pw234,pw235,pw236,pw237]⟩

private def pw238 := cornerPower qLo qHi (28757485/33554432:ℚ) (7830853762413,7830853762429) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (34157075/33554432:ℚ) (10286153455849,10286153455854) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (1651219/33554432:ℚ) (84519298198,84519298204) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (5845523/33554432:ℚ) (626801357296,626801357311) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw148,pw185,![pw238,pw239,pw240,pw241]⟩

private def pw242 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def gap29Cap : ℚ := 4*(pw242.cert.values.hi)

private theorem gap29 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_uniform pw242 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1110100000 : Fin 3 → ℚ := ![(-1829009/524288:ℚ), (4861823/8388608:ℚ), (-237813/524288:ℚ)]

private def mixed_1110100000 : ℚ := (142015/32768:ℚ)

private def form_1110100000 : CornerBilinear := cornerBilinearOf 1 shift_1110100000 mixed_1110100000

private theorem check_1110100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110100000) (cross:=mixed_1110100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110100000) (ps:=profiles) box_1110100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt40 pt50 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw183,pw135,pw149,pw161] (by decide +kernel) (gx:=gap29Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private def box_1110100001 : RayRectangle := box_111010000.half false true

private def pw243 := cornerPower qLo qHi (29082103/33554432:ℚ) (7971419367808,7971419367824) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (33832457/33554432:ℚ) (10131644573543,10131644573547) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (2375177/33554432:ℚ) (150386092416,150386092423) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (6569481/33554432:ℚ) (754222894079,754222894095) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw74,pw185,![pw243,pw244,pw245,pw246]⟩

private def pw247 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap30Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw247.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw247 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1110100001 : Fin 3 → ℚ := ![(618013/131072:ℚ), (5422585/16777216:ℚ), (-85649/524288:ℚ)]

private def mixed_1110100001 : ℚ := (-162313/32768:ℚ)

private def form_1110100001 : CornerBilinear := cornerBilinearOf 1 shift_1110100001 mixed_1110100001

private theorem check_1110100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110100001) (cross:=mixed_1110100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110100001) (ps:=profiles) box_1110100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt51 pt45 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw183,pw135,pw175,pw104] (by decide +kernel) (gx:=gap30Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private theorem check_111010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111010000 :=
  adaptiveCornerCheck_split box_111010000 false check_1110100000 check_1110100001

private def box_111010001 : RayRectangle := box_11101000.half false true

private def pw248 := cornerPower qLo qHi (29655893/33554432:ℚ) (8222130733192,8222130733206) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (33258667/33554432:ℚ) (9860654349145,9860654349149) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (3898539/33554432:ℚ) (329838208334,329838208345) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (8092843/33554432:ℚ) (1049662908102,1049662908121) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw30,pw185,![pw248,pw249,pw250,pw251]⟩

private def shift_111010001 : Fin 3 → ℚ := ![(4491491/1048576:ℚ), (2937599/8388608:ℚ), (-418033/2097152:ℚ)]

private def mixed_111010001 : ℚ := (-573815/131072:ℚ)

private def form_111010001 : CornerBilinear := cornerBilinearOf 1 shift_111010001 mixed_111010001

private theorem check_111010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010001) (cross:=mixed_111010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010001) (ps:=profiles) box_111010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt52 pt46 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw42,pw135,pw85,pw31] (by decide +kernel) (gx:=gap27Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private theorem check_11101000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101000 :=
  adaptiveCornerCheck_split box_11101000 false check_111010000 check_111010001

private def box_11101001 : RayRectangle := box_1110100.half true true

private def box_111010010 : RayRectangle := box_11101001.half false false

private def pw252 := cornerPower qLo qHi (31520275/33554432:ℚ) (9056337250063,9056337250072) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (35588589/33554432:ℚ) (10977742339786,10977742339796) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (4131309/33554432:ℚ) (361592575720,361592575731) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw74,pw0,![pw252,pw253,pw254,pw254]⟩

private def shift_111010010 : Fin 3 → ℚ := ![(-198267/524288:ℚ), (6207427/16777216:ℚ), (-448935/2097152:ℚ)]

private def mixed_111010010 : ℚ := (107915/131072:ℚ)

private def form_111010010 : CornerBilinear := cornerBilinearOf 1 shift_111010010 mixed_111010010

private theorem check_111010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010010) (cross:=mixed_111010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010010) (ps:=profiles) box_111010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt41 pt52 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw54,pw85,pw124] (by decide +kernel) (gx:=gap26Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_111010011 : RayRectangle := box_11101001.half false true

private def pw255 := cornerPower qLo qHi (32038011/33554432:ℚ) (9293238129325,9293238129332) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (35070853/33554432:ℚ) (10725699702158,10725699702166) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (5710725/33554432:ℚ) (604047217043,604047217058) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw30,pw0,![pw255,pw256,pw257,pw257]⟩

private def shift_111010011 : Fin 3 → ℚ := ![(10301/131072:ℚ), (5728485/16777216:ℚ), (-198537/1048576:ℚ)]

private def mixed_111010011 : ℚ := (28027/65536:ℚ)

private def form_111010011 : CornerBilinear := cornerBilinearOf 1 shift_111010011 mixed_111010011

private theorem check_111010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010011) (cross:=mixed_111010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010011) (ps:=profiles) box_111010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt52 pt54 pt53 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw53,pw150,pw51] (by decide +kernel) (gx:=gap27Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_11101001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101001 :=
  adaptiveCornerCheck_split box_11101001 false check_111010010 check_111010011

private theorem check_1110100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110100 :=
  adaptiveCornerCheck_split box_1110100 true check_11101000 check_11101001

private def box_1110101 : RayRectangle := box_111010.half false true

private def box_11101010 : RayRectangle := box_1110101.half true false

private def pw258 := cornerPower qLo qHi (29758001/33554432:ℚ) (8267045490470,8267045490483) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (33156559/33554432:ℚ) (9812715308210,9812715308215) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (7990735/33554432:ℚ) (1028749777316,1028749777335) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (12185039/33554432:ℚ) (2007883877045,2007883877069) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw17,pw185,![pw258,pw259,pw260,pw261]⟩

private def shift_11101010 : Fin 3 → ℚ := ![(-340423/1048576:ℚ), (7769513/8388608:ℚ), (-1947933/2097152:ℚ)]

private def mixed_11101010 : ℚ := (191135/131072:ℚ)

private def form_11101010 : CornerBilinear := cornerBilinearOf 1 shift_11101010 mixed_11101010

private theorem check_11101010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101010) (cross:=mixed_11101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101010) (ps:=profiles) box_11101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt53 pt48 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw42,pw63,pw51,pw55] (by decide +kernel) (gx:=gap28Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private def box_11101011 : RayRectangle := box_1110101.half true true

private def box_111010110 : RayRectangle := box_11101011.half true false

private def pw262 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (30853531/33554432:ℚ) (8754594058860,8754594058871) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (34158181/33554432:ℚ) (10286681354506,10286681354511) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (4798053/33554432:ℚ) (458359446985,458359446998) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (6895205/33554432:ℚ) (814346953279,814346953296) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw30,pw262,![pw263,pw264,pw265,pw266]⟩

private def pw267 := cornerPower qLo qHi (31584557/33554432:ℚ) (9085627957411,9085627957420) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (33427155/33554432:ℚ) (9939946725653,9939946725656) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (8261331/33554432:ℚ) (1084509933166,1084509933185) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (10358483/33554432:ℚ) (1552208199687,1552208199710) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw17,pw262,![pw267,pw268,pw269,pw270]⟩

private def gap31Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw183.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw183 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111010110 : Fin 3 → ℚ := ![(1349987/262144:ℚ), (-4814489/16777216:ℚ), (29991/65536:ℚ)]

private def mixed_111010110 : ℚ := (-314459/65536:ℚ)

private def form_111010110 : CornerBilinear := cornerBilinearOf 1 shift_111010110 mixed_111010110

private theorem check_111010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010110) (cross:=mixed_111010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010110) (ps:=profiles) box_111010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt53 pt57 pt56 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw135,pw51,pw31] (by decide +kernel) (gx:=gap28Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private def box_111010111 : RayRectangle := box_11101011.half true true

private def pw271 := cornerPower qLo qHi (8237929/8388608:ℚ) (9716803135983,9716803135988) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (8539287/8388608:ℚ) (10286188298762,10286188298767) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (2247831/8388608:ℚ) (1240276029087,1240276029108) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw17,pw0,![pw271,pw272,pw273,pw273]⟩

private def gap32Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (1:ℚ) pw32.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111010111 : Fin 3 → ℚ := ![(4106311/2097152:ℚ), (840863/8388608:ℚ), (46775/1048576:ℚ)]

private def mixed_111010111 : ℚ := (-182679/131072:ℚ)

private def form_111010111 : CornerBilinear := cornerBilinearOf 1 shift_111010111 mixed_111010111

private theorem check_111010111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010111) (cross:=mixed_111010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010111) (ps:=profiles) box_111010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt57 pt55 pt58 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw53,pw161,pw104] (by decide +kernel) (gx:=gap28Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private theorem check_11101011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101011 :=
  adaptiveCornerCheck_split box_11101011 true check_111010110 check_111010111

private theorem check_1110101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110101 :=
  adaptiveCornerCheck_split box_1110101 true check_11101010 check_11101011

private theorem check_111010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111010 :=
  adaptiveCornerCheck_split box_111010 false check_1110100 check_1110101

private def box_111011 : RayRectangle := box_11101.half false true

private def box_1110110 : RayRectangle := box_111011.half true false

private def box_11101100 : RayRectangle := box_1110110.half false false

private def pw274 := cornerPower qLo qHi (27285679/33554432:ℚ) (7205205855756,7205205855775) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (31434577/33554432:ℚ) (9017342454593,9017342454602) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (10463057/33554432:ℚ) (1577118285198,1577118285221) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (18851665/33554432:ℚ) (4009822123953,4009822123980) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw65,pw114,![pw274,pw275,pw276,pw277]⟩

private def pw278 := cornerPower qLo qHi (29883429/33554432:ℚ) (8322341630290,8322341630304) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (33031131/33554432:ℚ) (9753945780404,9753945780409) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (12059611/33554432:ℚ) (1975224057088,1975224057113) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (16253915/33554432:ℚ) (3170053789267,3170053789295) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw65,pw185,![pw278,pw279,pw280,pw281]⟩

private def shift_11101100 : Fin 3 → ℚ := ![(-2807841/2097152:ℚ), (2474127/2097152:ℚ), (-2548983/2097152:ℚ)]

private def mixed_11101100 : ℚ := (682795/262144:ℚ)

private def form_11101100 : CornerBilinear := cornerBilinearOf 1 shift_11101100 mixed_11101100

private theorem check_11101100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101100) (cross:=mixed_11101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101100) (ps:=profiles) box_11101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt56 pt60 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw42,pw63,pw31,pw13] (by decide +kernel) (gx:=gap8Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private def box_11101101 : RayRectangle := box_1110110.half false true

private def pw282 := cornerPower qLo qHi (3769363/4194304:ℚ) (8442489176981,8442489176994) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (4094957/4194304:ℚ) (9627192471861,9627192471866) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (1997805/4194304:ℚ) (3086546233676,3086546233704) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (2522093/4194304:ℚ) (4465639628354,4465639628381) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw12,pw185,![pw282,pw283,pw284,pw285]⟩

private def shift_11101101 : Fin 3 → ℚ := ![(-84483/131072:ℚ), (15424677/16777216:ℚ), (-1862343/2097152:ℚ)]

private def mixed_11101101 : ℚ := (453915/262144:ℚ)

private def form_11101101 : CornerBilinear := cornerBilinearOf 1 shift_11101101 mixed_11101101

private theorem check_11101101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101101) (cross:=mixed_11101101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101101) (ps:=profiles) box_11101101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt60 pt61 pt49 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw42,pw63,pw29,pw44] (by decide +kernel) (gx:=gap10Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private theorem check_1110110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110110 :=
  adaptiveCornerCheck_split box_1110110 false check_11101100 check_11101101

private def box_1110111 : RayRectangle := box_111011.half true true

private def box_11101110 : RayRectangle := box_1110111.half false false

private def pw286 := cornerPower qLo qHi (33440807/33554432:ℚ) (9946381773556,9946381773559) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (33668057/33554432:ℚ) (10053724541619,10053724541622) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (12696537/33554432:ℚ) (2143104863569,2143104863594) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw65,pw0,![pw286,pw287,pw288,pw288]⟩

private def shift_11101110 : Fin 3 → ℚ := ![(4517365/2097152:ℚ), (2267397/8388608:ℚ), (-369237/2097152:ℚ)]

private def mixed_11101110 : ℚ := (-363663/262144:ℚ)

private def form_11101110 : CornerBilinear := cornerBilinearOf 1 shift_11101110 mixed_11101110

private theorem check_11101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101110) (cross:=mixed_11101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101110) (ps:=profiles) box_11101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt56 pt59 pt61 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw135,pw75,pw29] (by decide +kernel) (gx:=gap8Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_11101111 : RayRectangle := box_1110111.half false true

private def pw289 := cornerPower qLo qHi (16732163/16777216:ℚ) (9957471364753,9957471364757) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (16822269/16777216:ℚ) (10042595493463,10042595493466) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (8433661/16777216:ℚ) (3361752590256,3361752590284) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw289,pw290,pw291,pw291]⟩

private def shift_11101111 : Fin 3 → ℚ := ![(89985/2097152:ℚ), (8908467/8388608:ℚ), (-1102047/1048576:ℚ)]

private def mixed_11101111 : ℚ := (61989/65536:ℚ)

private def form_11101111 : CornerBilinear := cornerBilinearOf 1 shift_11101111 mixed_11101111

private theorem check_11101111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101111) (cross:=mixed_11101111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101111) (ps:=profiles) box_11101111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt61 pt63 pt62 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw135,pw52,pw64] (by decide +kernel) (gx:=gap10Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_1110111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110111 :=
  adaptiveCornerCheck_split box_1110111 false check_11101110 check_11101111

private theorem check_111011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111011 :=
  adaptiveCornerCheck_split box_111011 true check_1110110 check_1110111

private theorem check_11101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101 :=
  adaptiveCornerCheck_split box_11101 false check_111010 check_111011

private theorem check_1110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110 :=
  adaptiveCornerCheck_split box_1110 true check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def pw292 := cornerPower qLo qHi (15302889/16777216:ℚ) (8643434523386,8643434523398) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (14057239/16777216:ℚ) (7555155217676,7555155217693) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (18251543/16777216:ℚ) (11428189599950,11428189599964) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw0,pw114,![pw292,pw293,pw293,pw294]⟩

private def shift_11110 : Fin 3 → ℚ := ![(5222915/8388608:ℚ), (1217893/4194304:ℚ), (-77317/1048576:ℚ)]

private def mixed_11110 : ℚ := (23791/262144:ℚ)

private def form_11110 : CornerBilinear := cornerBilinearOf 1 shift_11110 mixed_11110

private theorem check_11110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11110) (cross:=mixed_11110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11110) (ps:=profiles) box_11110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt49 pt21 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw32,pw32,pw94,pw33] (by decide +kernel) (gx:=gap14Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half true false

private def pw295 := cornerPower qLo qHi (16328435/16777216:ℚ) (9579360930311,9579360930316) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (15128845/16777216:ℚ) (8488145199157,8488145199170) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (17225997/16777216:ℚ) (10427273312474,10427273312480) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw0,pw185,![pw295,pw296,pw296,pw297]⟩

private def shift_111110 : Fin 3 → ℚ := ![(5237441/8388608:ℚ), (1195081/4194304:ℚ), (-69713/1048576:ℚ)]

private def mixed_111110 : ℚ := (92743/1048576:ℚ)

private def form_111110 : CornerBilinear := cornerBilinearOf 1 shift_111110 mixed_111110

private theorem check_111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111110) (cross:=mixed_111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111110) (ps:=profiles) box_111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt62 pt65 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw63,pw42,pw54] (by decide +kernel) (gx:=gap14Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private def box_111111 : RayRectangle := box_11111.half true true

private def box_1111110 : RayRectangle := box_111111.half false false

private def box_11111100 : RayRectangle := box_1111110.half true false

private def pw298 := cornerPower qLo qHi (31597891/33554432:ℚ) (9091708092383,9091708092392) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (33413821/33554432:ℚ) (9933663055075,9933663055078) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (16636605/33554432:ℚ) (3289163068692,3289163068720) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (18733757/33554432:ℚ) (3970144854801,3970144854829) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw12,pw262,![pw298,pw299,pw300,pw301]⟩

private def pw302 := cornerPower qLo qHi (31430505/33554432:ℚ) (9015491135635,9015491135644) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (31484055/33554432:ℚ) (9039848641181,9039848641190) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (23095447/33554432:ℚ) (5531995332589,5531995332614) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (27289751/33554432:ℚ) (7206910200101,7206910200120) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw114,pw185,![pw302,pw303,pw304,pw305]⟩

private def pw306 := cornerPower qLo qHi (32494503/33554432:ℚ) (9503982637852,9503982637858) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (32517209/33554432:ℚ) (9514510594839,9514510594845) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (24128601/33554432:ℚ) (5929324747111,5929324747134) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (26225753/33554432:ℚ) (6766658548175,6766658548195) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw114,pw262,![pw306,pw307,pw308,pw309]⟩

private def shift_11111100 : Fin 3 → ℚ := ![(-2387143/4194304:ℚ), (1249189/1048576:ℚ), (-1152389/1048576:ℚ)]

private def mixed_11111100 : ℚ := (378989/262144:ℚ)

private def form_11111100 : CornerBilinear := cornerBilinearOf 1 shift_11111100 mixed_11111100

private theorem check_11111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111100) (cross:=mixed_11111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111100) (ps:=profiles) box_11111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt62 pt67 pt68 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw63,pw159,pw94] (by decide +kernel) (gx:=gap15Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private def box_11111101 : RayRectangle := box_1111110.half true true

private def box_111111010 : RayRectangle := box_11111101.half false false

private def pw310 := cornerPower qLo qHi (32057931/33554432:ℚ) (9302397988759,9302397988766) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (32953781/33554432:ℚ) (9717768280562,9717768280566) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (20370869/33554432:ℚ) (4533928798234,4533928798261) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (22468021/33554432:ℚ) (5295697813009,5295697813035) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw125,pw262,![pw310,pw311,pw312,pw313]⟩

private def pw314 := cornerPower qLo qHi (16743593/16777216:ℚ) (9968254596922,9968254596925) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (16810839/16777216:ℚ) (10031782640551,10031782640554) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (10519383/16777216:ℚ) (4771788007109,4771788007136) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw125,pw0,![pw314,pw315,pw316,pw316]⟩

private def shift_111111010 : Fin 3 → ℚ := ![(-1230147/524288:ℚ), (20623405/8388608:ℚ), (-2566579/1048576:ℚ)]

private def mixed_111111010 : ℚ := (109295/32768:ℚ)

private def form_111111010 : CornerBilinear := cornerBilinearOf 1 shift_111111010 mixed_111111010

private theorem check_111111010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111111010) (cross:=mixed_111111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111111010) (ps:=profiles) box_111111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt67 pt64 pt70 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw135,pw134,pw44] (by decide +kernel) (gx:=gap16Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private def box_111111011 : RayRectangle := box_11111101.half false true

private def pw317 := cornerPower qLo qHi (33732999/33554432:ℚ) (10084478318423,10084478318426) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (33375865/33554432:ℚ) (9915784254679,9915784254683) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (24987257/33554432:ℚ) (6267223432428,6267223432451) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw114,pw0,![pw317,pw318,pw319,pw319]⟩

private def shift_111111011 : Fin 3 → ℚ := ![(-1200805/2097152:ℚ), (22647895/16777216:ℚ), (-667237/524288:ℚ)]

private def mixed_111111011 : ℚ := (190759/131072:ℚ)

private def form_111111011 : CornerBilinear := cornerBilinearOf 1 shift_111111011 mixed_111111011

private theorem check_111111011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111111011) (cross:=mixed_111111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111111011) (ps:=profiles) box_111111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt70 pt71 pt69 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw135,pw135,pw159,pw14] (by decide +kernel) (gx:=gap17Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private theorem check_11111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11111101 :=
  adaptiveCornerCheck_split box_11111101 false check_111111010 check_111111011

private theorem check_1111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1111110 :=
  adaptiveCornerCheck_split box_1111110 true check_11111100 check_11111101

private def box_1111111 : RayRectangle := box_111111.half false true

private def pw320 := cornerPower qLo qHi (8675343/8388608:ℚ) (10547154512249,10547154512256) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (8101873/8388608:ℚ) (9463678605749,9463678605756) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw320,pw321,pw321,pw321]⟩

private def shift_1111111 : Fin 3 → ℚ := ![(1161995/4194304:ℚ), (1320137/2097152:ℚ), (-489659/1048576:ℚ)]

private def mixed_1111111 : ℚ := (32249/65536:ℚ)

private def form_1111111 : CornerBilinear := cornerBilinearOf 1 shift_1111111 mixed_1111111

private theorem check_1111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111111) (cross:=mixed_1111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111111) (ps:=profiles) box_1111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt68 pt72 pt66 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw53,pw63,pw86,pw135] (by decide +kernel) (gx:=gap22Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111111 :=
  adaptiveCornerCheck_split box_111111 false check_1111110 check_1111111

private theorem check_11111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11111 :=
  adaptiveCornerCheck_split box_11111 true check_111110 check_111111

private theorem check_1111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1111 :=
  adaptiveCornerCheck_split box_1111 true check_11110 check_11111

private theorem check_111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111 :=
  adaptiveCornerCheck_split box_111 false check_1110 check_1111

private theorem check_11 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11 :=
  adaptiveCornerCheck_split box_11 false check_110 check_111

private theorem check_1 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_split box_1 true check_10 check_11

private theorem check_root : AdaptiveCornerCheck 1 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root true check_0 check_1

def weights : Fin 11 → Fin 4 → ℚ := ![![(47/100:ℚ), (61/160:ℚ), (19/160:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (321/800:ℚ), (79/800:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (321/800:ℚ), (19/160:ℚ), (1/100:ℚ)], ![(389/800:ℚ), (73/200:ℚ), (19/160:ℚ), (3/100:ℚ)], ![(389/800:ℚ), (321/800:ℚ), (33/400:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (73/200:ℚ), (23/200:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (73/200:ℚ), (19/160:ℚ), (21/800:ℚ)], ![(49/100:ℚ), (61/160:ℚ), (19/160:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (159/400:ℚ), (33/400:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (321/800:ℚ), (33/400:ℚ), (21/800:ℚ)], ![(49/100:ℚ), (321/800:ℚ), (79/800:ℚ), (1/100:ℚ)]]

def coeffs : Fin 11 → Fin 3 → ℚ := ![![(146656837/1000000000:ℚ), (40140753/100000000:ℚ), (451935633/1000000000:ℚ)], ![(127083169/1000000000:ℚ), (209719733/500000000:ℚ), (90695473/200000000:ℚ)], ![(127831359/1000000000:ℚ), (403701079/1000000000:ℚ), (234233781/500000000:ℚ)], ![(29559011/200000000:ℚ), (390854663/1000000000:ℚ), (230675141/500000000:ℚ)], ![(111336093/1000000000:ℚ), (427437439/1000000000:ℚ), (115306617/250000000:ℚ)], ![(4483857/31250000:ℚ), (391279429/1000000000:ℚ), (465237147/1000000000:ℚ)], ![(143663039/1000000000:ℚ), (193771719/500000000:ℚ), (468793523/1000000000:ℚ)], ![(1997337/15625000:ℚ), (387638067/1000000000:ℚ), (96906473/200000000:ℚ)], ![(27776581/250000000:ℚ), (423619329/1000000000:ℚ), (465274347/1000000000:ℚ)], ![(53772173/500000000:ℚ), (423710177/1000000000:ℚ), (468745477/1000000000:ℚ)], ![(54022101/500000000:ℚ), (203586687/500000000:ℚ), (60597803/125000000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 11, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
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


end HlawkaSeamThinStrip111100Chart1
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaSeamThinStrip011Chart2

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(19/50:ℚ), (59/200:ℚ), (59/200:ℚ), (3/100:ℚ)],![(314103327/1000000000:ℚ), (38695839/125000000:ℚ), (376329961/1000000000:ℚ)]⟩,
  ⟨![(19/50:ℚ), (61/200:ℚ), (61/200:ℚ), (1/100:ℚ)],![(62324121/200000000:ℚ), (309353847/1000000000:ℚ), (94756387/250000000:ℚ)]⟩,
  ⟨![(19/50:ℚ), (19/50:ℚ), (21/100:ℚ), (3/100:ℚ)],![(232671309/1000000000:ℚ), (77480999/200000000:ℚ), (23745231/62500000:ℚ)]⟩,
  ⟨![(19/50:ℚ), (19/50:ℚ), (23/100:ℚ), (1/100:ℚ)],![(118511039/500000000:ℚ), (47721421/125000000:ℚ), (190603277/500000000:ℚ)]⟩,
  ⟨![(309/800:ℚ), (309/800:ℚ), (79/400:ℚ), (3/100:ℚ)],![(3449207/15625000:ℚ), (49174327/125000000:ℚ), (48232017/125000000:ℚ)]⟩,
  ⟨![(317/800:ℚ), (317/800:ℚ), (79/400:ℚ), (1/100:ℚ)],![(205458353/1000000000:ℚ), (198839289/500000000:ℚ), (396863069/1000000000:ℚ)]⟩,
  ⟨![(11/25:ℚ), (53/200:ℚ), (53/200:ℚ), (3/100:ℚ)],![(288625631/1000000000:ℚ), (70726397/250000000:ℚ), (428468781/1000000000:ℚ)]⟩,
  ⟨![(11/25:ℚ), (11/40:ℚ), (11/40:ℚ), (1/100:ℚ)],![(281464849/1000000000:ℚ), (282196833/1000000000:ℚ), (218169159/500000000:ℚ)]⟩,
  ⟨![(11/25:ℚ), (133/400:ℚ), (79/400:ℚ), (3/100:ℚ)],![(111195039/500000000:ℚ), (69365723/200000000:ℚ), (430781307/1000000000:ℚ)]⟩,
  ⟨![(11/25:ℚ), (141/400:ℚ), (79/400:ℚ), (1/100:ℚ)],![(102830287/500000000:ℚ), (356727639/1000000000:ℚ), (437611787/1000000000:ℚ)]⟩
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

private def box_0 : RayRectangle := box_root.half false false

private def box_00 : RayRectangle := box_0.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (87871/16777216:ℚ) (2426049861,2426049864) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (33466561/16777216:ℚ) (29875576322498,29875576322721) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw1,pw2]⟩

private def pw3 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (9664727/33554432:ℚ) (1390695963687,1390695963709) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (23889705/33554432:ℚ) (5836547868115,5836547868139) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (43219159/33554432:ℚ) (14935826282097,14935826282141) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw4,pw6]⟩

private def pw7 := cornerPower qLo qHi (681553/4194304:ℚ) (561320060921,561320060935) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (3512751/4194304:ℚ) (7549844631454,7549844631471) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (4875857/4194304:ℚ) (12695282540666,12695282540690) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw7,pw8,pw9]⟩

private def pw10 := cornerPower qLo qHi (2729315/4194304:ℚ) (5060997271042,5060997271069) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (1464989/4194304:ℚ) (1887768123457,1887768123481) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw11,pw10]⟩

private def pw12 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def gap0Cap : ℚ := 4*(pw12.cert.values.hi)

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_uniform pw12 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw13 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def pw14 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def pw15 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def shift_00 : Fin 3 → ℚ := ![(4607423/16777216:ℚ), (24695/1048576:ℚ), (-632163/2097152:ℚ)]

private def mixed_00 : ℚ := (-6541627/16777216:ℚ)

private def form_00 : CornerBilinear := cornerBilinearOf 2 shift_00 mixed_00

private theorem check_00 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00) (cross:=mixed_00)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00) (ps:=profiles) box_00 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw13,pw14,pw15,pw16] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_01 : RayRectangle := box_0.half true true

private def box_010 : RayRectangle := box_01.half true false

private def box_0100 : RayRectangle := box_010.half false false

private def pw17 := cornerPower qLo qHi (3803215/8388608:ℚ) (2854325720514,2854325720541) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (8779697/8388608:ℚ) (10748944435893,10748944435901) (by decide +kernel)

private def pw19 := cornerPower qLo qHi (7997519/8388608:ℚ) (9271209721359,9271209721367) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw17,pw18,pw17,pw19]⟩

private def pw20 := cornerPower qLo qHi (16173201/33554432:ℚ) (3145139709956,3145139709984) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (17381231/33554432:ℚ) (3525532938558,3525532938586) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (604015/33554432:ℚ) (17167714775,17167714779) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (32950417/33554432:ℚ) (9716196024422,9716196024426) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw12,pw3,![pw20,pw21,pw22,pw23]⟩

private def pw24 := cornerPower qLo qHi (20256195/33554432:ℚ) (4493542607467,4493542607494) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (30075453/33554432:ℚ) (8407260527453,8407260527466) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (3478979/33554432:ℚ) (275374959801,275374959811) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw24,pw25,pw26,pw24]⟩

private def pw27 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw28 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap1Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw28.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw28 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap2Cap : ℚ := 4*(pw27.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw27 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw29 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def pw30 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def pw31 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def pw32 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (by decide +kernel)

private def shift_0100 : Fin 3 → ℚ := ![(940067/4194304:ℚ), (5770753/8388608:ℚ), (-5904459/16777216:ℚ)]

private def mixed_0100 : ℚ := (1465139/4194304:ℚ)

private def form_0100 : CornerBilinear := cornerBilinearOf 2 shift_0100 mixed_0100

private theorem check_0100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0100) (cross:=mixed_0100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0100) (ps:=profiles) box_0100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw30,pw31,pw32] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_0101 : RayRectangle := box_010.half false true

private def box_01010 : RayRectangle := box_0101.half true false

private def pw33 := cornerPower qLo qHi (17814057/33554432:ℚ) (3665690814170,3665690814198) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (24128983/33554432:ℚ) (5929473531532,5929473531556) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (1036841/33554432:ℚ) (40424701740,40424701745) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (26202665/33554432:ℚ) (6757219249082,6757219249103) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw12,pw27,![pw33,pw34,pw35,pw36]⟩

private def pw37 := cornerPower qLo qHi (3175043/4194304:ℚ) (6432232280829,6432232280851) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (2067837/4194304:ℚ) (3259784627846,3259784627874) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (1019261/4194304:ℚ) (1062281113328,1062281113347) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (2126467/4194304:ℚ) (3407485917771,3407485917799) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw3,pw27,![pw37,pw38,pw39,pw40]⟩

private def gap3Cap : ℚ := 4*(pw27.cert.values.hi)

private theorem gap3 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_uniform pw27 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw41 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def gap4Cap : ℚ := 4*(pw41.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw41 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw42 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def pw43 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def pw44 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def pw45 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def shift_01010 : Fin 3 → ℚ := ![(2727289/8388608:ℚ), (2455/16384:ℚ), (-632163/2097152:ℚ)]

private def mixed_01010 : ℚ := (-240621/262144:ℚ)

private def form_01010 : CornerBilinear := cornerBilinearOf 2 shift_01010 mixed_01010

private theorem check_01010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01010) (cross:=mixed_01010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01010) (ps:=profiles) box_01010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt7 pt3 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw42,pw43,pw44,pw45] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_01011 : RayRectangle := box_0101.half true true

private def pw46 := cornerPower qLo qHi (14319379/16777216:ℚ) (7779673600169,7779673600185) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (10846445/16777216:ℚ) (5009064530803,5009064530830) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (2457837/16777216:ℚ) (476295933736,476295933749) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (5930771/16777216:ℚ) (1924053222153,1924053222177) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw3,pw12,![pw46,pw47,pw48,pw49]⟩

private def pw50 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap5Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw50.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw50 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw51 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw52 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def shift_01011 : Fin 3 → ℚ := ![(1598597/8388608:ℚ), (477945/2097152:ℚ), (-2692357/8388608:ℚ)]

private def mixed_01011 : ℚ := (-199069/524288:ℚ)

private def form_01011 : CornerBilinear := cornerBilinearOf 2 shift_01011 mixed_01011

private theorem check_01011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01011) (cross:=mixed_01011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01011) (ps:=profiles) box_01011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt6 pt8 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw51,pw52,pw50,pw42] (by decide +kernel) (gx:=gap3Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_0101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101 :=
  adaptiveCornerCheck_split box_0101 true check_01010 check_01011

private theorem check_010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_split box_010 false check_0100 check_0101

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def pw53 := cornerPower qLo qHi (21972439/33554432:ℚ) (5111759005708,5111759005734) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (45136425/33554432:ℚ) (15999526805374,15999526805428) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw53,pw54,pw53,pw53]⟩

private def pw55 := cornerPower qLo qHi (13184083/16777216:ℚ) (6824990113140,6824990113161) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (20370349/16777216:ℚ) (13601236087112,13601236087143) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (4795475/16777216:ℚ) (1373907505019,1373907505040) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw55,pw56,pw57,pw57]⟩

private def gap6Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw28.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw28 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw58 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw59 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (by decide +kernel)

private def pw60 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def shift_0110 : Fin 3 → ℚ := ![(2697665/8388608:ℚ), (2924245/8388608:ℚ), (-3057951/16777216:ℚ)]

private def mixed_0110 : ℚ := (80951/524288:ℚ)

private def form_0110 : CornerBilinear := cornerBilinearOf 2 shift_0110 mixed_0110

private theorem check_0110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110) (cross:=mixed_0110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110) (ps:=profiles) box_0110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt10 pt6 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw58,pw59,pw13,pw60] (by decide +kernel) (gx:=gap1Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_0111 : RayRectangle := box_011.half false true

private def box_01110 : RayRectangle := box_0111.half false false

private def pw61 := cornerPower qLo qHi (12398107/16777216:ℚ) (6191447127116,6191447127139) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (12767717/16777216:ℚ) (6486537160660,6486537160682) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (184805/16777216:ℚ) (7881949179,7881949182) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (8203803/16777216:ℚ) (3217694028963,3217694028990) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw27,pw12,![pw61,pw62,pw63,pw64]⟩

private def pw65 := cornerPower qLo qHi (14603599/16777216:ℚ) (8025833850742,8025833850757) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (18950833/16777216:ℚ) (12129917401613,12129917401632) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (2020687/16777216:ℚ) (349196132679,349196132690) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw27,pw0,![pw65,pw66,pw67,pw67]⟩

private def gap7Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw50.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw50 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw68 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (by decide +kernel)

private def pw69 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def shift_01110 : Fin 3 → ℚ := ![(-1023351/2097152:ℚ), (5678611/8388608:ℚ), (-2462255/4194304:ℚ)]

private def mixed_01110 : ℚ := (1700987/2097152:ℚ)

private def form_01110 : CornerBilinear := cornerBilinearOf 2 shift_01110 mixed_01110

private theorem check_01110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01110) (cross:=mixed_01110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01110) (ps:=profiles) box_01110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt11 pt12 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw51,pw68,pw69,pw29] (by decide +kernel) (gx:=gap7Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_01111 : RayRectangle := box_0111.half false true

private def box_011110 : RayRectangle := box_01111.half true false

private def pw70 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (6688601/8388608:ℚ) (6984118992010,6984118992030) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (7991463/8388608:ℚ) (9260084983766,9260084983774) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (397145/8388608:ℚ) (79494211717,79494211723) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (2494297/8388608:ℚ) (1462628733834,1462628733855) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw27,pw70,![pw71,pw72,pw73,pw74]⟩

private def pw75 := cornerPower qLo qHi (31634443/33554432:ℚ) (9108383037509,9108383037518) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (27085813/33554432:ℚ) (7121734559359,7121734559378) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (1919989/33554432:ℚ) (107339981624,107339981631) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (6468619/33554432:ℚ) (735952141227,735952141243) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw3,pw70,![pw75,pw76,pw77,pw78]⟩

private def gap8Cap : ℚ := 4*(pw41.cert.values.hi)

private theorem gap8 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_uniform pw41 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap9Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw28.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw28 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw79 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def shift_011110 : Fin 3 → ℚ := ![(1213375/2097152:ℚ), (1198619/4194304:ℚ), (-1467543/4194304:ℚ)]

private def mixed_011110 : ℚ := (-1037495/1048576:ℚ)

private def form_011110 : CornerBilinear := cornerBilinearOf 2 shift_011110 mixed_011110

private theorem check_011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011110) (cross:=mixed_011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011110) (ps:=profiles) box_011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt14 pt9 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw60,pw60,pw79,pw28] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_011111 : RayRectangle := box_01111.half true true

private def box_0111110 : RayRectangle := box_011111.half false false

private def pw80 := cornerPower qLo qHi (7330035/8388608:ℚ) (8075079218389,8075079218404) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (7350029/8388608:ℚ) (8110017829122,8110017829137) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (9997/8388608:ℚ) (232195933,232195936) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (2087155/8388608:ℚ) (1102727909107,1102727909126) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw41,pw70,![pw80,pw81,pw82,pw83]⟩

private def pw84 := cornerPower qLo qHi (15496543/16777216:ℚ) (8817438857258,8817438857268) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (18057889/16777216:ℚ) (11236600199996,11236600200008) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (816479/16777216:ℚ) (83042621060,83042621066) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw41,pw0,![pw84,pw85,pw86,pw86]⟩

private def pw87 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw88 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap10Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw88.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw88 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap11Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw43.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw89 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw90 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private def shift_0111110 : Fin 3 → ℚ := ![(-43877/32768:ℚ), (1650603/2097152:ℚ), (-6214683/8388608:ℚ)]

private def mixed_0111110 : ℚ := (97481/65536:ℚ)

private def form_0111110 : CornerBilinear := cornerBilinearOf 2 shift_0111110 mixed_0111110

private theorem check_0111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111110) (cross:=mixed_0111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111110) (ps:=profiles) box_0111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt13 pt16 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw89,pw90,pw88,pw69] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_0111111 : RayRectangle := box_011111.half false true

private def pw91 := cornerPower qLo qHi (33505505/33554432:ℚ) (9976898914185,9976898914188) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (33603359/33554432:ℚ) (10023120798436,10023120798440) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (48927/33554432:ℚ) (319688701,319688704) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw91,pw92,pw93,pw93]⟩

private def gap12Cap : ℚ := 4*(pw87.cert.values.hi)

private theorem gap12 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_uniform pw87 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw94 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def pw95 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def shift_0111111 : Fin 3 → ℚ := ![(377197/2097152:ℚ), (1161621/2097152:ℚ), (-9244041/16777216:ℚ)]

private def mixed_0111111 : ℚ := (-49529/131072:ℚ)

private def form_0111111 : CornerBilinear := cornerBilinearOf 2 shift_0111111 mixed_0111111

private theorem check_0111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111111) (cross:=mixed_0111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111111) (ps:=profiles) box_0111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt17 pt15 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw94,pw95,pw50] (by decide +kernel) (gx:=gap12Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011111 :=
  adaptiveCornerCheck_split box_011111 false check_0111110 check_0111111

private theorem check_01111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01111 :=
  adaptiveCornerCheck_split box_01111 true check_011110 check_011111

private theorem check_0111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_split box_0111 false check_01110 check_01111

private theorem check_011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 true check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 true check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def box_10 : RayRectangle := box_1.half true false

private def box_100 : RayRectangle := box_10.half false false

private def pw96 := cornerPower qLo qHi (9297123/33554432:ℚ) (1307795437722,1307795437743) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (41034525/33554432:ℚ) (13757038736027,13757038736060) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (26074339/33554432:ℚ) (6704843139265,6704843139286) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw96,pw96,pw97,pw98]⟩

private def pw99 := cornerPower qLo qHi (27990669/33554432:ℚ) (7502489925863,7502489925881) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (5563763/33554432:ℚ) (579595428667,579595428681) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (22340979/33554432:ℚ) (5248316695775,5248316695801) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (11213453/33554432:ℚ) (1760115505085,1760115505108) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw12,pw3,![pw99,pw100,pw101,pw102]⟩

private def pw103 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (by decide +kernel)

private def pw104 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private def shift_100 : Fin 3 → ℚ := ![(2232459/8388608:ℚ), (24695/1048576:ℚ), (-632163/2097152:ℚ)]

private def mixed_100 : ℚ := (-1155725/4194304:ℚ)

private def form_100 : CornerBilinear := cornerBilinearOf 2 shift_100 mixed_100

private theorem check_100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100) (cross:=mixed_100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100) (ps:=profiles) box_100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt3 pt19 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw44,pw103,pw104] (by decide +kernel) (gx:=gap2Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_101 : RayRectangle := box_10.half false true

private def box_1010 : RayRectangle := box_101.half true false

private def pw105 := cornerPower qLo qHi (17558409/33554432:ℚ) (3582662924577,3582662924605) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (781193/33554432:ℚ) (25808908122,25808908126) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (32773239/33554432:ℚ) (9633519906604,9633519906610) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw105,pw106,pw107,pw105]⟩

private def pw108 := cornerPower qLo qHi (13190719/33554432:ℚ) (2276811886219,2276811886245) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (53918145/33554432:ℚ) (21206968001675,21206968001785) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw108,pw108,pw109,pw108]⟩

private def pw110 := cornerPower qLo qHi (20415473/33554432:ℚ) (4549673552773,4549673552800) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (3638257/33554432:ℚ) (295623258981,295623258991) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (46693391/33554432:ℚ) (16883048683034,16883048683096) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw110,pw111,pw112,pw111]⟩

private def pw113 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def pw114 := cornerPower (2-qHi) (2-qLo) (8/13:ℚ) (8175003486338,8175003486383) (by decide +kernel)

private def shift_1010 : Fin 3 → ℚ := ![(1642019/2097152:ℚ), (-454605/4194304:ℚ), (-7221947/16777216:ℚ)]

private def mixed_1010 : ℚ := (259133/1048576:ℚ)

private def form_1010 : CornerBilinear := cornerBilinearOf 2 shift_1010 mixed_1010

private theorem check_1010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010) (cross:=mixed_1010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010) (ps:=profiles) box_1010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt21 pt22 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw113,pw114,pw42] (by decide +kernel) (gx:=gap6Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_1011 : RayRectangle := box_101.half true true

private def pw115 := cornerPower qLo qHi (15933043/16777216:ℚ) (9214319985950,9214319985958) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (844173/16777216:ℚ) (87551080468,87551080474) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (17621389/16777216:ℚ) (10809156007920,10809156007929) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw115,pw116,pw117,pw116]⟩

private def pw118 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def pw119 := cornerPower (2-qHi) (2-qLo) (32/45:ℚ) (8680575036273,8680575036307) (by decide +kernel)

private def pw120 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def shift_1011 : Fin 3 → ℚ := ![(4513191/8388608:ℚ), (-1025299/8388608:ℚ), (-1834509/4194304:ℚ)]

private def mixed_1011 : ℚ := (-1018353/4194304:ℚ)

private def form_1011 : CornerBilinear := cornerBilinearOf 2 shift_1011 mixed_1011

private theorem check_1011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1011) (cross:=mixed_1011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1011) (ps:=profiles) box_1011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt20 pt23 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw60,pw118,pw119,pw120] (by decide +kernel) (gx:=gap6Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private theorem check_101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101 :=
  adaptiveCornerCheck_split box_101 true check_1010 check_1011

private theorem check_10 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10 :=
  adaptiveCornerCheck_split box_10 false check_100 check_101

private def box_11 : RayRectangle := box_1.half true true

private def box_110 : RayRectangle := box_11.half false false

private def box_1100 : RayRectangle := box_110.half true false

private def box_11000 : RayRectangle := box_1100.half false false

private def box_110000 : RayRectangle := box_11000.half true false

private def pw121 := cornerPower qLo qHi (24609683/33554432:ℚ) (6117789247501,6117789247525) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (8944749/33554432:ℚ) (1230108682989,1230108683009) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (17333357/33554432:ℚ) (3510154479821,3510154479849) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (16221075/33554432:ℚ) (3159908276599,3159908276626) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw27,pw3,![pw121,pw122,pw123,pw124]⟩

private def pw125 := cornerPower qLo qHi (6948809/8388608:ℚ) (7419634609299,7419634609317) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (3536951/8388608:ℚ) (2544149372772,2544149372799) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (2754505/8388608:ℚ) (1711743530180,1711743530203) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw27,pw27,![pw125,pw126,pw126,pw127]⟩

private def shift_110000 : Fin 3 → ℚ := ![(1419141/4194304:ℚ), (2455/16384:ℚ), (-632163/2097152:ℚ)]

private def mixed_110000 : ℚ := (380271/1048576:ℚ)

private def form_110000 : CornerBilinear := cornerBilinearOf 2 shift_110000 mixed_110000

private theorem check_110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000) (cross:=mixed_110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000) (ps:=profiles) box_110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt8 pt25 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw28,pw120,pw13] (by decide +kernel) (gx:=gap4Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_110001 : RayRectangle := box_11000.half true true

private def box_1100010 : RayRectangle := box_110001.half false false

private def pw128 := cornerPower qLo qHi (1665031/2097152:ℚ) (6937048568565,6937048568585) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (956409/2097152:ℚ) (2881041891000,2881041891027) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (694265/2097152:ℚ) (1734012219329,1734012219353) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (878599/2097152:ℚ) (2518483035836,2518483035862) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw41,pw27,![pw128,pw129,pw130,pw131]⟩

private def pw132 := cornerPower qLo qHi (7530163/8388608:ℚ) (8427295140628,8427295140641) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (5052749/8388608:ℚ) (4477660972938,4477660972965) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (1907021/8388608:ℚ) (955738456578,955738456596) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (2287283/8388608:ℚ) (1274954588906,1274954588927) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw41,pw12,![pw132,pw133,pw134,pw135]⟩

private def gap13Cap : ℚ := 4*(pw87.cert.values.hi)

private theorem gap13 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_uniform pw87 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw136 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def shift_1100010 : Fin 3 → ℚ := ![(549371/1048576:ℚ), (477945/2097152:ℚ), (-2692357/8388608:ℚ)]

private def mixed_1100010 : ℚ := (-120871/262144:ℚ)

private def form_1100010 : CornerBilinear := cornerBilinearOf 2 shift_1100010 mixed_1100010

private theorem check_1100010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100010) (cross:=mixed_1100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100010) (ps:=profiles) box_1100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt9 pt27 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw52,pw13,pw136,pw120] (by decide +kernel) (gx:=gap13Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_1100011 : RayRectangle := box_110001.half false true

private def pw137 := cornerPower qLo qHi (7942249/8388608:ℚ) (9169862929174,9169862929182) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (4640663/8388608:ℚ) (3912825674759,3912825674786) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (2543511/8388608:ℚ) (1508631704290,1508631704312) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (1650793/8388608:ℚ) (760362662924,760362662940) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw27,pw12,![pw137,pw138,pw139,pw140]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw88.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw88 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw141 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def shift_1100011 : Fin 3 → ℚ := ![(89751/131072:ℚ), (150969/524288:ℚ), (-1430497/4194304:ℚ)]

private def mixed_1100011 : ℚ := (-123401/131072:ℚ)

private def form_1100011 : CornerBilinear := cornerBilinearOf 2 shift_1100011 mixed_1100011

private theorem check_1100011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100011) (cross:=mixed_1100011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100011) (ps:=profiles) box_1100011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt28 pt26 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw60,pw29,pw141,pw141] (by decide +kernel) (gx:=gap14Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110001 :=
  adaptiveCornerCheck_split box_110001 false check_1100010 check_1100011

private theorem check_11000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000 :=
  adaptiveCornerCheck_split box_11000 true check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half false true

private def box_110010 : RayRectangle := box_11001.half true false

private def box_1100100 : RayRectangle := box_110010.half true false

private def pw142 := cornerPower qLo qHi (26245547/33554432:ℚ) (6774754999392,6774754999413) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (11503189/33554432:ℚ) (1832739715975,1832739715999) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (15697493/33554432:ℚ) (2999782836839,2999782836866) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (13662635/33554432:ℚ) (2407261020433,2407261020459) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw27,pw41,![pw142,pw143,pw144,pw145]⟩

private def pw146 := cornerPower qLo qHi (29846177/33554432:ℚ) (8305904526568,8305904526582) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (7902559/33554432:ℚ) (1010815399340,1010815399359) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (20485471/33554432:ℚ) (4574422715374,4574422715401) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (8874657/33554432:ℚ) (1214865868047,1214865868067) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw12,pw41,![pw146,pw147,pw148,pw149]⟩

private def pw150 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def shift_1100100 : Fin 3 → ℚ := ![(406659/2097152:ℚ), (170233/524288:ℚ), (-4451481/16777216:ℚ)]

private def mixed_1100100 : ℚ := (-54911/131072:ℚ)

private def form_1100100 : CornerBilinear := cornerBilinearOf 2 shift_1100100 mixed_1100100

private theorem check_1100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100100) (cross:=mixed_1100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100100) (ps:=profiles) box_1100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt30 pt20 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw52,pw136,pw150,pw28] (by decide +kernel) (gx:=gap5Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_1100101 : RayRectangle := box_110010.half true true

private def pw151 := cornerPower qLo qHi (31573303/33554432:ℚ) (9080497444357,9080497444366) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (10369737/33554432:ℚ) (1554881930493,1554881930515) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (18758345/33554432:ℚ) (3978406952405,3978406952433) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (6407479/33554432:ℚ) (724957562565,724957562581) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw12,pw27,![pw151,pw152,pw153,pw154]⟩

private def shift_1100101 : Fin 3 → ℚ := ![(771111/4194304:ℚ), (181225/524288:ℚ), (-4495449/16777216:ℚ)]

private def mixed_1100101 : ℚ := (-177437/524288:ℚ)

private def form_1100101 : CornerBilinear := cornerBilinearOf 2 shift_1100101 mixed_1100101

private theorem check_1100101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100101) (cross:=mixed_1100101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100101) (ps:=profiles) box_1100101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt26 pt31 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw60,pw141,pw29,pw141] (by decide +kernel) (gx:=gap5Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110010 :=
  adaptiveCornerCheck_split box_110010 true check_1100100 check_1100101

private def box_110011 : RayRectangle := box_11001.half true true

private def box_1100110 : RayRectangle := box_110011.half false false

private def pw155 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (7553931/8388608:ℚ) (8469493544992,8469493545005) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (2931829/8388608:ℚ) (1889658681132,1889658681157) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (3980405/8388608:ℚ) (3067950590233,3067950590261) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (2311051/8388608:ℚ) (1296016729170,1296016729191) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw155,pw27,![pw156,pw157,pw158,pw159]⟩

private def pw160 := cornerPower qLo qHi (32968417/33554432:ℚ) (9724609902767,9724609902772) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (17363231/33554432:ℚ) (3519747927973,3519747928001) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (13168927/33554432:ℚ) (2270853003836,2270853003862) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (3608289/33554432:ℚ) (291773148073,291773148083) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw155,pw12,![pw160,pw161,pw162,pw163]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw50.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw50 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw164 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def shift_1100110 : Fin 3 → ℚ := ![(-1544403/2097152:ℚ), (-1110795/2097152:ℚ), (119425/8388608:ℚ)]

private def mixed_1100110 : ℚ := (1221067/524288:ℚ)

private def form_1100110 : CornerBilinear := cornerBilinearOf 2 shift_1100110 mixed_1100110

private theorem check_1100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100110) (cross:=mixed_1100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100110) (ps:=profiles) box_1100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt29 pt33 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw164,pw28,pw136] (by decide +kernel) (gx:=gap15Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_1100111 : RayRectangle := box_110011.half false true

private def box_11001110 : RayRectangle := box_1100111.half true false

private def pw165 := cornerPower qLo qHi (31747231/33554432:ℚ) (9159907729475,9159907729484) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (14390113/33554432:ℚ) (2613556984065,2613556984092) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (6581407/33554432:ℚ) (756394159523,756394159539) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw155,pw155,![pw165,pw166,pw166,pw167]⟩

private def pw168 := cornerPower qLo qHi (8261475/8388608:ℚ) (9760859054285,9760859054290) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (3272861/8388608:ℚ) (2249712495688,2249712495714) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (4321437/8388608:ℚ) (3494885766683,3494885766711) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (921443/8388608:ℚ) (301765795082,301765795092) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw12,pw155,![pw168,pw169,pw170,pw171]⟩

private def gap16Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw44.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw172 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def shift_11001110 : Fin 3 → ℚ := ![(621753/2097152:ℚ), (388915/2097152:ℚ), (-5949297/16777216:ℚ)]

private def mixed_11001110 : ℚ := (29455/131072:ℚ)

private def form_11001110 : CornerBilinear := cornerBilinearOf 2 shift_11001110 mixed_11001110

private theorem check_11001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11001110) (cross:=mixed_11001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11001110) (ps:=profiles) box_11001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt35 pt32 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw141,pw164,pw172] (by decide +kernel) (gx:=gap16Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_11001111 : RayRectangle := box_1100111.half true true

private def pw173 := cornerPower qLo qHi (8293853/8388608:ℚ) (9821560177503,9821560177507) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (4289059/8388608:ℚ) (3453474352221,3453474352248) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (94755/8388608:ℚ) (8202361537,8202361541) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw173,pw174,pw174,pw175]⟩

private def pw176 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def shift_11001111 : Fin 3 → ℚ := ![(-2476539/2097152:ℚ), (-149941/131072:ℚ), (301827/2097152:ℚ)]

private def mixed_11001111 : ℚ := (545837/131072:ℚ)

private def form_11001111 : CornerBilinear := cornerBilinearOf 2 shift_11001111 mixed_11001111

private theorem check_11001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11001111) (cross:=mixed_11001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11001111) (ps:=profiles) box_11001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt34 pt36 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw120,pw120,pw176] (by decide +kernel) (gx:=gap16Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_1100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100111 :=
  adaptiveCornerCheck_split box_1100111 true check_11001110 check_11001111

private theorem check_110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110011 :=
  adaptiveCornerCheck_split box_110011 false check_1100110 check_1100111

private theorem check_11001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11001 :=
  adaptiveCornerCheck_split box_11001 true check_110010 check_110011

private theorem check_1100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100 :=
  adaptiveCornerCheck_split box_1100 false check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half true true

private def box_11010 : RayRectangle := box_1101.half false false

private def box_110100 : RayRectangle := box_11010.half true false

private def box_1101000 : RayRectangle := box_110100.half false false

private def box_11010000 : RayRectangle := box_1101000.half false false

private def pw177 := cornerPower qLo qHi (29398575/33554432:ℚ) (8109344096251,8109344096265) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (20933073/33554432:ℚ) (4733848904707,4733848904734) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (6253009/33554432:ℚ) (697452979304,697452979320) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (10524207/33554432:ℚ) (1591752258776,1591752258798) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw87,pw12,![pw177,pw178,pw179,pw180]⟩

private def pw181 := cornerPower qLo qHi (32509545/33554432:ℚ) (9510956592256,9510956592262) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (26210711/33554432:ℚ) (6760508224043,6760508224063) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (3142039/33554432:ℚ) (234317827361,234317827369) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (5246569/33554432:ℚ) (528103605860,528103605874) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw87,pw70,![pw181,pw182,pw183,pw184]⟩

private def pw185 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def gap17Cap : ℚ := 4*(pw185.cert.values.hi)

private theorem gap17 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_uniform pw185 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_11010000 : Fin 3 → ℚ := ![(519329/1048576:ℚ), (1198619/4194304:ℚ), (-1467543/4194304:ℚ)]

private def mixed_11010000 : ℚ := (-115285/262144:ℚ)

private def form_11010000 : CornerBilinear := cornerBilinearOf 2 shift_11010000 mixed_11010000

private theorem check_11010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11010000) (cross:=mixed_11010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11010000) (ps:=profiles) box_11010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt15 pt38 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw58,pw118,pw44] (by decide +kernel) (gx:=gap17Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_11010001 : RayRectangle := box_1101000.half false true

private def pw186 := cornerPower qLo qHi (8298143/8388608:ℚ) (9829613333744,9829613333749) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (6381921/8388608:ℚ) (6483417180688,6483417180710) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (1139041/8388608:ℚ) (422278437800,422278437812) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (958111/8388608:ℚ) (321019140293,321019140304) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw41,pw70,![pw186,pw187,pw188,pw189]⟩

private def gap18Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw95.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw95 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11010001 : Fin 3 → ℚ := ![(248399/1048576:ℚ), (261071/1048576:ℚ), (-2799621/8388608:ℚ)]

private def mixed_11010001 : ℚ := (19525/131072:ℚ)

private def form_11010001 : CornerBilinear := cornerBilinearOf 2 shift_11010001 mixed_11010001

private theorem check_11010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11010001) (cross:=mixed_11010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11010001) (ps:=profiles) box_11010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt39 pt28 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw42,pw50,pw136] (by decide +kernel) (gx:=gap18Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_1101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1101000 :=
  adaptiveCornerCheck_split box_1101000 false check_11010000 check_11010001

private def box_1101001 : RayRectangle := box_110100.half false true

private def box_11010010 : RayRectangle := box_1101001.half true false

private def pw190 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (2025103/2097152:ℚ) (9460973894844,9460973894851) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (1382769/2097152:ℚ) (5167869617142,5167869617168) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (334193/2097152:ℚ) (544229780671,544229780685) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (452239/2097152:ℚ) (879022269685,879022269702) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw41,pw190,![pw191,pw192,pw193,pw194]⟩

private def pw195 := cornerPower qLo qHi (8216195/8388608:ℚ) (9676202892422,9676202892427) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (5415293/8388608:ℚ) (4997461319626,4997461319652) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (2269565/8388608:ℚ) (1259336698617,1259336698637) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (876163/8388608:ℚ) (278602737755,278602737764) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw27,pw190,![pw195,pw196,pw197,pw198]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw28.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw28 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11010010 : Fin 3 → ℚ := ![(-536505/262144:ℚ), (-42783/65536:ℚ), (542435/4194304:ℚ)]

private def mixed_11010010 : ℚ := (296303/65536:ℚ)

private def form_11010010 : CornerBilinear := cornerBilinearOf 2 shift_11010010 mixed_11010010

private theorem check_11010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11010010) (cross:=mixed_11010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11010010) (ps:=profiles) box_11010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt41 pt29 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw150,pw69,pw172] (by decide +kernel) (gx:=gap14Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_11010011 : RayRectangle := box_1101001.half true true

private def pw199 := cornerPower qLo qHi (8309639/8388608:ℚ) (9851205547498,9851205547502) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (6370425/8388608:ℚ) (6464916429541,6464916429563) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (2176121/8388608:ℚ) (1178151393616,1178151393636) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (78969/8388608:ℚ) (6144637433,6144637436) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw27,pw70,![pw199,pw200,pw201,pw202]⟩

private def gap20Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw29.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw29 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11010011 : Fin 3 → ℚ := ![(-56465/262144:ℚ), (111135/262144:ℚ), (-2280235/4194304:ℚ)]

private def mixed_11010011 : ℚ := (104287/65536:ℚ)

private def form_11010011 : CornerBilinear := cornerBilinearOf 2 shift_11010011 mixed_11010011

private theorem check_11010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11010011) (cross:=mixed_11010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11010011) (ps:=profiles) box_11010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt40 pt42 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw42,pw172,pw176] (by decide +kernel) (gx:=gap14Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_1101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1101001 :=
  adaptiveCornerCheck_split box_1101001 true check_11010010 check_11010011

private theorem check_110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110100 :=
  adaptiveCornerCheck_split box_110100 false check_1101000 check_1101001

private def box_110101 : RayRectangle := box_11010.half true true

private def box_1101010 : RayRectangle := box_110101.half false false

private def box_11010100 : RayRectangle := box_1101010.half false false

private def box_110101000 : RayRectangle := box_11010100.half true false

private def pw203 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (16396095/16777216:ℚ) (9642350506252,9642350506258) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (15061185/16777216:ℚ) (8428056997223,8428056997236) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (381121/16777216:ℚ) (24823628582,24823628586) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (1716031/16777216:ℚ) (269512198121,269512198130) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw3,pw203,![pw204,pw205,pw206,pw207]⟩

private def pw208 := cornerPower qLo qHi (16685005/16777216:ℚ) (9913027372885,9913027372888) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (14772275/16777216:ℚ) (8173256735499,8173256735513) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (1140787/16777216:ℚ) (141101613199,141101613206) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (956365/16777216:ℚ) (106697474712,106697474718) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw87,pw203,![pw208,pw209,pw210,pw211]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw43.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw212 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def shift_110101000 : Fin 3 → ℚ := ![(-805109/524288:ℚ), (939405/2097152:ℚ), (-7910745/16777216:ℚ)]

private def mixed_110101000 : ℚ := (148641/65536:ℚ)

private def form_110101000 : CornerBilinear := cornerBilinearOf 2 shift_110101000 mixed_110101000

private theorem check_110101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110101000) (cross:=mixed_110101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110101000) (ps:=profiles) box_110101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt44 pt39 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw52,pw212,pw176] (by decide +kernel) (gx:=gap17Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_110101001 : RayRectangle := box_11010100.half true true

private def pw213 := cornerPower qLo qHi (33506109/33554432:ℚ) (9977183975067,9977183975070) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (33602755/33554432:ℚ) (10022835253857,10022835253860) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (2145475/33554432:ℚ) (127995849141,127995849148) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw87,pw0,![pw213,pw214,pw215,pw215]⟩

private def gap22Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw51.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw51 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw216 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def shift_110101001 : Fin 3 → ℚ := ![(-892439/262144:ℚ), (1383837/2097152:ℚ), (-11021769/16777216:ℚ)]

private def mixed_110101001 : ℚ := (9019/2048:ℚ)

private def form_110101001 : CornerBilinear := cornerBilinearOf 2 shift_110101001 mixed_110101001

private theorem check_110101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110101001) (cross:=mixed_110101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110101001) (ps:=profiles) box_110101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt18 pt45 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw216,pw212,pw88] (by decide +kernel) (gx:=gap17Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private theorem check_11010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11010100 :=
  adaptiveCornerCheck_split box_11010100 true check_110101000 check_110101001

private def box_11010101 : RayRectangle := box_1101010.half false true

private def pw217 := cornerPower qLo qHi (33507317/33554432:ℚ) (9977754105848,9977754105851) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (33601547/33554432:ℚ) (10022264173706,10022264173709) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (4241419/33554432:ℚ) (376986086145,376986086156) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw41,pw0,![pw217,pw218,pw219,pw219]⟩

private def shift_11010101 : Fin 3 → ℚ := ![(-419977/262144:ℚ), (2515921/4194304:ℚ), (-10014153/16777216:ℚ)]

private def mixed_11010101 : ℚ := (681819/262144:ℚ)

private def form_11010101 : CornerBilinear := cornerBilinearOf 2 shift_11010101 mixed_11010101

private theorem check_11010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11010101) (cross:=mixed_11010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11010101) (ps:=profiles) box_11010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt46 pt40 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw216,pw79,pw118] (by decide +kernel) (gx:=gap18Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_1101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1101010 :=
  adaptiveCornerCheck_split box_1101010 false check_11010100 check_11010101

private def box_1101011 : RayRectangle := box_110101.half false true

private def pw220 := cornerPower qLo qHi (16893629/16777216:ℚ) (10110199651961,10110199651964) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (16660803/16777216:ℚ) (9890246734700,9890246734704) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (4077891/16777216:ℚ) (1062630915781,1062630915800) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw27,pw0,![pw220,pw221,pw222,pw222]⟩

private def shift_1101011 : Fin 3 → ℚ := ![(2753039/2097152:ℚ), (1028379/1048576:ℚ), (-503969/524288:ℚ)]

private def mixed_1101011 : ℚ := (-233957/524288:ℚ)

private def form_1101011 : CornerBilinear := cornerBilinearOf 2 shift_1101011 mixed_1101011

private theorem check_1101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1101011) (cross:=mixed_1101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1101011) (ps:=profiles) box_1101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt47 pt43 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw216,pw216,pw172,pw50] (by decide +kernel) (gx:=gap14Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_110101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110101 :=
  adaptiveCornerCheck_split box_110101 false check_1101010 check_1101011

private theorem check_11010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11010 :=
  adaptiveCornerCheck_split box_11010 true check_110100 check_110101

private def box_11011 : RayRectangle := box_1101.half false true

private def box_110110 : RayRectangle := box_11011.half true false

private def box_1101100 : RayRectangle := box_110110.half false false

private def pw223 := cornerPower qLo qHi (4155919/4194304:ℚ) (9855337782925,9855337782929) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (3184113/4194304:ℚ) (6461379756778,6461379756800) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (1611249/4194304:ℚ) (2195090597282,2195090597307) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (562673/4194304:ℚ) (414259661583,414259661595) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw155,pw70,![pw223,pw224,pw225,pw226]⟩

private def shift_1101100 : Fin 3 → ℚ := ![(-1483519/2097152:ℚ), (171747/2097152:ℚ), (-2445659/8388608:ℚ)]

private def mixed_1101100 : ℚ := (1190625/524288:ℚ)

private def form_1101100 : CornerBilinear := cornerBilinearOf 2 shift_1101100 mixed_1101100

private theorem check_1101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1101100) (cross:=mixed_1101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1101100) (ps:=profiles) box_1101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt43 pt34 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw42,pw113,pw176] (by decide +kernel) (gx:=gap15Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_1101101 : RayRectangle := box_110110.half false true

private def pw227 := cornerPower qLo qHi (33327791/33554432:ℚ) (9893156536934,9893156536938) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (25392465/33554432:ℚ) (6429070201160,6429070201182) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (17003857/33554432:ℚ) (3404984900512,3404984900540) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (8615249/33554432:ℚ) (1159065773135,1159065773155) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw12,pw70,![pw227,pw228,pw229,pw230]⟩

private def shift_1101101 : Fin 3 → ℚ := ![(1637045/2097152:ℚ), (3535701/4194304:ℚ), (-7126505/8388608:ℚ)]

private def mixed_1101101 : ℚ := (31639/131072:ℚ)

private def form_1101101 : CornerBilinear := cornerBilinearOf 2 shift_1101101 mixed_1101101

private theorem check_1101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1101101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1101101) (cross:=mixed_1101101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1101101) (ps:=profiles) box_1101101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt49 pt37 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw42,pw120,pw172] (by decide +kernel) (gx:=gap16Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110110 :=
  adaptiveCornerCheck_split box_110110 false check_1101100 check_1101101

private def box_110111 : RayRectangle := box_11011.half true true

private def box_1101110 : RayRectangle := box_110111.half false false

private def pw231 := cornerPower qLo qHi (8596051/8388608:ℚ) (10394772745240,10394772745246) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (8181165/8388608:ℚ) (9610897185917,9610897185923) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (2938285/8388608:ℚ) (1896258116475,1896258116500) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw155,pw0,![pw231,pw232,pw233,pw233]⟩

private def shift_1101110 : Fin 3 → ℚ := ![(1926403/1048576:ℚ), (2410951/2097152:ℚ), (-9163271/8388608:ℚ)]

private def mixed_1101110 : ℚ := (-294075/262144:ℚ)

private def form_1101110 : CornerBilinear := cornerBilinearOf 2 shift_1101110 mixed_1101110

private theorem check_1101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1101110) (cross:=mixed_1101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1101110) (ps:=profiles) box_1101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt48 pt49 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw216,pw45,pw113,pw44] (by decide +kernel) (gx:=gap15Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_1101111 : RayRectangle := box_110111.half false true

private def pw234 := cornerPower qLo qHi (4357243/4194304:ℚ) (10622680105278,10622680105285) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (4031365/4194304:ℚ) (9391312848204,9391312848211) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (1934213/4194304:ℚ) (2932283583357,2932283583384) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw234,pw235,pw236,pw236]⟩

private def shift_1101111 : Fin 3 → ℚ := ![(399577/262144:ℚ), (4237355/4194304:ℚ), (-4089493/4194304:ℚ)]

private def mixed_1101111 : ℚ := (-393301/524288:ℚ)

private def form_1101111 : CornerBilinear := cornerBilinearOf 2 shift_1101111 mixed_1101111

private theorem check_1101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1101111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1101111) (cross:=mixed_1101111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1101111) (ps:=profiles) box_1101111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt51 pt50 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw30,pw45,pw120,pw31] (by decide +kernel) (gx:=gap16Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110111 :=
  adaptiveCornerCheck_split box_110111 false check_1101110 check_1101111

private theorem check_11011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11011 :=
  adaptiveCornerCheck_split box_11011 true check_110110 check_110111

private theorem check_1101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1101 :=
  adaptiveCornerCheck_split box_1101 false check_11010 check_11011

private theorem check_110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110 :=
  adaptiveCornerCheck_split box_110 true check_1100 check_1101

private def box_111 : RayRectangle := box_11.half false true

private def box_1110 : RayRectangle := box_111.half true false

private def box_11100 : RayRectangle := box_1110.half true false

private def box_111000 : RayRectangle := box_11100.half true false

private def box_1110000 : RayRectangle := box_111000.half false false

private def pw237 := cornerPower qLo qHi (30051727/33554432:ℚ) (8396750941242,8396750941255) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (3502705/33554432:ℚ) (278357461874,278357461884) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (28668529/33554432:ℚ) (7792495477476,7792495477492) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (4885903/33554432:ℚ) (471732039297,471732039310) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw70,pw3,![pw237,pw238,pw239,pw240]⟩

private def pw241 := cornerPower qLo qHi (32155565/33554432:ℚ) (9347341398715,9347341398722) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (5593171/33554432:ℚ) (584458506267,584458506281) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (26564691/33554432:ℚ) (6905788671908,6905788671928) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (2795437/33554432:ℚ) (194692707083,194692707091) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw70,pw41,![pw241,pw242,pw243,pw244]⟩

private def shift_1110000 : Fin 3 → ℚ := ![(1066623/2097152:ℚ), (721/2048:ℚ), (-7091337/16777216:ℚ)]

private def mixed_1110000 : ℚ := (-124165/262144:ℚ)

private def form_1110000 : CornerBilinear := cornerBilinearOf 2 shift_1110000 mixed_1110000

private theorem check_1110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110000) (cross:=mixed_1110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110000) (ps:=profiles) box_1110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt31 pt53 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw60,pw50,pw51,pw136] (by decide +kernel) (gx:=gap9Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_1110001 : RayRectangle := box_111000.half false true

private def pw245 := cornerPower qLo qHi (32969531/33554432:ℚ) (9725130716670,9725130716674) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (4779205/33554432:ℚ) (455508915303,455508915315) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (34139333/33554432:ℚ) (10277686488136,10277686488141) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw0,pw41,![pw245,pw246,pw247,pw246]⟩

private def shift_1110001 : Fin 3 → ℚ := ![(2379945/4194304:ℚ), (-3007865/2097152:ℚ), (-3915717/8388608:ℚ)]

private def mixed_1110001 : ℚ := (1000393/524288:ℚ)

private def form_1110001 : CornerBilinear := cornerBilinearOf 2 shift_1110001 mixed_1110001

private theorem check_1110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110001) (cross:=mixed_1110001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110001) (ps:=profiles) box_1110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt53 pt54 pt24 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw118,pw30,pw79] (by decide +kernel) (gx:=gap11Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private theorem check_111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111000 :=
  adaptiveCornerCheck_split box_111000 false check_1110000 check_1110001

private def box_111001 : RayRectangle := box_11100.half true true

private def box_1110010 : RayRectangle := box_111001.half false false

private def pw248 := cornerPower qLo qHi (33025203/33554432:ℚ) (9751171430195,9751171430200) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (8917837/33554432:ℚ) (1224247870987,1224247871008) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (25695053/33554432:ℚ) (6550919364850,6550919364872) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (529229/33554432:ℚ) (13922882547,13922882550) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw70,pw27,![pw248,pw249,pw250,pw251]⟩

private def shift_1110010 : Fin 3 → ℚ := ![(256857/1048576:ℚ), (-672475/1048576:ℚ), (-5008083/16777216:ℚ)]

private def mixed_1110010 : ℚ := (53593/32768:ℚ)

private def form_1110010 : CornerBilinear := cornerBilinearOf 2 shift_1110010 mixed_1110010

private theorem check_1110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110010) (cross:=mixed_1110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110010) (ps:=profiles) box_1110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt32 pt54 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw69,pw58,pw172] (by decide +kernel) (gx:=gap9Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_1110011 : RayRectangle := box_111001.half false true

private def pw252 := cornerPower qLo qHi (33037203/33554432:ℚ) (9756787825705,9756787825710) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (8905837/33554432:ℚ) (1221637879595,1221637879615) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (34071661/33554432:ℚ) (10245415192156,10245415192160) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw0,pw27,![pw252,pw253,pw254,pw253]⟩

private def shift_1110011 : Fin 3 → ℚ := ![(644593/1048576:ℚ), (-73649/131072:ℚ), (-9660915/16777216:ℚ)]

private def mixed_1110011 : ℚ := (400983/262144:ℚ)

private def form_1110011 : CornerBilinear := cornerBilinearOf 2 shift_1110011 mixed_1110011

private theorem check_1110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110011) (cross:=mixed_1110011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110011) (ps:=profiles) box_1110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt54 pt56 pt55 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw172,pw216,pw172] (by decide +kernel) (gx:=gap11Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111001 :=
  adaptiveCornerCheck_split box_111001 false check_1110010 check_1110011

private theorem check_11100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11100 :=
  adaptiveCornerCheck_split box_11100 true check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half true true

private def box_111010 : RayRectangle := box_11101.half false false

private def box_1110100 : RayRectangle := box_111010.half true false

private def pw255 := cornerPower qLo qHi (16551161/16777216:ℚ) (9787286470038,9787286470043) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (6517511/16777216:ℚ) (2234364247434,2234364247460) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (12808967/16777216:ℚ) (6519784172393,6519784172415) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (2323207/16777216:ℚ) (435612663595,435612663607) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw70,pw155,![pw255,pw256,pw257,pw258]⟩

private def shift_1110100 : Fin 3 → ℚ := ![(-6069/524288:ℚ), (-2166401/2097152:ℚ), (-3365181/16777216:ℚ)]

private def mixed_1110100 : ℚ := (697739/262144:ℚ)

private def form_1110100 : CornerBilinear := cornerBilinearOf 2 shift_1110100 mixed_1110100

private theorem check_1110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110100) (cross:=mixed_1110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110100) (ps:=profiles) box_1110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt36 pt56 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw113,pw42,pw176] (by decide +kernel) (gx:=gap9Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_1110101 : RayRectangle := box_111010.half true true

private def pw259 := cornerPower qLo qHi (33185185/33554432:ℚ) (9826146329701,9826146329705) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (17146463/33554432:ℚ) (3450356835844,3450356835872) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (25535071/33554432:ℚ) (6486391012458,6486391012479) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (8757855/33554432:ℚ) (1189621300169,1189621300189) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw70,pw12,![pw259,pw260,pw261,pw262]⟩

private def shift_1110101 : Fin 3 → ℚ := ![(3997935/4194304:ℚ), (937171/1048576:ℚ), (-7743705/8388608:ℚ)]

private def mixed_1110101 : ℚ := (46649/524288:ℚ)

private def form_1110101 : CornerBilinear := cornerBilinearOf 2 shift_1110101 mixed_1110101

private theorem check_1110101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110101) (cross:=mixed_1110101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110101) (ps:=profiles) box_1110101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt37 pt58 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw120,pw42,pw172] (by decide +kernel) (gx:=gap9Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_111010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111010 :=
  adaptiveCornerCheck_split box_111010 true check_1110100 check_1110101

private def box_111011 : RayRectangle := box_11101.half false true

private def box_1110110 : RayRectangle := box_111011.half true false

private def pw263 := cornerPower qLo qHi (16665989/16777216:ℚ) (9895126537095,9895126537098) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (6402683/16777216:ℚ) (2172293103447,2172293103472) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (16888443/16777216:ℚ) (10105280963835,10105280963838) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw0,pw155,![pw263,pw264,pw265,pw264]⟩

private def shift_1110110 : Fin 3 → ℚ := ![(288601/262144:ℚ), (2673001/2097152:ℚ), (-17363685/16777216:ℚ)]

private def mixed_1110110 : ℚ := (-27207/65536:ℚ)

private def form_1110110 : CornerBilinear := cornerBilinearOf 2 shift_1110110 mixed_1110110

private theorem check_1110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110110) (cross:=mixed_1110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110110) (ps:=profiles) box_1110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt56 pt58 pt57 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw113,pw216,pw113] (by decide +kernel) (gx:=gap11Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_1110111 : RayRectangle := box_111011.half true true

private def pt61 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw234,pw236,pw235,pw236]⟩

private def shift_1110111 : Fin 3 → ℚ := ![(8293957/4194304:ℚ), (3171799/1048576:ℚ), (-7093869/4194304:ℚ)]

private def mixed_1110111 : ℚ := (-1443103/524288:ℚ)

private def form_1110111 : CornerBilinear := cornerBilinearOf 2 shift_1110111 mixed_1110111

private theorem check_1110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110111) (cross:=mixed_1110111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110111) (ps:=profiles) box_1110111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt58 pt59 pt60 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw30,pw120,pw216,pw31] (by decide +kernel) (gx:=gap11Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_111011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111011 :=
  adaptiveCornerCheck_split box_111011 true check_1110110 check_1110111

private theorem check_11101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11101 :=
  adaptiveCornerCheck_split box_11101 false check_111010 check_111011

private theorem check_1110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110 :=
  adaptiveCornerCheck_split box_1110 true check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half true true

private def box_11110 : RayRectangle := box_1111.half true false

private def box_111100 : RayRectangle := box_11110.half false false

private def box_1111000 : RayRectangle := box_111100.half true false

private def pw266 := cornerPower qLo qHi (33268381/33554432:ℚ) (9865219499486,9865219499490) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (21257571/33554432:ℚ) (4850683876930,4850683876957) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (17063267/33554432:ℚ) (3423860017713,3423860017741) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (4480355/33554432:ℚ) (411196499376,411196499388) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw12,pw190,![pw266,pw267,pw268,pw269]⟩

private def pw270 := cornerPower qLo qHi (33916029/33554432:ℚ) (10171339933357,10171339933361) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (20609923/33554432:ℚ) (4618547394862,4618547394889) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (24804227/33554432:ℚ) (6194618607074,6194618607097) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (12221315/33554432:ℚ) (2017366487125,2017366487149) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw70,pw190,![pw270,pw271,pw272,pw273]⟩

private def shift_1111000 : Fin 3 → ℚ := ![(6736031/4194304:ℚ), (3279933/2097152:ℚ), (-10554887/8388608:ℚ)]

private def mixed_1111000 : ℚ := (-637875/524288:ℚ)

private def form_1111000 : CornerBilinear := cornerBilinearOf 2 shift_1111000 mixed_1111000

private theorem check_1111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111000) (cross:=mixed_1111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111000) (ps:=profiles) box_1111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt62 pt59 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw216,pw13,pw42,pw44] (by decide +kernel) (gx:=gap9Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_1111001 : RayRectangle := box_111100.half true true

private def pw274 := cornerPower qLo qHi (17614935/16777216:ℚ) (10802881884308,10802881884317) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (11745193/16777216:ℚ) (5682678965045,5682678965069) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (7550889/16777216:ℚ) (2821362782897,2821362782924) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw70,pw70,![pw274,pw275,pw275,pw276]⟩

private def shift_1111001 : Fin 3 → ℚ := ![(9818811/4194304:ℚ), (1136651/524288:ℚ), (-27443129/16777216:ℚ)]

private def mixed_1111001 : ℚ := (-1254431/524288:ℚ)

private def form_1111001 : CornerBilinear := cornerBilinearOf 2 shift_1111001 mixed_1111001

private theorem check_1111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1111001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111001) (cross:=mixed_1111001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111001) (ps:=profiles) box_1111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt62 pt50 pt63 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw30,pw42,pw43,pw31] (by decide +kernel) (gx:=gap9Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111100 :=
  adaptiveCornerCheck_split box_111100 true check_1111000 check_1111001

private def box_111101 : RayRectangle := box_11110.half false true

private def pw277 := cornerPower qLo qHi (37029697/33554432:ℚ) (11690600450622,11690600450638) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (21690559/33554432:ℚ) (5008211456563,5008211456589) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (30079167/33554432:ℚ) (8408906107090,8408906107103) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw0,pw70,![pw277,pw278,pw279,pw278]⟩

private def pw280 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def shift_111101 : Fin 3 → ℚ := ![(2775681/4194304:ℚ), (2530823/4194304:ℚ), (-4031365/8388608:ℚ)]

private def mixed_111101 : ℚ := (-31767/262144:ℚ)

private def form_111101 : CornerBilinear := cornerBilinearOf 2 shift_111101 mixed_111101

private theorem check_111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111101) (cross:=mixed_111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111101) (ps:=profiles) box_111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt59 pt64 pt61 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw280,pw14,pw60,pw13] (by decide +kernel) (gx:=gap11Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_11110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11110 :=
  adaptiveCornerCheck_split box_11110 false check_111100 check_111101

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half false false

private def pw281 := cornerPower qLo qHi (37718593/33554432:ℚ) (12037185654870,12037185654888) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (29390271/33554432:ℚ) (8105713901714,8105713901729) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (21001663/33554432:ℚ) (4758456944395,4758456944422) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw70,pw0,![pw281,pw282,pw283,pw283]⟩

private def shift_111110 : Fin 3 → ℚ := ![(5167935/4194304:ℚ), (4581291/4194304:ℚ), (-6953689/8388608:ℚ)]

private def mixed_111110 : ℚ := (-479285/524288:ℚ)

private def form_111110 : CornerBilinear := cornerBilinearOf 2 shift_111110 mixed_111110

private theorem check_111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111110) (cross:=mixed_111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111110) (ps:=profiles) box_111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt52 pt64 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw280,pw60,pw14,pw13] (by decide +kernel) (gx:=gap9Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_111111 : RayRectangle := box_11111.half false true

private def pw284 := cornerPower qLo qHi (2523427/2097152:ℚ) (13408151628179,13408151628208) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (1670877/2097152:ℚ) (6975692006128,6975692006147) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw284,pw285,pw285,pw285]⟩

private def shift_111111 : Fin 3 → ℚ := ![(4963713/4194304:ℚ), (4274817/4194304:ℚ), (-1661839/2097152:ℚ)]

private def mixed_111111 : ℚ := (-214103/262144:ℚ)

private def form_111111 : CornerBilinear := cornerBilinearOf 2 shift_111111 mixed_111111

private theorem check_111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111111) (cross:=mixed_111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111111) (ps:=profiles) box_111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt64 pt66 pt65 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw52,pw52,pw58] (by decide +kernel) (gx:=gap11Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_11111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11111 :=
  adaptiveCornerCheck_split box_11111 false check_111110 check_111111

private theorem check_1111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1111 :=
  adaptiveCornerCheck_split box_1111 true check_11110 check_11111

private theorem check_111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111 :=
  adaptiveCornerCheck_split box_111 true check_1110 check_1111

private theorem check_11 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11 :=
  adaptiveCornerCheck_split box_11 false check_110 check_111

private theorem check_1 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_split box_1 true check_10 check_11

private theorem check_root : AdaptiveCornerCheck 2 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 10 → Fin 4 → ℚ := ![![(19/50:ℚ), (59/200:ℚ), (59/200:ℚ), (3/100:ℚ)], ![(19/50:ℚ), (61/200:ℚ), (61/200:ℚ), (1/100:ℚ)], ![(19/50:ℚ), (19/50:ℚ), (21/100:ℚ), (3/100:ℚ)], ![(19/50:ℚ), (19/50:ℚ), (23/100:ℚ), (1/100:ℚ)], ![(309/800:ℚ), (309/800:ℚ), (79/400:ℚ), (3/100:ℚ)], ![(317/800:ℚ), (317/800:ℚ), (79/400:ℚ), (1/100:ℚ)], ![(11/25:ℚ), (53/200:ℚ), (53/200:ℚ), (3/100:ℚ)], ![(11/25:ℚ), (11/40:ℚ), (11/40:ℚ), (1/100:ℚ)], ![(11/25:ℚ), (133/400:ℚ), (79/400:ℚ), (3/100:ℚ)], ![(11/25:ℚ), (141/400:ℚ), (79/400:ℚ), (1/100:ℚ)]]

def coeffs : Fin 10 → Fin 3 → ℚ := ![![(314103327/1000000000:ℚ), (38695839/125000000:ℚ), (376329961/1000000000:ℚ)], ![(62324121/200000000:ℚ), (309353847/1000000000:ℚ), (94756387/250000000:ℚ)], ![(232671309/1000000000:ℚ), (77480999/200000000:ℚ), (23745231/62500000:ℚ)], ![(118511039/500000000:ℚ), (47721421/125000000:ℚ), (190603277/500000000:ℚ)], ![(3449207/15625000:ℚ), (49174327/125000000:ℚ), (48232017/125000000:ℚ)], ![(205458353/1000000000:ℚ), (198839289/500000000:ℚ), (396863069/1000000000:ℚ)], ![(288625631/1000000000:ℚ), (70726397/250000000:ℚ), (428468781/1000000000:ℚ)], ![(281464849/1000000000:ℚ), (282196833/1000000000:ℚ), (218169159/500000000:ℚ)], ![(111195039/500000000:ℚ), (69365723/200000000:ℚ), (430781307/1000000000:ℚ)], ![(102830287/500000000:ℚ), (356727639/1000000000:ℚ), (437611787/1000000000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 10, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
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


end HlawkaSeamThinStrip011Chart2
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    (let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 11 → Fin 4 → ℚ := ![![(47/100:ℚ), (61/160:ℚ), (19/160:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (321/800:ℚ), (79/800:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (321/800:ℚ), (19/160:ℚ), (1/100:ℚ)], ![(389/800:ℚ), (73/200:ℚ), (19/160:ℚ), (3/100:ℚ)], ![(389/800:ℚ), (321/800:ℚ), (33/400:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (73/200:ℚ), (23/200:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (73/200:ℚ), (19/160:ℚ), (21/800:ℚ)], ![(49/100:ℚ), (61/160:ℚ), (19/160:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (159/400:ℚ), (33/400:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (321/800:ℚ), (33/400:ℚ), (21/800:ℚ)], ![(49/100:ℚ), (321/800:ℚ), (79/800:ℚ), (1/100:ℚ)]]
      let A : Fin 11 → Fin 3 → ℚ := ![![(146656837/1000000000:ℚ), (40140753/100000000:ℚ), (451935633/1000000000:ℚ)], ![(127083169/1000000000:ℚ), (209719733/500000000:ℚ), (90695473/200000000:ℚ)], ![(127831359/1000000000:ℚ), (403701079/1000000000:ℚ), (234233781/500000000:ℚ)], ![(29559011/200000000:ℚ), (390854663/1000000000:ℚ), (230675141/500000000:ℚ)], ![(111336093/1000000000:ℚ), (427437439/1000000000:ℚ), (115306617/250000000:ℚ)], ![(4483857/31250000:ℚ), (391279429/1000000000:ℚ), (465237147/1000000000:ℚ)], ![(143663039/1000000000:ℚ), (193771719/500000000:ℚ), (468793523/1000000000:ℚ)], ![(1997337/15625000:ℚ), (387638067/1000000000:ℚ), (96906473/200000000:ℚ)], ![(27776581/250000000:ℚ), (423619329/1000000000:ℚ), (465274347/1000000000:ℚ)], ![(53772173/500000000:ℚ), (423710177/1000000000:ℚ), (468745477/1000000000:ℚ)], ![(54022101/500000000:ℚ), (203586687/500000000:ℚ), (60597803/125000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 11,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![x, y, 1]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 10 → Fin 4 → ℚ := ![![(19/50:ℚ), (59/200:ℚ), (59/200:ℚ), (3/100:ℚ)], ![(19/50:ℚ), (61/200:ℚ), (61/200:ℚ), (1/100:ℚ)], ![(19/50:ℚ), (19/50:ℚ), (21/100:ℚ), (3/100:ℚ)], ![(19/50:ℚ), (19/50:ℚ), (23/100:ℚ), (1/100:ℚ)], ![(309/800:ℚ), (309/800:ℚ), (79/400:ℚ), (3/100:ℚ)], ![(317/800:ℚ), (317/800:ℚ), (79/400:ℚ), (1/100:ℚ)], ![(11/25:ℚ), (53/200:ℚ), (53/200:ℚ), (3/100:ℚ)], ![(11/25:ℚ), (11/40:ℚ), (11/40:ℚ), (1/100:ℚ)], ![(11/25:ℚ), (133/400:ℚ), (79/400:ℚ), (3/100:ℚ)], ![(11/25:ℚ), (141/400:ℚ), (79/400:ℚ), (1/100:ℚ)]]
      let A : Fin 10 → Fin 3 → ℚ := ![![(314103327/1000000000:ℚ), (38695839/125000000:ℚ), (376329961/1000000000:ℚ)], ![(62324121/200000000:ℚ), (309353847/1000000000:ℚ), (94756387/250000000:ℚ)], ![(232671309/1000000000:ℚ), (77480999/200000000:ℚ), (23745231/62500000:ℚ)], ![(118511039/500000000:ℚ), (47721421/125000000:ℚ), (190603277/500000000:ℚ)], ![(3449207/15625000:ℚ), (49174327/125000000:ℚ), (48232017/125000000:ℚ)], ![(205458353/1000000000:ℚ), (198839289/500000000:ℚ), (396863069/1000000000:ℚ)], ![(288625631/1000000000:ℚ), (70726397/250000000:ℚ), (428468781/1000000000:ℚ)], ![(281464849/1000000000:ℚ), (282196833/1000000000:ℚ), (218169159/500000000:ℚ)], ![(111195039/500000000:ℚ), (69365723/200000000:ℚ), (430781307/1000000000:ℚ)], ![(102830287/500000000:ℚ), (356727639/1000000000:ℚ), (437611787/1000000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 10,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) := by
  intro x y hx hy
  constructor
  · obtain ⟨h,H⟩ := HlawkaSeamThinStrip111100Chart1.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaSeamThinStrip011Chart2.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj


#print axioms solution

