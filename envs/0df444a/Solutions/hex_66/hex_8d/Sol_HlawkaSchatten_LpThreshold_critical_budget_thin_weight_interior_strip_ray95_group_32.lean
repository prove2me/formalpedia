-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_budget_thin_weight_interior_strip_ray95_group_32
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:11:13.734292+00:00
-- url     : https://prove2.me/submissions/d2695d6f-40a1-4088-a6e1-f00ee8d521e1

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

namespace HlawkaSeamThinStrip110110Chart1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(47/100:ℚ), (229/800:ℚ), (171/800:ℚ), (3/100:ℚ)],![(48119677/200000000:ℚ), (155066151/500000000:ℚ), (449269313/1000000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (229/800:ℚ), (187/800:ℚ), (1/100:ℚ)],![(60310231/250000000:ℚ), (294478577/1000000000:ℚ), (464280499/1000000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (99/320:ℚ), (61/320:ℚ), (3/100:ℚ)],![(108157369/500000000:ℚ), (334837251/1000000000:ℚ), (448848011/1000000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (99/320:ℚ), (337/1600:ℚ), (1/100:ℚ)],![(109013427/500000000:ℚ), (317015587/1000000000:ℚ), (464957559/1000000000:ℚ)]⟩,
  ⟨![(757/1600:ℚ), (99/320:ℚ), (3/16:ℚ), (3/100:ℚ)],![(42492589/200000000:ℚ), (337638261/1000000000:ℚ), (224949397/500000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (229/800:ℚ), (31/160:ℚ), (3/100:ℚ)],![(6906031/31250000:ℚ), (312540449/1000000000:ℚ), (466466559/1000000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (229/800:ℚ), (171/800:ℚ), (1/100:ℚ)],![(55277779/250000000:ℚ), (292895779/1000000000:ℚ), (97198621/200000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (117/400:ℚ), (3/16:ℚ), (3/100:ℚ)],![(214822507/1000000000:ℚ), (159355633/500000000:ℚ), (466466227/1000000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (99/320:ℚ), (3/16:ℚ), (21/1600:ℚ)],![(39650867/200000000:ℚ), (79639913/250000000:ℚ), (483186013/1000000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (99/320:ℚ), (61/320:ℚ), (1/100:ℚ)],![(99227469/500000000:ℚ), (315577701/1000000000:ℚ), (485967361/1000000000:ℚ)]⟩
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

private def pw1 := cornerPower qLo qHi (7793157/33554432:ℚ) (988726051311,988726051330) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (59315707/33554432:ℚ) (24668976772787,24668976772940) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw2,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (455321/8388608:ℚ) (98726214043,98726214050) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (4649625/8388608:ℚ) (3924809061341,3924809061369) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (12127591/8388608:ℚ) (17936105681797,17936105681870) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (1337459/16777216:ℚ) (181557716773,181557716781) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (15439757/16777216:ℚ) (8766282224831,8766282224842) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (18114675/16777216:ℚ) (11292656871512,11292656871525) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (1128073/33554432:ℚ) (46205762674,46205762679) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (15649143/33554432:ℚ) (2985151520514,2985151520541) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (17905289/33554432:ℚ) (3695490299522,3695490299550) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (32426359/33554432:ℚ) (9472412548470,9472412548476) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw11,pw12,pw13,pw14]⟩

private def gap0Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap1Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw17 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def pw18 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def pw19 := cornerPower (2-qHi) (2-qLo) (32/57:ℚ) (7869366531100,7869366531151) (by decide +kernel)

private def pw20 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def shift_000 : Fin 3 → ℚ := ![(15996741/16777216:ℚ), (1480769/2097152:ℚ), (4585617/8388608:ℚ)]

private def mixed_000 : ℚ := (1084441/4194304:ℚ)

private def form_000 : CornerBilinear := cornerBilinearOf 1 shift_000 mixed_000

private theorem check_000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000) (cross:=mixed_000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000) (ps:=profiles) box_000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw18,pw19,pw20] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half false false

private def pw21 := cornerPower qLo qHi (497113/16777216:ℚ) (37823145184,37823145189) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (16280103/16777216:ℚ) (9534458543208,9534458543214) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (17274329/16777216:ℚ) (10473681676588,10473681676594) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw21,pw22,pw23,pw21]⟩

private def pw24 := cornerPower qLo qHi (43455/4194304:ℚ) (7152394877,7152394880) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (2140607/4194304:ℚ) (3443468048088,3443468048116) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (4150849/4194304:ℚ) (9836288598993,9836288598997) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw24,pw25,pw26,pw25]⟩

private def pw27 := cornerPower qLo qHi (47201/524288:ℚ) (220157528938,220157528946) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (477087/524288:ℚ) (8611134758207,8611134758219) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (309345/524288:ℚ) (4333537783687,4333537783715) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (214943/524288:ℚ) (2433484824281,2433484824307) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw27,pw28,pw29,pw30]⟩

private def gap2Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw31 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def pw32 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw33 := cornerPower (2-qHi) (2-qLo) (32/47:ℚ) (8525313722457,8525313722495) (by decide +kernel)

private def pw34 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def shift_0010 : Fin 3 → ℚ := ![(3180985/4194304:ℚ), (5864857/8388608:ℚ), (2233555/4194304:ℚ)]

private def mixed_0010 : ℚ := (-276497/2097152:ℚ)

private def form_0010 : CornerBilinear := cornerBilinearOf 1 shift_0010 mixed_0010

private theorem check_0010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010) (cross:=mixed_0010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010) (ps:=profiles) box_0010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw31,pw32,pw33,pw34] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_0011 : RayRectangle := box_001.half false true

private def pw35 := cornerPower qLo qHi (3113231/16777216:ℚ) (692765704720,692765704735) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (13663985/16777216:ℚ) (7222914094321,7222914094339) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw35,pw36,pw35,pw36]⟩

private def pw37 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def pw38 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw39 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def shift_0011 : Fin 3 → ℚ := ![(2591505/4194304:ℚ), (5275377/8388608:ℚ), (3290219/8388608:ℚ)]

private def mixed_0011 : ℚ := (-1729885/4194304:ℚ)

private def form_0011 : CornerBilinear := cornerBilinearOf 1 shift_0011 mixed_0011

private theorem check_0011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011) (cross:=mixed_0011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011) (ps:=profiles) box_0011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt6 pt3 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw38,pw32,pw39] (by decide +kernel) (gx:=gap2Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private theorem check_001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_split box_001 false check_0010 check_0011

private theorem check_00 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 true check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def pw40 := cornerPower qLo qHi (87871/16777216:ℚ) (2426049861,2426049864) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (33466561/16777216:ℚ) (29875576322498,29875576322721) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw40,pw40,pw40,pw41]⟩

private def pw42 := cornerPower qLo qHi (4535179/8388608:ℚ) (3772799277645,3772799277672) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (3853429/8388608:ℚ) (2914286502195,2914286502222) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (12242037/8388608:ℚ) (18205115858317,18205115858393) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw42,pw43,pw43,pw44]⟩

private def gap3Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap3 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw45 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw46 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def shift_01 : Fin 3 → ℚ := ![(2431481/8388608:ℚ), (5275377/8388608:ℚ), (1968959/4194304:ℚ)]

private def mixed_01 : ℚ := (-4531797/8388608:ℚ)

private def form_01 : CornerBilinear := cornerBilinearOf 1 shift_01 mixed_01

private theorem check_01 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01) (cross:=mixed_01)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01) (ps:=profiles) box_01 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt7 pt8 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw45,pw38,pw46] (by decide +kernel) (gx:=gap3Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private theorem check_0 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half true true

private def box_10 : RayRectangle := box_1.half false false

private def box_100 : RayRectangle := box_10.half true false

private def box_1000 : RayRectangle := box_100.half false false

private def box_10000 : RayRectangle := box_1000.half true false

private def box_100000 : RayRectangle := box_10000.half true false

private def pw47 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (201857/2097152:ℚ) (244764912777,244764912786) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (2157439/2097152:ℚ) (10459446315889,10459446315895) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (2036865/2097152:ℚ) (9548215859948,9548215859954) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw0,pw47,![pw48,pw49,pw50,pw48]⟩

private def pw51 := cornerPower qLo qHi (4352323/33554432:ℚ) (392728715595,392728715606) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (33396413/33554432:ℚ) (9925461712252,9925461712255) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (16935235/33554432:ℚ) (3383231012100,3383231012127) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (12424893/33554432:ℚ) (2070887292201,2070887292226) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw3,pw47,![pw51,pw52,pw53,pw54]⟩

private def pw55 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def gap4Cap : ℚ := 4*(pw55.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw55 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw56 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def pw57 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def pw58 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def shift_100000 : Fin 3 → ℚ := ![(3180985/4194304:ℚ), (5864857/8388608:ℚ), (208715/262144:ℚ)]

private def mixed_100000 : ℚ := (904027/1048576:ℚ)

private def form_100000 : CornerBilinear := cornerBilinearOf 1 shift_100000 mixed_100000

private theorem check_100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100000) (cross:=mixed_100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100000) (ps:=profiles) box_100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt10 pt6 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw56,pw57,pw57,pw58] (by decide +kernel) (gx:=gap1Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_100001 : RayRectangle := box_10000.half true true

private def pw59 := cornerPower qLo qHi (2217407/16777216:ℚ) (404591638893,404591638905) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (18754113/16777216:ℚ) (11930953372905,11930953372922) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (14800319/16777216:ℚ) (8197863115131,8197863115145) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw59,pw60,pw61,pw59]⟩

private def pw62 := cornerPower qLo qHi (449165/2097152:ℚ) (869571011367,869571011384) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (2172275/2097152:ℚ) (10573675684697,10573675684703) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (973453/2097152:ℚ) (2962841022857,2962841022884) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (599411/2097152:ℚ) (1373822590587,1373822590608) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw62,pw63,pw64,pw65]⟩

private def pw66 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap5Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw66.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw66 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw67 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def pw68 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def pw69 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def shift_100001 : Fin 3 → ℚ := ![(2223803/2097152:ℚ), (7882907/8388608:ℚ), (-591595/524288:ℚ)]

private def mixed_100001 : ℚ := (-1629215/1048576:ℚ)

private def form_100001 : CornerBilinear := cornerBilinearOf 1 shift_100001 mixed_100001

private theorem check_100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100001) (cross:=mixed_100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100001) (ps:=profiles) box_100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt12 pt11 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw68,pw32,pw69] (by decide +kernel) (gx:=gap1Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_10000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10000 :=
  adaptiveCornerCheck_split box_10000 true check_100000 check_100001

private def box_10001 : RayRectangle := box_1000.half true true

private def pw70 := cornerPower qLo qHi (7140335/33554432:ℚ) (860707493936,860707493953) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (43191313/33554432:ℚ) (14920576877169,14920576877212) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (23917551/33554432:ℚ) (5847334232434,5847334232458) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw70,pw71,pw72,pw70]⟩

private def pw73 := cornerPower qLo qHi (329167/1048576:ℚ) (1593943140650,1593943140673) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (1243697/1048576:ℚ) (13105964226446,13105964226472) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (195121/1048576:ℚ) (695838387249,695838387265) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw73,pw74,pw73,pw75]⟩

private def gap6Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw17.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw76 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def pw77 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (by decide +kernel)

private def pw78 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw79 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def shift_10001 : Fin 3 → ℚ := ![(6277965/8388608:ℚ), (10826637/16777216:ℚ), (206417/4194304:ℚ)]

private def mixed_10001 : ℚ := (-641183/2097152:ℚ)

private def form_10001 : CornerBilinear := cornerBilinearOf 1 shift_10001 mixed_10001

private theorem check_10001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10001) (cross:=mixed_10001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10001) (ps:=profiles) box_10001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt14 pt13 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw76,pw77,pw78,pw79] (by decide +kernel) (gx:=gap1Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_1000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1000 :=
  adaptiveCornerCheck_split box_1000 true check_10000 check_10001

private def box_1001 : RayRectangle := box_100.half false true

private def box_10010 : RayRectangle := box_1001.half true false

private def box_100100 : RayRectangle := box_10010.half false false

private def box_1001000 : RayRectangle := box_100100.half true false

private def pw80 := cornerPower qLo qHi (4410433/33554432:ℚ) (401071882728,401071882740) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (29143999/33554432:ℚ) (7998326140294,7998326140309) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (12799041/33554432:ℚ) (2170592734366,2170592734392) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (20755391/33554432:ℚ) (4670321219335,4670321219362) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw80,pw81,pw82,pw83]⟩

private def pw84 := cornerPower qLo qHi (5960431/33554432:ℚ) (646442145048,646442145063) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (31788305/33554432:ℚ) (9178698107477,9178698107485) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (10154735/33554432:ℚ) (1504096183212,1504096183234) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (19205393/33554432:ℚ) (4129726386703,4129726386730) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw15,pw47,![pw84,pw85,pw86,pw87]⟩

private def gap7Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw17.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw88 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def pw89 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def shift_1001000 : Fin 3 → ℚ := ![(2804735/4194304:ℚ), (5488607/8388608:ℚ), (328615/2097152:ℚ)]

private def mixed_1001000 : ℚ := (-218539/524288:ℚ)

private def form_1001000 : CornerBilinear := cornerBilinearOf 1 shift_1001000 mixed_1001000

private theorem check_1001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001000) (cross:=mixed_1001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001000) (ps:=profiles) box_1001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt11 pt16 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw32,pw88,pw89] (by decide +kernel) (gx:=gap7Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_1001001 : RayRectangle := box_100100.half true true

private def pw90 := cornerPower qLo qHi (8637937/33554432:ℚ) (1163907382130,1163907382150) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (33305103/33554432:ℚ) (9882484260430,9882484260434) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (16527887/33554432:ℚ) (3255160672799,3255160672826) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw90,pw91,pw90,pw92]⟩

private def pw93 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def pw94 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def shift_1001001 : Fin 3 → ℚ := ![(2429385/4194304:ℚ), (2932343/4194304:ℚ), (-423543/2097152:ℚ)]

private def mixed_1001001 : ℚ := (156811/524288:ℚ)

private def form_1001001 : CornerBilinear := cornerBilinearOf 1 shift_1001001 mixed_1001001

private theorem check_1001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001001) (cross:=mixed_1001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001001) (ps:=profiles) box_1001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt13 pt17 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw93,pw94,pw34,pw88] (by decide +kernel) (gx:=gap7Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100100 :=
  adaptiveCornerCheck_split box_100100 true check_1001000 check_1001001

private def box_100101 : RayRectangle := box_10010.half false true

private def box_1001010 : RayRectangle := box_100101.half true false

private def pw95 := cornerPower qLo qHi (253813/1048576:ℚ) (1055666431967,1055666431986) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (925835/1048576:ℚ) (8209314852207,8209314852221) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (122741/1048576:ℚ) (333758764373,333758764383) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (794763/1048576:ℚ) (6445109660041,6445109660063) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw7,pw47,![pw95,pw96,pw97,pw98]⟩

private def gap8Cap : ℚ := 4*(pw47.cert.values.hi)

private theorem gap8 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_uniform pw47 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw99 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def shift_1001010 : Fin 3 → ℚ := ![(2378275/4194304:ℚ), (5275377/8388608:ℚ), (100799/1048576:ℚ)]

private def mixed_1001010 : ℚ := (-86389/131072:ℚ)

private def form_1001010 : CornerBilinear := cornerBilinearOf 1 shift_1001010 mixed_1001010

private theorem check_1001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010) (cross:=mixed_1001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010) (ps:=profiles) box_1001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt17 pt7 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw39,pw99,pw45] (by decide +kernel) (gx:=gap8Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_1001011 : RayRectangle := box_100101.half true true

private def box_10010110 : RayRectangle := box_1001011.half false false

private def pw100 := cornerPower qLo qHi (6948911/33554432:ℚ) (824423025567,824423025584) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (30799825/33554432:ℚ) (8730453255245,8730453255256) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (22411217/33554432:ℚ) (5274492977326,5274492977352) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw47,pw47,![pw100,pw101,pw100,pw102]⟩

private def pw103 := cornerPower qLo qHi (2207353/8388608:ℚ) (1205063797938,1205063797958) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (8278407/8388608:ℚ) (9792585241566,9792585241570) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (1158777/8388608:ℚ) (433933854668,433933854680) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (5132679/8388608:ℚ) (4590446322815,4590446322842) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw47,pw15,![pw103,pw104,pw105,pw106]⟩

private def gap9Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw66.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw66 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw107 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def shift_10010110 : Fin 3 → ℚ := ![(311667/2097152:ℚ), (9923321/16777216:ℚ), (126707/262144:ℚ)]

private def mixed_10010110 : ℚ := (797005/262144:ℚ)

private def form_10010110 : CornerBilinear := cornerBilinearOf 1 shift_10010110 mixed_10010110

private theorem check_10010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010110) (cross:=mixed_10010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010110) (ps:=profiles) box_10010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt18 pt20 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw93,pw32,pw79,pw107] (by decide +kernel) (gx:=gap9Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_10010111 : RayRectangle := box_1001011.half false true

private def pw108 := cornerPower qLo qHi (160497/524288:ℚ) (1531672890412,1531672890435) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (494863/524288:ℚ) (9125177485728,9125177485737) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (29425/524288:ℚ) (104098433462,104098433468) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (363791/524288:ℚ) (5603223865249,5603223865274) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw108,pw109,pw110,pw111]⟩

private def gap10Cap : ℚ := 4*(pw55.cert.values.hi)

private theorem gap10 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_uniform pw55 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw112 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def shift_10010111 : Fin 3 → ℚ := ![(596669/1048576:ℚ), (42207/65536:ℚ), (-1645/65536:ℚ)]

private def mixed_10010111 : ℚ := (-269291/262144:ℚ)

private def form_10010111 : CornerBilinear := cornerBilinearOf 1 shift_10010111 mixed_10010111

private theorem check_10010111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010111) (cross:=mixed_10010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010111) (ps:=profiles) box_10010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt21 pt19 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw32,pw67,pw112] (by decide +kernel) (gx:=gap10Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_1001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1001011 :=
  adaptiveCornerCheck_split box_1001011 false check_10010110 check_10010111

private theorem check_100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100101 :=
  adaptiveCornerCheck_split box_100101 true check_1001010 check_1001011

private theorem check_10010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10010 :=
  adaptiveCornerCheck_split box_10010 false check_100100 check_100101

private def box_10011 : RayRectangle := box_1001.half true true

private def box_100110 : RayRectangle := box_10011.half false false

private def pw113 := cornerPower qLo qHi (12756827/33554432:ℚ) (2159256806623,2159256806648) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (37574821/33554432:ℚ) (11964545279316,11964545279334) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (4368219/33554432:ℚ) (395004556136,395004556147) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (12408997/33554432:ℚ) (2066689624234,2066689624259) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw113,pw114,pw115,pw116]⟩

private def pw117 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private def pw118 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def shift_100110 : Fin 3 → ℚ := ![(3515193/4194304:ℚ), (5789529/8388608:ℚ), (-174193/1048576:ℚ)]

private def mixed_100110 : ℚ := (-386093/524288:ℚ)

private def form_100110 : CornerBilinear := cornerBilinearOf 1 shift_100110 mixed_100110

private theorem check_100110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100110) (cross:=mixed_100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100110) (ps:=profiles) box_100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt15 pt18 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw99,pw117,pw118,pw16] (by decide +kernel) (gx:=gap7Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_100111 : RayRectangle := box_10011.half false true

private def box_1001110 : RayRectangle := box_100111.half false false

private def box_10011100 : RayRectangle := box_1001110.half true false

private def pw119 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (10754883/33554432:ℚ) (1647403448526,1647403448549) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (35382461/33554432:ℚ) (10877136934330,10877136934339) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (6560579/33554432:ℚ) (752603684582,752603684598) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (14410941/33554432:ℚ) (2619555144875,2619555144902) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw15,pw119,![pw120,pw121,pw122,pw123]⟩

private def pw124 := cornerPower qLo qHi (5982367/16777216:ℚ) (1950650873496,1950650873520) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (17086305/16777216:ℚ) (10293569295639,10293569295644) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (1788063/16777216:ℚ) (287661798274,287661798284) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (8697697/16777216:ℚ) (3530087242090,3530087242118) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw47,pw119,![pw124,pw125,pw126,pw127]⟩

private def gap11Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw17.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10011100 : Fin 3 → ℚ := ![(3942429/2097152:ℚ), (16063725/16777216:ℚ), (-1028273/1048576:ℚ)]

private def mixed_10011100 : ℚ := (-127297/32768:ℚ)

private def form_10011100 : CornerBilinear := cornerBilinearOf 1 shift_10011100 mixed_10011100

private theorem check_10011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011100) (cross:=mixed_10011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011100) (ps:=profiles) box_10011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt24 pt21 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw69,pw94,pw93,pw89] (by decide +kernel) (gx:=gap9Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_10011101 : RayRectangle := box_1001110.half true true

private def pw128 := cornerPower qLo qHi (14223827/33554432:ℚ) (2565851338899,2565851338925) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (36107821/33554432:ℚ) (11232676657902,11232676657914) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (1640915/33554432:ℚ) (83684883431,83684883436) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (15136301/33554432:ℚ) (2831592145180,2831592145208) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw47,pw3,![pw128,pw129,pw130,pw131]⟩

private def gap12Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw69.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw69 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10011101 : Fin 3 → ℚ := ![(414687/524288:ℚ), (11151357/16777216:ℚ), (-209545/1048576:ℚ)]

private def mixed_10011101 : ℚ := (-257149/262144:ℚ)

private def form_10011101 : CornerBilinear := cornerBilinearOf 1 shift_10011101 mixed_10011101

private theorem check_10011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011101) (cross:=mixed_10011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011101) (ps:=profiles) box_10011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt23 pt25 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw58,pw68,pw67,pw34] (by decide +kernel) (gx:=gap9Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_1001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1001110 :=
  adaptiveCornerCheck_split box_1001110 true check_10011100 check_10011101

private def box_1001111 : RayRectangle := box_100111.half false true

private def box_10011110 : RayRectangle := box_1001111.half true false

private def box_100111100 : RayRectangle := box_10011110.half false false

private def pw132 := cornerPower qLo qHi (9503489/33554432:ℚ) (1354102819799,1354102819820) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (32439551/33554432:ℚ) (9478521177093,9478521177099) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (3212033/33554432:ℚ) (242644767309,242644767319) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (21953791/33554432:ℚ) (5104884594214,5104884594240) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw55,pw15,![pw132,pw133,pw134,pw135]⟩

private def pw136 := cornerPower qLo qHi (12679739/33554432:ℚ) (2138612585943,2138612585968) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (33457605/33554432:ℚ) (9954301838468,9954301838471) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (2193979/33554432:ℚ) (132612450257,132612450263) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (18777541/33554432:ℚ) (3984861627222,3984861627250) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw55,pw119,![pw136,pw137,pw138,pw139]⟩

private def pw140 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw141 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap13Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw141.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw141 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw142 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def shift_100111100 : Fin 3 → ℚ := ![(456355/1048576:ℚ), (6517003/8388608:ℚ), (-560013/1048576:ℚ)]

private def mixed_100111100 : ℚ := (-1279/4096:ℚ)

private def form_100111100 : CornerBilinear := cornerBilinearOf 1 shift_100111100 mixed_100111100

private theorem check_100111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100111100) (cross:=mixed_100111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100111100) (ps:=profiles) box_100111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt25 pt27 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw99,pw57,pw56,pw142] (by decide +kernel) (gx:=gap13Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_100111101 : RayRectangle := box_10011110.half false true

private def pw143 := cornerPower qLo qHi (12976443/33554432:ℚ) (2218470306997,2218470307022) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (33160901/33554432:ℚ) (9814752093222,9814752093226) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (393531/33554432:ℚ) (8705635081,8705635085) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (20577989/33554432:ℚ) (4607210230432,4607210230459) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw7,pw119,![pw143,pw144,pw145,pw146]⟩

private def gap14Cap : ℚ := 4*(pw140.cert.values.hi)

private theorem gap14 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_uniform pw140 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw147 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def shift_100111101 : Fin 3 → ℚ := ![(-662973/1048576:ℚ), (5957339/8388608:ℚ), (-607483/2097152:ℚ)]

private def mixed_100111101 : ℚ := (471615/131072:ℚ)

private def form_100111101 : CornerBilinear := cornerBilinearOf 1 shift_100111101 mixed_100111101

private theorem check_100111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100111101) (cross:=mixed_100111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100111101) (ps:=profiles) box_100111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt28 pt22 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw99,pw32,pw66,pw147] (by decide +kernel) (gx:=gap14Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_10011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10011110 :=
  adaptiveCornerCheck_split box_10011110 false check_100111100 check_100111101

private def box_10011111 : RayRectangle := box_1001111.half true true

private def box_100111110 : RayRectangle := box_10011111.half false false

private def pw148 := cornerPower qLo qHi (15182239/33554432:ℚ) (2845225012090,2845225012117) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (35149409/33554432:ℚ) (10763802950201,10763802950209) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (502175/33554432:ℚ) (12811800543,12811800547) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (16275041/33554432:ℚ) (3176586748543,3176586748571) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw55,pw3,![pw148,pw149,pw150,pw151]⟩

private def shift_100111110 : Fin 3 → ℚ := ![(66487/65536:ℚ), (11620193/16777216:ℚ), (-648755/2097152:ℚ)]

private def mixed_100111110 : ℚ := (-243407/131072:ℚ)

private def form_100111110 : CornerBilinear := cornerBilinearOf 1 shift_100111110 mixed_100111110

private theorem check_100111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100111110) (cross:=mixed_100111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100111110) (ps:=profiles) box_100111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt26 pt28 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw20,pw66,pw18] (by decide +kernel) (gx:=gap13Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_100111111 : RayRectangle := box_10011111.half false true

private def pw152 := cornerPower qLo qHi (16626767/33554432:ℚ) (3286080793702,3286080793730) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (33704881/33554432:ℚ) (10071158570783,10071158570786) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (150449/33554432:ℚ) (1896428758,1896428761) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (16927665/33554432:ℚ) (3380834395790,3380834395818) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw152,pw153,pw154,pw155]⟩

private def shift_100111111 : Fin 3 → ℚ := ![(262209/65536:ℚ), (14751745/16777216:ℚ), (-388293/524288:ℚ)]

private def mixed_100111111 : ℚ := (-71739/8192:ℚ)

private def form_100111111 : CornerBilinear := cornerBilinearOf 1 shift_100111111 mixed_100111111

private theorem check_100111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100111111) (cross:=mixed_100111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100111111) (ps:=profiles) box_100111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt30 pt29 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw94,pw31,pw89] (by decide +kernel) (gx:=gap14Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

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

private def pw156 := cornerPower qLo qHi (13567137/33554432:ℚ) (2380646885235,2380646885261) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (53541727/33554432:ℚ) (20972790880729,20972790880837) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw156,pw157,pw156,pw156]⟩

private def pw158 := cornerPower qLo qHi (18995637/33554432:ℚ) (4058467370467,4058467370495) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (48113227/33554432:ℚ) (17703933255323,17703933255394) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (2218421/33554432:ℚ) (134961640546,134961640553) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw158,pw159,pw160,pw160]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw16.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw161 := cornerPower (2-qHi) (2-qLo) (8/13:ℚ) (8175003486338,8175003486383) (by decide +kernel)

private def shift_1010 : Fin 3 → ℚ := ![(3515545/4194304:ℚ), (13348647/16777216:ℚ), (-263647/1048576:ℚ)]

private def mixed_1010 : ℚ := (-2035491/4194304:ℚ)

private def form_1010 : CornerBilinear := cornerBilinearOf 1 shift_1010 mixed_1010

private theorem check_1010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010) (cross:=mixed_1010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010) (ps:=profiles) box_1010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt32 pt15 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw161,pw147,pw99] (by decide +kernel) (gx:=gap1Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_1011 : RayRectangle := box_101.half false true

private def box_10110 : RayRectangle := box_1011.half false false

private def pw162 := cornerPower qLo qHi (12046403/16777216:ℚ) (5915389138699,5915389138722) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (21508029/16777216:ℚ) (14824733390070,14824733390112) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (536509/16777216:ℚ) (42682966465,42682966469) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw162,pw163,pw164,pw164]⟩

private def pw165 := cornerPower (2-qHi) (2-qLo) (16/23:ℚ) (8601750288023,8601750288059) (by decide +kernel)

private def shift_10110 : Fin 3 → ℚ := ![(4844507/4194304:ℚ), (16006571/16777216:ℚ), (-5821057/8388608:ℚ)]

private def mixed_10110 : ℚ := (-1436843/1048576:ℚ)

private def form_10110 : CornerBilinear := cornerBilinearOf 1 shift_10110 mixed_10110

private theorem check_10110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10110) (cross:=mixed_10110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10110) (ps:=profiles) box_10110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt33 pt23 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw147,pw165,pw76,pw69] (by decide +kernel) (gx:=gap7Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_10111 : RayRectangle := box_1011.half false true

private def box_101110 : RayRectangle := box_10111.half true false

private def pw166 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (8897971/16777216:ℚ) (3659784437809,3659784437837) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (20462157/16777216:ℚ) (13698522273609,13698522273641) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (509363/16777216:ℚ) (39311018676,39311018681) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (3684941/16777216:ℚ) (904973900230,904973900248) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw15,pw166,![pw167,pw168,pw169,pw170]⟩

private def pw171 := cornerPower qLo qHi (5669543/8388608:ℚ) (5374419386310,5374419386336) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (9010521/8388608:ℚ) (11200281546783,11200281546794) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (621913/8388608:ℚ) (161828628074,161828628082) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (2719065/8388608:ℚ) (1676968499974,1676968499997) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw7,pw166,![pw171,pw172,pw173,pw174]⟩

private def gap16Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw16.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw175 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (by decide +kernel)

private def shift_101110 : Fin 3 → ℚ := ![(146809/262144:ℚ), (12253259/16777216:ℚ), (-1857101/4194304:ℚ)]

private def mixed_101110 : ℚ := (-506145/524288:ℚ)

private def form_101110 : CornerBilinear := cornerBilinearOf 1 shift_101110 mixed_101110

private theorem check_101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101110) (cross:=mixed_101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101110) (ps:=profiles) box_101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt35 pt31 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw107,pw175,pw56,pw34] (by decide +kernel) (gx:=gap8Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_101111 : RayRectangle := box_10111.half true true

private def pw176 := cornerPower qLo qHi (1728987/2097152:ℚ) (7364099144947,7364099144965) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (2465317/2097152:ℚ) (12922076311989,12922076312014) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (368165/2097152:ℚ) (634486359640,634486359655) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw176,pw177,pw178,pw178]⟩

private def pw179 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap17Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw179.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw179 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101111 : Fin 3 → ℚ := ![(-2310829/2097152:ℚ), (282997/524288:ℚ), (-197829/1048576:ℚ)]

private def mixed_101111 : ℚ := (327811/262144:ℚ)

private def form_101111 : CornerBilinear := cornerBilinearOf 1 shift_101111 mixed_101111

private theorem check_101111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_101111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101111) (cross:=mixed_101111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101111) (ps:=profiles) box_101111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt34 pt36 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw77,pw37,pw76] (by decide +kernel) (gx:=gap8Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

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

private def pw180 := cornerPower qLo qHi (4511149/16777216:ℚ) (1247054755998,1247054756018) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (12266067/16777216:ℚ) (6087262322705,6087262322728) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (316845/16777216:ℚ) (18523620675,18523620679) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (16460371/16777216:ℚ) (9702330680500,9702330680505) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw180,pw181,pw182,pw183]⟩

private def pw184 := cornerPower qLo qHi (6074641/16777216:ℚ) (1998553081481,1998553081505) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (12799727/16777216:ℚ) (6512331390256,6512331390278) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (216815/16777216:ℚ) (10152929419,10152929423) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (14896879/16777216:ℚ) (8282795441838,8282795441851) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw15,pw47,![pw184,pw185,pw186,pw187]⟩

private def gap18Cap : ℚ := 4*(pw47.cert.values.hi)

private theorem gap18 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_uniform pw47 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000 : Fin 3 → ℚ := ![(349617/1048576:ℚ), (5275377/8388608:ℚ), (100799/1048576:ℚ)]

private def mixed_1100000 : ℚ := (-615715/262144:ℚ)

private def form_1100000 : CornerBilinear := cornerBilinearOf 1 shift_1100000 mixed_1100000

private theorem check_1100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000) (cross:=mixed_1100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000) (ps:=profiles) box_1100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt19 pt38 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw69,pw78,pw37,pw32] (by decide +kernel) (gx:=gap18Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_1100001 : RayRectangle := box_110000.half true true

private def pw188 := cornerPower qLo qHi (14763601/33554432:ℚ) (2721883839741,2721883839768) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (27179439/33554432:ℚ) (7160791480932,7160791480951) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (2013615/33554432:ℚ) (115753702495,115753702502) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw188,pw189,pw190,pw189]⟩

private def shift_1100001 : Fin 3 → ℚ := ![(631565/4194304:ℚ), (42207/65536:ℚ), (-1645/65536:ℚ)]

private def mixed_1100001 : ℚ := (-464527/524288:ℚ)

private def form_1100001 : CornerBilinear := cornerBilinearOf 1 shift_1100001 mixed_1100001

private theorem check_1100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100001) (cross:=mixed_1100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100001) (ps:=profiles) box_1100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt22 pt39 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw39,pw66,pw78] (by decide +kernel) (gx:=gap18Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_110000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110000 :=
  adaptiveCornerCheck_split box_110000 true check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half false true

private def pw191 := cornerPower qLo qHi (13696829/33554432:ℚ) (2416817001824,2416817001850) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (19857603/33554432:ℚ) (4354206089783,4354206089810) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (3080387/33554432:ℚ) (227072575474,227072575483) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (36634819/33554432:ℚ) (11493625994441,11493625994455) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw191,pw192,pw193,pw194]⟩

private def pw195 := cornerPower qLo qHi (275391/524288:ℚ) (3604230096790,3604230096818) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (379969/524288:ℚ) (6003268483888,6003268483912) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (117825/524288:ℚ) (938463418381,938463418398) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (511041/524288:ℚ) (9602503011527,9602503011532) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw195,pw196,pw197,pw198]⟩

private def pw199 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def shift_110001 : Fin 3 → ℚ := ![(-480227/4194304:ℚ), (12429449/16777216:ℚ), (-3360107/4194304:ℚ)]

private def mixed_110001 : ℚ := (453277/262144:ℚ)

private def form_110001 : CornerBilinear := cornerBilinearOf 1 shift_110001 mixed_110001

private theorem check_110001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110001) (cross:=mixed_110001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110001) (ps:=profiles) box_110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt40 pt41 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw199,pw17,pw20] (by decide +kernel) (gx:=gap6Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_11000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11000 :=
  adaptiveCornerCheck_split box_11000 false check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half true true

private def box_110010 : RayRectangle := box_11001.half false false

private def box_1100100 : RayRectangle := box_110010.half false false

private def box_11001000 : RayRectangle := box_1100100.half true false

private def pw200 := cornerPower qLo qHi (3141379/8388608:ℚ) (2108158389033,2108158389058) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (7344381/8388608:ℚ) (8100142563046,8100142563060) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (4349/8388608:ℚ) (62075740,62075743) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (6295805/8388608:ℚ) (6345304120031,6345304120053) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw47,pw15,![pw200,pw201,pw202,pw203]⟩

private def pw204 := cornerPower qLo qHi (483377/1048576:ℚ) (2930589778101,2930589778128) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (958415/1048576:ℚ) (8671876037603,8671876037614) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (40911/1048576:ℚ) (58501703963,58501703968) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (696271/1048576:ℚ) (5225879870739,5225879870764) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw47,pw119,![pw204,pw205,pw206,pw207]⟩

private def shift_11001000 : Fin 3 → ℚ := ![(99635/1048576:ℚ), (5957339/8388608:ℚ), (-607483/2097152:ℚ)]

private def mixed_11001000 : ℚ := (-197913/262144:ℚ)

private def form_11001000 : CornerBilinear := cornerBilinearOf 1 shift_11001000 mixed_11001000

private theorem check_11001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11001000) (cross:=mixed_11001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11001000) (ps:=profiles) box_11001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt29 pt43 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw32,pw141,pw112] (by decide +kernel) (gx:=gap4Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_11001001 : RayRectangle := box_1100100.half true true

private def box_110010010 : RayRectangle := box_11001001.half false false

private def pw208 := cornerPower qLo qHi (7188685/16777216:ℚ) (2609889688343,2609889688370) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (15879987/16777216:ℚ) (9165735828220,9165735828229) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (151347/16777216:ℚ) (5743202653,5743202656) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (10637107/16777216:ℚ) (4856704471263,4856704471290) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw55,pw119,![pw208,pw209,pw210,pw211]⟩

private def pw212 := cornerPower qLo qHi (8639823/16777216:ℚ) (3492930566821,3492930566849) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (16526001/16777216:ℚ) (9763715888944,9763715888949) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (797361/16777216:ℚ) (79981903902,79981903907) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (9185969/16777216:ℚ) (3849300895016,3849300895044) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw55,pw3,![pw212,pw213,pw214,pw215]⟩

private def gap19Cap : ℚ := 4*(pw140.cert.values.hi)

private theorem gap19 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_uniform pw140 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_110010010 : Fin 3 → ℚ := ![(-2596495/1048576:ℚ), (14751745/16777216:ℚ), (-388293/524288:ℚ)]

private def mixed_110010010 : ℚ := (46753/8192:ℚ)

private def form_110010010 : CornerBilinear := cornerBilinearOf 1 shift_110010010 mixed_110010010

private theorem check_110010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110010010) (cross:=mixed_110010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110010010) (ps:=profiles) box_110010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt31 pt45 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw57,pw141,pw142] (by decide +kernel) (gx:=gap19Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_110010011 : RayRectangle := box_11001001.half false true

private def pw216 := cornerPower qLo qHi (17955277/33554432:ℚ) (3711855820142,3711855820170) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (32376371/33554432:ℚ) (9449278519888,9449278519895) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (3016243/33554432:ℚ) (219623993910,219623993918) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (19793459/33554432:ℚ) (4331934741976,4331934742004) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw47,pw3,![pw216,pw217,pw218,pw219]⟩

private def gap20Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw141.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw141 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110010011 : Fin 3 → ℚ := ![(-1287307/1048576:ℚ), (13442557/16777216:ℚ), (-1220187/2097152:ℚ)]

private def mixed_110010011 : ℚ := (415063/131072:ℚ)

private def form_110010011 : CornerBilinear := cornerBilinearOf 1 shift_110010011 mixed_110010011

private theorem check_110010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110010011) (cross:=mixed_110010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110010011) (ps:=profiles) box_110010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt46 pt44 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw32,pw31,pw107] (by decide +kernel) (gx:=gap20Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_11001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11001001 :=
  adaptiveCornerCheck_split box_11001001 false check_110010010 check_110010011

private theorem check_1100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1100100 :=
  adaptiveCornerCheck_split box_1100100 true check_11001000 check_11001001

private def box_1100101 : RayRectangle := box_110010.half false true

private def pw220 := cornerPower qLo qHi (19463787/33554432:ℚ) (4218136508172,4218136508199) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (30867861/33554432:ℚ) (8761039539523,8761039539533) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (5702037/33554432:ℚ) (602591338604,602591338618) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (22479253/33554432:ℚ) (5299894416634,5299894416660) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw220,pw221,pw222,pw223]⟩

private def shift_1100101 : Fin 3 → ℚ := ![(-197627/524288:ℚ), (12489121/16777216:ℚ), (-235629/524288:ℚ)]

private def mixed_1100101 : ℚ := (689575/524288:ℚ)

private def form_1100101 : CornerBilinear := cornerBilinearOf 1 shift_1100101 mixed_1100101

private theorem check_1100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1100101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100101) (cross:=mixed_1100101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100101) (ps:=profiles) box_1100101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt47 pt40 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw39,pw37,pw199] (by decide +kernel) (gx:=gap5Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_110010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110010 :=
  adaptiveCornerCheck_split box_110010 false check_1100100 check_1100101

private def box_110011 : RayRectangle := box_11001.half false true

private def pw224 := cornerPower qLo qHi (11002723/16777216:ℚ) (5123935096575,5123935096601) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (14163101/16777216:ℚ) (7645532023350,7645532023366) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (5774493/16777216:ℚ) (1844317986555,1844317986579) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw224,pw225,pw226,pw225]⟩

private def shift_110011 : Fin 3 → ℚ := ![(1013117/4194304:ℚ), (2473747/4194304:ℚ), (-412823/2097152:ℚ)]

private def mixed_110011 : ℚ := (79941/262144:ℚ)

private def form_110011 : CornerBilinear := cornerBilinearOf 1 shift_110011 mixed_110011

private theorem check_110011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110011) (cross:=mixed_110011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110011) (ps:=profiles) box_110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt48 pt42 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw142,pw38,pw69,pw32] (by decide +kernel) (gx:=gap6Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_11001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11001 :=
  adaptiveCornerCheck_split box_11001 false check_110010 check_110011

private theorem check_1100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1100 :=
  adaptiveCornerCheck_split box_1100 true check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half false true

private def pw227 := cornerPower qLo qHi (13241431/16777216:ℚ) (6872103161670,6872103161690) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (11924393/16777216:ℚ) (5820710916384,5820710916408) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (20313001/16777216:ℚ) (13540596073967,13540596073997) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw227,pw228,pw228,pw229]⟩

private def gap21Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap21 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw230 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def shift_1101 : Fin 3 → ℚ := ![(3944721/8388608:ℚ), (3762137/8388608:ℚ), (7095/524288:ℚ)]

private def mixed_1101 : ℚ := (-33529/4194304:ℚ)

private def form_1101 : CornerBilinear := cornerBilinearOf 1 shift_1101 mixed_1101

private theorem check_1101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1101) (cross:=mixed_1101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1101) (ps:=profiles) box_1101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt49 pt9 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw199,pw230,pw147,pw33] (by decide +kernel) (gx:=gap15Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110 :=
  adaptiveCornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half true true

private def box_1110 : RayRectangle := box_111.half false false

private def box_11100 : RayRectangle := box_1110.half false false

private def box_111000 : RayRectangle := box_11100.half true false

private def box_1110000 : RayRectangle := box_111000.half false false

private def box_11100000 : RayRectangle := box_1110000.half true false

private def box_111000000 : RayRectangle := box_11100000.half false false

private def pw231 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (19759535/33554432:ℚ) (4320173086742,4320173086769) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (34766417/33554432:ℚ) (10578506099982,10578506099989) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (1211985/33554432:ℚ) (51770652456,51770652461) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (13794897/33554432:ℚ) (2444300858083,2444300858110) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw7,pw231,![pw232,pw233,pw234,pw235]⟩

private def pw236 := cornerPower qLo qHi (20237621/33554432:ℚ) (4487013723911,4487013723939) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (34288331/33554432:ℚ) (10348872302437,10348872302443) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (2831051/33554432:ℚ) (198638662398,198638662406) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (15413963/33554432:ℚ) (2914360521136,2914360521164) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw55,pw231,![pw236,pw237,pw238,pw239]⟩

private def gap22Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw16.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111000000 : Fin 3 → ℚ := ![(-303475/1048576:ℚ), (12681521/16777216:ℚ), (-32363/65536:ℚ)]

private def mixed_111000000 : ℚ := (174793/131072:ℚ)

private def form_111000000 : CornerBilinear := cornerBilinearOf 1 shift_111000000 mixed_111000000

private theorem check_111000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111000000) (cross:=mixed_111000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111000000) (ps:=profiles) box_111000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt51 pt46 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw89,pw94,pw31,pw18] (by decide +kernel) (gx:=gap19Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private def box_111000001 : RayRectangle := box_11100000.half false true

private def pw240 := cornerPower qLo qHi (20984431/33554432:ℚ) (4752270189813,4752270189839) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (33541521/33554432:ℚ) (9993902102778,9993902102781) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (4181393/33554432:ℚ) (368565010202,368565010213) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (16764305/33554432:ℚ) (3329268526148,3329268526176) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw47,pw231,![pw240,pw241,pw242,pw243]⟩

private def shift_111000001 : Fin 3 → ℚ := ![(657661/1048576:ℚ), (11720385/16777216:ℚ), (-197411/524288:ℚ)]

private def mixed_111000001 : ℚ := (-71179/131072:ℚ)

private def form_111000001 : CornerBilinear := cornerBilinearOf 1 shift_111000001 mixed_111000001

private theorem check_111000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111000001) (cross:=mixed_111000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111000001) (ps:=profiles) box_111000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt52 pt47 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw142,pw57,pw66,pw88] (by decide +kernel) (gx:=gap20Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private theorem check_11100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100000 :=
  adaptiveCornerCheck_split box_11100000 false check_111000000 check_111000001

private def box_11100001 : RayRectangle := box_1110000.half true true

private def pw244 := cornerPower qLo qHi (24316267/33554432:ℚ) (6002584163795,6002584163819) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (34403989/33554432:ℚ) (10404254400232,10404254400238) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (5043861/33554432:ℚ) (496131511704,496131511717) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (13432469/33554432:ℚ) (2343302461547,2343302461573) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw47,pw166,![pw244,pw245,pw246,pw247]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw89.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw89 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11100001 : Fin 3 → ℚ := ![(2938251/2097152:ℚ), (5805433/8388608:ℚ), (-821485/2097152:ℚ)]

private def mixed_11100001 : ℚ := (-413199/262144:ℚ)

private def form_11100001 : CornerBilinear := cornerBilinearOf 1 shift_11100001 mixed_11100001

private theorem check_11100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11100001) (cross:=mixed_11100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11100001) (ps:=profiles) box_11100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt51 pt36 pt53 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw179,pw20,pw56,pw16] (by decide +kernel) (gx:=gap4Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private theorem check_1110000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110000 :=
  adaptiveCornerCheck_split box_1110000 true check_11100000 check_11100001

private def box_1110001 : RayRectangle := box_111000.half false true

private def box_11100010 : RayRectangle := box_1110001.half true false

private def pw248 := cornerPower qLo qHi (5429447/8388608:ℚ) (5018179777137,5018179777164) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (8202041/8388608:ℚ) (9649796231942,9649796231948) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (1910585/8388608:ℚ) (958571006271,958571006290) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (5056313/8388608:ℚ) (4482667882520,4482667882547) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw15,pw231,![pw248,pw249,pw250,pw251]⟩

private def shift_11100010 : Fin 3 → ℚ := ![(-1255985/1048576:ℚ), (15547677/16777216:ℚ), (-1707155/2097152:ℚ)]

private def mixed_11100010 : ℚ := (775153/262144:ℚ)

private def form_11100010 : CornerBilinear := cornerBilinearOf 1 shift_11100010 mixed_11100010

private theorem check_11100010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11100010) (cross:=mixed_11100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11100010) (ps:=profiles) box_11100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt53 pt48 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw142,pw32,pw17,pw107] (by decide +kernel) (gx:=gap5Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private def box_11100011 : RayRectangle := box_1110001.half true true

private def pw252 := cornerPower qLo qHi (12275787/16777216:ℚ) (6094909524940,6094909524963) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (17084341/16777216:ℚ) (10291694026046,10291694026051) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (4501429/16777216:ℚ) (1242798676336,1242798676356) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (8695733/16777216:ℚ) (3528823923302,3528823923330) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw15,pw166,![pw252,pw253,pw254,pw255]⟩

private def shift_11100011 : Fin 3 → ℚ := ![(-1126455/2097152:ℚ), (3918893/4194304:ℚ), (-866367/1048576:ℚ)]

private def mixed_11100011 : ℚ := (249025/131072:ℚ)

private def form_11100011 : CornerBilinear := cornerBilinearOf 1 shift_11100011 mixed_11100011

private theorem check_11100011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11100011) (cross:=mixed_11100011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11100011) (ps:=profiles) box_11100011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt53 pt54 pt55 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw179,pw57,pw93,pw89] (by decide +kernel) (gx:=gap5Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private theorem check_1110001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110001 :=
  adaptiveCornerCheck_split box_1110001 true check_11100010 check_11100011

private theorem check_111000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111000 :=
  adaptiveCornerCheck_split box_111000 false check_1110000 check_1110001

private def box_111001 : RayRectangle := box_11100.half true true

private def box_1110010 : RayRectangle := box_111001.half false false

private def pw256 := cornerPower qLo qHi (14554157/16777216:ℚ) (7982809450698,7982809450714) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (19000275/16777216:ℚ) (12180114164748,12180114164767) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (4320211/16777216:ℚ) (1164438132511,1164438132531) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw47,pw0,![pw256,pw257,pw258,pw258]⟩

private def shift_1110010 : Fin 3 → ℚ := ![(-60831/1048576:ℚ), (282997/524288:ℚ), (-197829/1048576:ℚ)]

private def mixed_1110010 : ℚ := (193573/524288:ℚ)

private def form_1110010 : CornerBilinear := cornerBilinearOf 1 shift_1110010 mixed_1110010

private theorem check_1110010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110010) (cross:=mixed_1110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110010) (ps:=profiles) box_1110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt37 pt54 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw230,pw117,pw93,pw99] (by decide +kernel) (gx:=gap4Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_1110011 : RayRectangle := box_111001.half false true

private def pw259 := cornerPower qLo qHi (15215977/16777216:ℚ) (8565758127909,8565758127921) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (18338455/16777216:ℚ) (11514563123956,11514563123970) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (5755543/16777216:ℚ) (1834734293175,1834734293199) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw259,pw260,pw261,pw261]⟩

private def pw262 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private def shift_1110011 : Fin 3 → ℚ := ![(1281711/524288:ℚ), (1903699/8388608:ℚ), (245295/2097152:ℚ)]

private def mixed_1110011 : ℚ := (-1088333/524288:ℚ)

private def form_1110011 : CornerBilinear := cornerBilinearOf 1 shift_1110011 mixed_1110011

private theorem check_1110011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110011) (cross:=mixed_1110011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110011) (ps:=profiles) box_1110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt54 pt57 pt56 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw38,pw262,pw76,pw34] (by decide +kernel) (gx:=gap5Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private theorem check_111001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111001 :=
  adaptiveCornerCheck_split box_111001 false check_1110010 check_1110011

private theorem check_11100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100 :=
  adaptiveCornerCheck_split box_11100 true check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half false true

private def box_111010 : RayRectangle := box_11101.half true false

private def box_1110100 : RayRectangle := box_111010.half true false

private def pw263 := cornerPower qLo qHi (24173803/33554432:ℚ) (5946939946897,5946939946921) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (30352149/33554432:ℚ) (8530182571054,8530182571066) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (13574933/33554432:ℚ) (2382815440889,2382815440915) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (26157845/33554432:ℚ) (6738908925912,6738908925933) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw3,pw231,![pw263,pw264,pw265,pw266]⟩

private def shift_1110100 : Fin 3 → ℚ := ![(1310069/4194304:ℚ), (2303417/4194304:ℚ), (-242493/2097152:ℚ)]

private def mixed_1110100 : ℚ := (21411/131072:ℚ)

private def form_1110100 : CornerBilinear := cornerBilinearOf 1 shift_1110100 mixed_1110100

private theorem check_1110100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110100) (cross:=mixed_1110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110100) (ps:=profiles) box_1110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt55 pt49 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw179,pw32,pw99,pw230] (by decide +kernel) (gx:=gap6Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private def box_1110101 : RayRectangle := box_111010.half true true

private def box_11101010 : RayRectangle := box_1110101.half false false

private def pw267 := cornerPower qLo qHi (11496067/16777216:ℚ) (5492824711327,5492824711352) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (15766909/16777216:ℚ) (9062505344708,9062505344717) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (5281149/16777216:ℚ) (1600893111873,1600893111895) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (11572605/16777216:ℚ) (5550899367174,5550899367199) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw119,pw231,![pw267,pw268,pw269,pw270]⟩

private def pw271 := cornerPower qLo qHi (12836439/16777216:ℚ) (6541961062682,6541961062703) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (16523689/16777216:ℚ) (9761550996081,9761550996085) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (6037929/16777216:ℚ) (1979443414374,1979443414399) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (10232233/16777216:ℚ) (4566990783227,4566990783254) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw119,pw166,![pw271,pw272,pw273,pw274]⟩

private def shift_11101010 : Fin 3 → ℚ := ![(14399/524288:ℚ), (6653735/8388608:ℚ), (-521359/1048576:ℚ)]

private def mixed_11101010 : ℚ := (76521/131072:ℚ)

private def form_11101010 : CornerBilinear := cornerBilinearOf 1 shift_11101010 mixed_11101010

private theorem check_11101010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101010) (cross:=mixed_11101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101010) (ps:=profiles) box_11101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt55 pt56 pt60 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw112,pw57,pw69,pw147] (by decide +kernel) (gx:=gap11Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private def box_11101011 : RayRectangle := box_1110101.half false true

private def pw275 := cornerPower qLo qHi (13166037/16777216:ℚ) (6810189554449,6810189554470) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (16194091/16777216:ℚ) (9454742668174,9454742668181) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (7805483/16777216:ℚ) (2973617346082,2973617346110) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (11999787/16777216:ℚ) (5879149167420,5879149167444) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw3,pw166,![pw275,pw276,pw277,pw278]⟩

private def shift_11101011 : Fin 3 → ℚ := ![(-848441/1048576:ℚ), (2321363/2097152:ℚ), (-2151011/2097152:ℚ)]

private def mixed_11101011 : ℚ := (522473/262144:ℚ)

private def form_11101011 : CornerBilinear := cornerBilinearOf 1 shift_11101011 mixed_11101011

private theorem check_11101011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101011) (cross:=mixed_11101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101011) (ps:=profiles) box_11101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt60 pt61 pt59 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw199,pw32,pw118,pw112] (by decide +kernel) (gx:=gap12Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private theorem check_1110101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110101 :=
  adaptiveCornerCheck_split box_1110101 false check_11101010 check_11101011

private theorem check_111010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111010 :=
  adaptiveCornerCheck_split box_111010 true check_1110100 check_1110101

private def box_111011 : RayRectangle := box_11101.half true true

private def box_1110110 : RayRectangle := box_111011.half true false

private def box_11101100 : RayRectangle := box_1110110.half false false

private def pw279 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (1756255/2097152:ℚ) (7549023679071,7549023679089) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (2175905/2097152:ℚ) (10601694447854,10601694447861) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (603041/2097152:ℚ) (1387032489166,1387032489187) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (865185/2097152:ℚ) (2457812501932,2457812501958) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw15,pw279,![pw280,pw281,pw282,pw283]⟩

private def pw284 := cornerPower qLo qHi (28983351/33554432:ℚ) (7928560272390,7928560272406) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (33931209/33554432:ℚ) (10178556336373,10178556336377) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (12959689/33554432:ℚ) (2213932234822,2213932234848) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (17153993/33554432:ℚ) (3452758759555,3452758759583) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw119,pw279,![pw284,pw285,pw286,pw287]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw179.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw179 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11101100 : Fin 3 → ℚ := ![(-226175/1048576:ℚ), (9307841/8388608:ℚ), (-481855/524288:ℚ)]

private def mixed_11101100 : ℚ := (238033/262144:ℚ)

private def form_11101100 : CornerBilinear := cornerBilinearOf 1 shift_11101100 mixed_11101100

private theorem check_11101100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101100) (cross:=mixed_11101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101100) (ps:=profiles) box_11101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt56 pt63 pt61 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw230,pw94,pw99,pw89] (by decide +kernel) (gx:=gap11Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_11101101 : RayRectangle := box_1110110.half false true

private def pw288 := cornerPower qLo qHi (29042357/33554432:ℚ) (7954159057418,7954159057433) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (33872203/33554432:ℚ) (10150516142248,10150516142253) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (17094987/33554432:ℚ) (3433953522435,3433953522463) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (21289291/33554432:ℚ) (4862160945177,4862160945203) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw3,pw279,![pw288,pw289,pw290,pw291]⟩

private def shift_11101101 : Fin 3 → ℚ := ![(-135199/131072:ℚ), (2968523/2097152:ℚ), (-3013891/2097152:ℚ)]

private def mixed_11101101 : ℚ := (300095/131072:ℚ)

private def form_11101101 : CornerBilinear := cornerBilinearOf 1 shift_11101101 mixed_11101101

private theorem check_11101101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101101) (cross:=mixed_11101101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101101) (ps:=profiles) box_11101101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt61 pt64 pt62 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw230,pw57,pw34,pw147] (by decide +kernel) (gx:=gap12Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_1110110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110110 :=
  adaptiveCornerCheck_split box_1110110 false check_11101100 check_11101101

private def box_1110111 : RayRectangle := box_111011.half true true

private def pw292 := cornerPower qLo qHi (8207409/8388608:ℚ) (9659808000996,9659808001001) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (8569807/8388608:ℚ) (10344518021050,10344518021055) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (4375503/8388608:ℚ) (3564441286532,3564441286560) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw292,pw293,pw294,pw294]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw230.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw230 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1110111 : Fin 3 → ℚ := ![(6719931/2097152:ℚ), (-530663/2097152:ℚ), (1220683/2097152:ℚ)]

private def mixed_1110111 : ℚ := (-1455405/524288:ℚ)

private def form_1110111 : CornerBilinear := cornerBilinearOf 1 shift_1110111 mixed_1110111

private theorem check_1110111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110111) (cross:=mixed_1110111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110111) (ps:=profiles) box_1110111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt63 pt58 pt65 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw32,pw20,pw34,pw142] (by decide +kernel) (gx:=gap6Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private theorem check_111011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111011 :=
  adaptiveCornerCheck_split box_111011 true check_1110110 check_1110111

private theorem check_11101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101 :=
  adaptiveCornerCheck_split box_11101 true check_111010 check_111011

private theorem check_1110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110 :=
  adaptiveCornerCheck_split box_1110 false check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def pw295 := cornerPower qLo qHi (15302889/16777216:ℚ) (8643434523386,8643434523398) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (14057239/16777216:ℚ) (7555155217676,7555155217693) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (18251543/16777216:ℚ) (11428189599950,11428189599964) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw0,pw166,![pw295,pw296,pw296,pw297]⟩

private def pw298 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (by decide +kernel)

private def shift_11110 : Fin 3 → ℚ := ![(437971/1048576:ℚ), (4154933/8388608:ℚ), (-84009/1048576:ℚ)]

private def mixed_11110 : ℚ := (3183/32768:ℚ)

private def form_11110 : CornerBilinear := cornerBilinearOf 1 shift_11110 mixed_11110

private theorem check_11110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11110) (cross:=mixed_11110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11110) (ps:=profiles) box_11110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt62 pt50 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw38,pw39,pw45,pw298] (by decide +kernel) (gx:=gap15Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half false false

private def box_1111100 : RayRectangle := box_111110.half true false

private def box_11111000 : RayRectangle := box_1111100.half false false

private def pw299 := cornerPower qLo qHi (27428709/33554432:ℚ) (7265160470152,7265160470171) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (31291547/33554432:ℚ) (8952398555734,8952398555744) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (18708635/33554432:ℚ) (3961709870671,3961709870699) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (27097243/33554432:ℚ) (7126498460330,7126498460349) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw231,pw166,![pw299,pw300,pw301,pw302]⟩

private def pw303 := cornerPower qLo qHi (14933135/16777216:ℚ) (8314768888871,8314768888885) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (16524145/16777216:ℚ) (9761977967844,9761977967848) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (10232689/16777216:ℚ) (4567313371971,4567313371998) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (12329841/16777216:ℚ) (6137501067431,6137501067454) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw231,pw279,![pw303,pw304,pw305,pw306]⟩

private def shift_11111000 : Fin 3 → ℚ := ![(-635815/2097152:ℚ), (4409677/4194304:ℚ), (-1704019/2097152:ℚ)]

private def mixed_11111000 : ℚ := (136361/131072:ℚ)

private def form_11111000 : CornerBilinear := cornerBilinearOf 1 shift_11111000 mixed_11111000

private theorem check_11111000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111000) (cross:=mixed_11111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111000) (ps:=profiles) box_11111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt62 pt65 pt68 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw78,pw57,pw89,pw199] (by decide +kernel) (gx:=gap22Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_11111001 : RayRectangle := box_1111100.half false true

private def pw307 := cornerPower qLo qHi (7118699/8388608:ℚ) (7709197643739,7709197643756) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (7561365/8388608:ℚ) (8482708051447,8482708051459) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (5464213/8388608:ℚ) (5069203978341,5069203978367) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw166,pw166,![pw307,pw308,pw309,pw308]⟩

private def pw310 := cornerPower qLo qHi (30607279/33554432:ℚ) (8644106398935,8644106398946) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (32307281/33554432:ℚ) (9417338628195,9417338628202) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (23918673/33554432:ℚ) (5847769001881,5847769001905) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (28112977/33554432:ℚ) (7554515915373,7554515915391) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw166,pw279,![pw310,pw311,pw312,pw313]⟩

private def shift_11111001 : Fin 3 → ℚ := ![(-779403/2097152:ℚ), (2294581/2097152:ℚ), (-1865799/2097152:ℚ)]

private def mixed_11111001 : ℚ := (152539/131072:ℚ)

private def form_11111001 : CornerBilinear := cornerBilinearOf 1 shift_11111001 mixed_11111001

private theorem check_11111001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11111001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111001) (cross:=mixed_11111001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111001) (ps:=profiles) box_11111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt68 pt69 pt70 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw38,pw32,pw147,pw78] (by decide +kernel) (gx:=gap23Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_1111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1111100 :=
  adaptiveCornerCheck_split box_1111100 false check_11111000 check_11111001

private def box_1111101 : RayRectangle := box_111110.half true true

private def box_11111010 : RayRectangle := box_1111101.half false false

private def pw314 := cornerPower qLo qHi (33427267/33554432:ℚ) (9939999512057,9939999512061) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (33681597/33554432:ℚ) (10060133650682,10060133650685) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (21098685/33554432:ℚ) (4793345879582,4793345879609) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw231,pw0,![pw314,pw315,pw316,pw316]⟩

private def shift_11111010 : Fin 3 → ℚ := ![(-310735/2097152:ℚ), (1492335/1048576:ℚ), (-2595255/2097152:ℚ)]

private def mixed_11111010 : ℚ := (113141/131072:ℚ)

private def form_11111010 : CornerBilinear := cornerBilinearOf 1 shift_11111010 mixed_11111010

private theorem check_11111010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111010) (cross:=mixed_11111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111010) (ps:=profiles) box_11111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt65 pt66 pt69 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw32,pw57,pw142,pw179] (by decide +kernel) (gx:=gap22Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private def box_11111011 : RayRectangle := box_1111101.half false true

private def pw317 := cornerPower qLo qHi (33475571/33554432:ℚ) (9962775176667,9962775176670) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (33633293/33554432:ℚ) (10037276035351,10037276035354) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (25244685/33554432:ℚ) (6369868051181,6369868051203) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw166,pw0,![pw317,pw318,pw319,pw319]⟩

private def shift_11111011 : Fin 3 → ℚ := ![(-436599/262144:ℚ), (39787645/16777216:ℚ), (-2463685/1048576:ℚ)]

private def mixed_11111011 : ℚ := (692705/262144:ℚ)

private def form_11111011 : CornerBilinear := cornerBilinearOf 1 shift_11111011 mixed_11111011

private theorem check_11111011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111011) (cross:=mixed_11111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111011) (ps:=profiles) box_11111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt69 pt72 pt71 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw32,pw57,pw112,pw45] (by decide +kernel) (gx:=gap23Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private theorem check_1111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1111101 :=
  adaptiveCornerCheck_split box_1111101 false check_11111010 check_11111011

private theorem check_111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111110 :=
  adaptiveCornerCheck_split box_111110 true check_1111100 check_1111101

private def box_111111 : RayRectangle := box_11111.half false true

private def box_1111110 : RayRectangle := box_111111.half true false

private def pw320 := cornerPower qLo qHi (16328435/16777216:ℚ) (9579360930311,9579360930316) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (15128845/16777216:ℚ) (8488145199157,8488145199170) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (17225997/16777216:ℚ) (10427273312474,10427273312480) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw0,pw279,![pw320,pw321,pw321,pw322]⟩

private def shift_1111110 : Fin 3 → ℚ := ![(24609/65536:ℚ), (4477651/8388608:ℚ), (-17469/131072:ℚ)]

private def mixed_1111110 : ℚ := (81391/524288:ℚ)

private def form_1111110 : CornerBilinear := cornerBilinearOf 1 shift_1111110 mixed_1111110

private theorem check_1111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111110) (cross:=mixed_1111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111110) (ps:=profiles) box_1111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt70 pt71 pt67 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw32,pw39,pw78,pw20] (by decide +kernel) (gx:=gap17Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_1111111 : RayRectangle := box_111111.half true true

private def box_11111110 : RayRectangle := box_1111111.half false false

private def pw323 := cornerPower qLo qHi (31607795/33554432:ℚ) (9096225162378,9096225162387) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (31306765/33554432:ℚ) (8959300170462,8959300170472) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (27112461/33554432:ℚ) (7132842983483,7132842983502) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw279,pw279,![pw323,pw324,pw325,pw324]⟩

private def pw326 := cornerPower qLo qHi (33833737/33554432:ℚ) (10132252120954,10132252120958) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (33275127/33554432:ℚ) (9868390279924,9868390279928) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (29080823/33554432:ℚ) (7970863293002,7970863293017) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw279,pw0,![pw326,pw327,pw328,pw328]⟩

private def shift_11111110 : Fin 3 → ℚ := ![(-1699907/1048576:ℚ), (39229777/16777216:ℚ), (-578155/262144:ℚ)]

private def mixed_11111110 : ℚ := (321175/131072:ℚ)

private def form_11111110 : CornerBilinear := cornerBilinearOf 1 shift_11111110 mixed_11111110

private theorem check_11111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111110) (cross:=mixed_11111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111110) (ps:=profiles) box_11111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt71 pt73 pt75 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw57,pw57,pw230,pw38] (by decide +kernel) (gx:=gap24Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private def box_11111111 : RayRectangle := box_1111111.half false true

private def pw329 := cornerPower qLo qHi (8675343/8388608:ℚ) (10547154512249,10547154512256) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (8101873/8388608:ℚ) (9463678605749,9463678605756) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw329,pw330,pw330,pw330]⟩

private def shift_11111111 : Fin 3 → ℚ := ![(-222003/2097152:ℚ), (4246275/4194304:ℚ), (-699435/1048576:ℚ)]

private def mixed_11111111 : ℚ := (2835/4096:ℚ)

private def form_11111111 : CornerBilinear := cornerBilinearOf 1 shift_11111111 mixed_11111111

private theorem check_11111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111111) (cross:=mixed_11111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111111) (ps:=profiles) box_11111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt75 pt76 pt74 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw94,pw32,pw39,pw57] (by decide +kernel) (gx:=gap25Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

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

def weights : Fin 10 → Fin 4 → ℚ := ![![(47/100:ℚ), (229/800:ℚ), (171/800:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (229/800:ℚ), (187/800:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (99/320:ℚ), (61/320:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (99/320:ℚ), (337/1600:ℚ), (1/100:ℚ)], ![(757/1600:ℚ), (99/320:ℚ), (3/16:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (229/800:ℚ), (31/160:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (229/800:ℚ), (171/800:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (117/400:ℚ), (3/16:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (99/320:ℚ), (3/16:ℚ), (21/1600:ℚ)], ![(49/100:ℚ), (99/320:ℚ), (61/320:ℚ), (1/100:ℚ)]]

def coeffs : Fin 10 → Fin 3 → ℚ := ![![(48119677/200000000:ℚ), (155066151/500000000:ℚ), (449269313/1000000000:ℚ)], ![(60310231/250000000:ℚ), (294478577/1000000000:ℚ), (464280499/1000000000:ℚ)], ![(108157369/500000000:ℚ), (334837251/1000000000:ℚ), (448848011/1000000000:ℚ)], ![(109013427/500000000:ℚ), (317015587/1000000000:ℚ), (464957559/1000000000:ℚ)], ![(42492589/200000000:ℚ), (337638261/1000000000:ℚ), (224949397/500000000:ℚ)], ![(6906031/31250000:ℚ), (312540449/1000000000:ℚ), (466466559/1000000000:ℚ)], ![(55277779/250000000:ℚ), (292895779/1000000000:ℚ), (97198621/200000000:ℚ)], ![(214822507/1000000000:ℚ), (159355633/500000000:ℚ), (466466227/1000000000:ℚ)], ![(39650867/200000000:ℚ), (79639913/250000000:ℚ), (483186013/1000000000:ℚ)], ![(99227469/500000000:ℚ), (315577701/1000000000:ℚ), (485967361/1000000000:ℚ)]]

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


end HlawkaSeamThinStrip110110Chart1
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaSeamThinStrip10011Chart1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(11/25:ℚ), (327/800:ℚ), (97/800:ℚ), (3/100:ℚ)],![(74737149/500000000:ℚ), (418012557/1000000000:ℚ), (86502629/200000000:ℚ)]⟩,
  ⟨![(11/25:ℚ), (327/800:ℚ), (113/800:ℚ), (1/100:ℚ)],![(150701029/1000000000:ℚ), (411009867/1000000000:ℚ), (27393069/62500000:ℚ)]⟩,
  ⟨![(11/25:ℚ), (11/25:ℚ), (9/100:ℚ), (3/100:ℚ)],![(118865317/1000000000:ℚ), (13826541/31250000:ℚ), (438685371/1000000000:ℚ)]⟩,
  ⟨![(11/25:ℚ), (11/25:ℚ), (11/100:ℚ), (1/100:ℚ)],![(119470577/1000000000:ℚ), (219666369/500000000:ℚ), (88239337/200000000:ℚ)]⟩,
  ⟨![(283/640:ℚ), (283/640:ℚ), (137/1600:ℚ), (3/100:ℚ)],![(57130789/500000000:ℚ), (444090007/1000000000:ℚ), (88329683/200000000:ℚ)]⟩,
  ⟨![(1447/3200:ℚ), (1447/3200:ℚ), (137/1600:ℚ), (1/100:ℚ)],![(23812857/250000000:ℚ), (225987773/500000000:ℚ), (226386513/500000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (327/800:ℚ), (73/800:ℚ), (3/100:ℚ)],![(3008929/25000000:ℚ), (423858703/1000000000:ℚ), (455784137/1000000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (327/800:ℚ), (89/800:ℚ), (1/100:ℚ)],![(24105607/200000000:ℚ), (207344693/500000000:ℚ), (464782579/1000000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (663/1600:ℚ), (137/1600:ℚ), (3/100:ℚ)],![(114925269/1000000000:ℚ), (213825999/500000000:ℚ), (457422733/1000000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (139/320:ℚ), (137/1600:ℚ), (1/100:ℚ)],![(23812857/250000000:ℚ), (87508699/200000000:ℚ), (467205077/1000000000:ℚ)]⟩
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

private def pw1 := cornerPower qLo qHi (1466535/16777216:ℚ) (210102954840,210102954849) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (32087897/16777216:ℚ) (27948550787304,27948550787500) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw2,pw1]⟩

private def pw3 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (3876769/16777216:ℚ) (980771084820,980771084838) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (12900447/16777216:ℚ) (6593739523549,6593739523571) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (20653985/16777216:ℚ) (13902621305433,13902621305467) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (87871/16777216:ℚ) (2426049861,2426049864) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (33466561/16777216:ℚ) (29875576322498,29875576322721) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw7,pw7,pw7,pw8]⟩

private def pw9 := cornerPower qLo qHi (19293089/33554432:ℚ) (4159654278058,4159654278085) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (14261343/33554432:ℚ) (2576585925537,2576585925564) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (47815775/33554432:ℚ) (17530770503661,17530770503731) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw9,pw10,pw10,pw11]⟩

private def gap0Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw12 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def gap1Cap : ℚ := 4*(pw12.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw12 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw13 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def pw14 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def pw15 := cornerPower (2-qHi) (2-qLo) (16/31:ℚ) (7599480737076,7599480737133) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def shift_0 : Fin 3 → ℚ := ![(22014881/33554432:ℚ), (6507805/33554432:ℚ), (3750477/33554432:ℚ)]

private def mixed_0 : ℚ := (-8430739/33554432:ℚ)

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

private def pw18 := cornerPower qLo qHi (11356225/33554432:ℚ) (1795766798464,1795766798488) (by decide +kernel)

private def pw19 := cornerPower qLo qHi (30586815/33554432:ℚ) (8634947991578,8634947991590) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (36522049/33554432:ℚ) (11437600688709,11437600688722) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw17,![pw18,pw19,pw20,pw18]⟩

private def pw21 := cornerPower qLo qHi (4911219/16777216:ℚ) (1426835852004,1426835852026) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (11865997/16777216:ℚ) (5775596128791,5775596128815) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (13299827/16777216:ℚ) (6920199977100,6920199977120) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (3477389/16777216:ℚ) (825526534018,825526534035) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw12,pw3,![pw21,pw22,pw23,pw24]⟩

private def pw25 := cornerPower qLo qHi (13739579/33554432:ℚ) (2428783716927,2428783716953) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (28203461/33554432:ℚ) (7593090303512,7593090303529) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (22128187/33554432:ℚ) (5169307258657,5169307258683) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (3037637/33554432:ℚ) (222098130048,222098130057) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw12,pw17,![pw25,pw26,pw27,pw28]⟩

private def pw29 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap2Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw29.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw29 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw30 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def gap3Cap : ℚ := 4*(pw30.cert.values.hi)

private theorem gap3 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_uniform pw30 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw31 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def pw32 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw33 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (by decide +kernel)

private def pw34 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def shift_10000 : Fin 3 → ℚ := ![(1579927/2097152:ℚ), (2442939/8388608:ℚ), (-37291/4194304:ℚ)]

private def mixed_10000 : ℚ := (-157227/1048576:ℚ)

private def form_10000 : CornerBilinear := cornerBilinearOf 1 shift_10000 mixed_10000

private theorem check_10000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10000) (cross:=mixed_10000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10000) (ps:=profiles) box_10000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw31,pw32,pw33,pw34] (by decide +kernel) (gx:=gap2Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_10001 : RayRectangle := box_1000.half false true

private def pw35 := cornerPower qLo qHi (12194277/33554432:ℚ) (2010297141405,2010297141429) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (21360155/33554432:ℚ) (4887837408174,4887837408201) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw35,pw36,pw35,pw36]⟩

private def pw37 := cornerPower qLo qHi (8301173/16777216:ℚ) (3278434231688,3278434231716) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (12670347/16777216:ℚ) (6408307219433,6408307219456) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (4106869/16777216:ℚ) (1074624115186,1074624115206) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (8476043/16777216:ℚ) (3388568187199,3388568187227) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw3,pw17,![pw37,pw38,pw39,pw40]⟩

private def gap4Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw41 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw42 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw43 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def shift_10001 : Fin 3 → ℚ := ![(6016769/8388608:ℚ), (4582939/16777216:ℚ), (-213765/4194304:ℚ)]

private def mixed_10001 : ℚ := (-30683/131072:ℚ)

private def form_10001 : CornerBilinear := cornerBilinearOf 1 shift_10001 mixed_10001

private theorem check_10001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10001) (cross:=mixed_10001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10001) (ps:=profiles) box_10001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt6 pt7 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw41,pw42,pw43] (by decide +kernel) (gx:=gap4Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private theorem check_1000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1000 :=
  adaptiveCornerCheck_split box_1000 false check_10000 check_10001

private def box_1001 : RayRectangle := box_100.half true true

private def box_10010 : RayRectangle := box_1001.half false false

private def pw44 := cornerPower qLo qHi (4358453/8388608:ℚ) (3542451990062,3542451990089) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (8224459/8388608:ℚ) (9691633081705,9691633081710) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (8552757/8388608:ℚ) (10311917110277,10311917110282) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw44,pw45,pw46,pw44]⟩

private def pw47 := cornerPower qLo qHi (17751247/33554432:ℚ) (3645226722985,3645226723013) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (32580401/33554432:ℚ) (9543833094943,9543833094949) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (974031/33554432:ℚ) (36612713721,36612713725) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw47,pw48,pw47,pw49]⟩

private def pw50 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap5Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw50.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw50 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw51 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def pw52 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw53 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def shift_10010 : Fin 3 → ℚ := ![(3939335/8388608:ℚ), (81251/524288:ℚ), (2248555/4194304:ℚ)]

private def mixed_10010 : ℚ := (2065919/2097152:ℚ)

private def form_10010 : CornerBilinear := cornerBilinearOf 1 shift_10010 mixed_10010

private theorem check_10010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010) (cross:=mixed_10010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010) (ps:=profiles) box_10010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt9 pt6 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw51,pw52,pw53,pw51] (by decide +kernel) (gx:=gap2Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_10011 : RayRectangle := box_1001.half false true

private def box_100110 : RayRectangle := box_10011.half false false

private def pw54 := cornerPower qLo qHi (470927/1048576:ℚ) (2811859493222,2811859493249) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (839793/1048576:ℚ) (7033407337276,7033407337296) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (315505/1048576:ℚ) (1490368274007,1490368274029) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw17,pw17,![pw54,pw55,pw54,pw56]⟩

private def pw57 := cornerPower qLo qHi (4854245/8388608:ℚ) (4202070151351,4202070151379) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (7728667/8388608:ℚ) (8782105023096,8782105023107) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (2757093/8388608:ℚ) (1714293280801,1714293280824) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (1437211/8388608:ℚ) (610450259793,610450259808) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw17,pw12,![pw57,pw58,pw59,pw60]⟩

private def gap6Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw50.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw50 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw61 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def pw62 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def shift_100110 : Fin 3 → ℚ := ![(3199867/4194304:ℚ), (5060431/16777216:ℚ), (-122165/1048576:ℚ)]

private def mixed_100110 : ℚ := (-10489/32768:ℚ)

private def form_100110 : CornerBilinear := cornerBilinearOf 1 shift_100110 mixed_100110

private theorem check_100110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100110) (cross:=mixed_100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100110) (ps:=profiles) box_100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt10 pt11 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw13,pw52,pw61,pw62] (by decide +kernel) (gx:=gap6Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_100111 : RayRectangle := box_10011.half false true

private def pw63 := cornerPower qLo qHi (20689997/33554432:ℚ) (4647020348280,4647020348307) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (29641651/33554432:ℚ) (8215873211920,8215873211934) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (3912781/33554432:ℚ) (331750053013,331750053024) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (12864435/33554432:ℚ) (2188196511622,2188196511647) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw3,pw12,![pw63,pw64,pw65,pw66]⟩

private def gap7Cap : ℚ := 4*(pw30.cert.values.hi)

private theorem gap7 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_uniform pw30 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw67 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def pw68 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def shift_100111 : Fin 3 → ℚ := ![(2401957/4194304:ℚ), (4262521/16777216:ℚ), (106653/4194304:ℚ)]

private def mixed_100111 : ℚ := (259665/1048576:ℚ)

private def form_100111 : CornerBilinear := cornerBilinearOf 1 shift_100111 mixed_100111

private theorem check_100111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100111) (cross:=mixed_100111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100111) (ps:=profiles) box_100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt12 pt8 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw32,pw68,pw51] (by decide +kernel) (gx:=gap7Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_10011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10011 :=
  adaptiveCornerCheck_split box_10011 false check_100110 check_100111

private theorem check_1001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1001 :=
  adaptiveCornerCheck_split box_1001 false check_10010 check_10011

private theorem check_100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100 :=
  adaptiveCornerCheck_split box_100 true check_1000 check_1001

private def box_101 : RayRectangle := box_10.half false true

private def box_1010 : RayRectangle := box_101.half true false

private def pw69 := cornerPower qLo qHi (23768391/33554432:ℚ) (5789641780439,5789641780463) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (18174649/33554432:ℚ) (3783990769944,3783990769972) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (43340473/33554432:ℚ) (15002328957729,15002328957773) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw0,pw17,![pw69,pw70,pw70,pw71]⟩

private def gap8Cap : ℚ := 4*(pw12.cert.values.hi)

private theorem gap8 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_uniform pw12 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw72 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def pw73 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def pw74 := cornerPower (2-qHi) (2-qLo) (16/23:ℚ) (8601750288023,8601750288059) (by decide +kernel)

private def shift_1010 : Fin 3 → ℚ := ![(2419601/4194304:ℚ), (4582939/16777216:ℚ), (-213765/4194304:ℚ)]

private def mixed_1010 : ℚ := (-67233/4194304:ℚ)

private def form_1010 : CornerBilinear := cornerBilinearOf 1 shift_1010 mixed_1010

private theorem check_1010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010) (cross:=mixed_1010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010) (ps:=profiles) box_1010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt8 pt3 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw72,pw14,pw73,pw74] (by decide +kernel) (gx:=gap8Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_1011 : RayRectangle := box_101.half true true

private def box_10110 : RayRectangle := box_1011.half false false

private def pw75 := cornerPower qLo qHi (10722777/16777216:ℚ) (4918846667672,4918846667699) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (10248743/16777216:ℚ) (4578675834978,4578675835005) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (1860135/16777216:ℚ) (306254697932,306254697942) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (14443047/16777216:ℚ) (7886433426077,7886433426092) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw12,pw17,![pw75,pw76,pw77,pw78]⟩

private def pw79 := cornerPower qLo qHi (25959265/33554432:ℚ) (6658003858376,6658003858398) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (24372383/33554432:ℚ) (6024554666721,6024554666745) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (7595167/33554432:ℚ) (949209947315,949209947333) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw79,pw80,pw81,pw80]⟩

private def gap9Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap9 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw82 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw83 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def shift_10110 : Fin 3 → ℚ := ![(992865/2097152:ℚ), (4262521/16777216:ℚ), (106653/4194304:ℚ)]

private def mixed_10110 : ℚ := (-106515/524288:ℚ)

private def form_10110 : CornerBilinear := cornerBilinearOf 1 shift_10110 mixed_10110

private theorem check_10110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10110) (cross:=mixed_10110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10110) (ps:=profiles) box_10110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt13 pt15 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw14,pw82,pw50,pw83] (by decide +kernel) (gx:=gap9Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_10111 : RayRectangle := box_1011.half false true

private def pw84 := cornerPower qLo qHi (7051579/8388608:ℚ) (7594308603166,7594308603183) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (5531333/8388608:ℚ) (5168250209391,5168250209417) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (9725637/8388608:ℚ) (12641517732154,12641517732177) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw84,pw85,pw85,pw86]⟩

private def gap10Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw29.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw29 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw87 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def pw88 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (by decide +kernel)

private def shift_10111 : Fin 3 → ℚ := ![(5989985/8388608:ℚ), (560999/4194304:ℚ), (-395193/4194304:ℚ)]

private def mixed_10111 : ℚ := (37893/1048576:ℚ)

private def form_10111 : CornerBilinear := cornerBilinearOf 1 shift_10111 mixed_10111

private theorem check_10111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10111) (cross:=mixed_10111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10111) (ps:=profiles) box_10111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt16 pt14 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw41,pw87,pw61,pw88] (by decide +kernel) (gx:=gap10Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_1011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1011 :=
  adaptiveCornerCheck_split box_1011 false check_10110 check_10111

private theorem check_101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_101 :=
  adaptiveCornerCheck_split box_101 true check_1010 check_1011

private theorem check_10 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10 :=
  adaptiveCornerCheck_split box_10 false check_100 check_101

private def box_11 : RayRectangle := box_1.half true true

private def box_110 : RayRectangle := box_11.half false false

private def box_1100 : RayRectangle := box_110.half false false

private def box_11000 : RayRectangle := box_1100.half true false

private def pw89 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (5966691/8388608:ℚ) (5827667017002,5827667017027) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (8713373/8388608:ℚ) (10620529848829,10620529848837) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (8063843/8388608:ℚ) (9393367678127,9393367678134) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw0,pw89,![pw90,pw91,pw92,pw90]⟩

private def pw93 := cornerPower qLo qHi (3128229/4194304:ℚ) (6282565275316,6282565275339) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (4211803/4194304:ℚ) (10066206654170,10066206654173) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (2079653/4194304:ℚ) (3289357038916,3289357038944) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (1031077/4194304:ℚ) (1081865556718,1081865556737) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw12,pw89,![pw93,pw94,pw95,pw96]⟩

private def gap11Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw29.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw29 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw97 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def pw98 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def shift_11000 : Fin 3 → ℚ := ![(9754439/8388608:ℚ), (7470485/8388608:ℚ), (-1960957/2097152:ℚ)]

private def mixed_11000 : ℚ := (-841633/2097152:ℚ)

private def form_11000 : CornerBilinear := cornerBilinearOf 1 shift_11000 mixed_11000

private theorem check_11000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000) (cross:=mixed_11000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000) (ps:=profiles) box_11000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt18 pt10 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw87,pw97,pw98,pw72] (by decide +kernel) (gx:=gap2Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_11001 : RayRectangle := box_1100.half true true

private def pw99 := cornerPower qLo qHi (7025299/8388608:ℚ) (7549498873633,7549498873651) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (9751917/8388608:ℚ) (12695701410504,12695701410528) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw99,pw100,pw99,pw99]⟩

private def pw101 := cornerPower qLo qHi (30035003/33554432:ℚ) (8389345852171,8389345852184) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (37073861/33554432:ℚ) (11712707230996,11712707231011) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (13257787/33554432:ℚ) (2295187334479,2295187334505) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw101,pw102,pw103,pw103]⟩

private def gap12Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw87.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw87 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw104 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private def pw105 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def shift_11001 : Fin 3 → ℚ := ![(9553757/8388608:ℚ), (3972023/8388608:ℚ), (-794803/2097152:ℚ)]

private def mixed_11001 : ℚ := (-774739/2097152:ℚ)

private def form_11001 : CornerBilinear := cornerBilinearOf 1 shift_11001 mixed_11001

private theorem check_11001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11001) (cross:=mixed_11001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11001) (ps:=profiles) box_11001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt20 pt19 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw104,pw105,pw41] (by decide +kernel) (gx:=gap2Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_1100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1100 :=
  adaptiveCornerCheck_split box_1100 true check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half false true

private def box_11010 : RayRectangle := box_1101.half false false

private def box_110100 : RayRectangle := box_11010.half true false

private def pw106 := cornerPower qLo qHi (12836063/16777216:ℚ) (6541657347495,6541657347516) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (16524065/16777216:ℚ) (9761903060018,9761903060023) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (4447455/16777216:ℚ) (1219263053688,1219263053709) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (253151/16777216:ℚ) (12979082852,12979082856) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw17,pw89,![pw106,pw107,pw108,pw109]⟩

private def shift_110100 : Fin 3 → ℚ := ![(489693/4194304:ℚ), (6165917/16777216:ℚ), (-1041403/4194304:ℚ)]

private def mixed_110100 : ℚ := (1019439/1048576:ℚ)

private def form_110100 : CornerBilinear := cornerBilinearOf 1 shift_110100 mixed_110100

private theorem check_110100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110100) (cross:=mixed_110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110100) (ps:=profiles) box_110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt19 pt12 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw14,pw98,pw51,pw50] (by decide +kernel) (gx:=gap6Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_110101 : RayRectangle := box_11010.half true true

private def pw110 := cornerPower qLo qHi (31308881/33554432:ℚ) (8960259966901,8960259966911) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (35799983/33554432:ℚ) (11081272562429,11081272562440) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (6143057/33554432:ℚ) (678115351720,678115351736) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw17,pw0,![pw110,pw111,pw112,pw112]⟩

private def pw113 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def pw114 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def shift_110101 : Fin 3 → ℚ := ![(2715381/2097152:ℚ), (9251813/16777216:ℚ), (-2070035/4194304:ℚ)]

private def mixed_110101 : ℚ := (-4903/8192:ℚ)

private def form_110101 : CornerBilinear := cornerBilinearOf 1 shift_110101 mixed_110101

private theorem check_110101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110101) (cross:=mixed_110101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110101) (ps:=profiles) box_110101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt21 pt22 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw32,pw113,pw29,pw114] (by decide +kernel) (gx:=gap6Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_11010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11010 :=
  adaptiveCornerCheck_split box_11010 true check_110100 check_110101

private def box_11011 : RayRectangle := box_1101.half false true

private def box_110110 : RayRectangle := box_11011.half true false

private def box_1101100 : RayRectangle := box_110110.half false false

private def pw115 := cornerPower qLo qHi (10150055/16777216:ℚ) (4508992949099,4508992949126) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (15015769/16777216:ℚ) (8387811913505,8387811913518) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (3858599/16777216:ℚ) (973495372656,973495372675) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (4530009/16777216:ℚ) (1255328259445,1255328259466) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw30,pw12,![pw115,pw116,pw117,pw118]⟩

private def pw119 := cornerPower qLo qHi (6432307/8388608:ℚ) (6564734308895,6564734308917) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (8247757/8388608:ℚ) (9735182944731,9735182944736) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (1189427/8388608:ℚ) (452265773157,452265773169) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (907725/8388608:ℚ) (294676350579,294676350589) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw30,pw89,![pw119,pw120,pw121,pw122]⟩

private def pw123 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw124 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap13Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw124.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw124 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw125 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def shift_1101100 : Fin 3 → ℚ := ![(-219017/1048576:ℚ), (1200039/4194304:ℚ), (-204393/2097152:ℚ)]

private def mixed_1101100 : ℚ := (206507/131072:ℚ)

private def form_1101100 : CornerBilinear := cornerBilinearOf 1 shift_1101100 mixed_1101100

private theorem check_1101100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1101100) (cross:=mixed_1101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1101100) (ps:=profiles) box_1101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt22 pt24 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw14,pw52,pw34,pw125] (by decide +kernel) (gx:=gap13Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_1101101 : RayRectangle := box_110110.half false true

private def box_11011010 : RayRectangle := box_1101101.half true false

private def pw126 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (22648691/33554432:ℚ) (5363350102491,5363350102517) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (31877261/33554432:ℚ) (9219442057374,9219442057382) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (5871475/33554432:ℚ) (631217667831,631217667846) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (6711437/33554432:ℚ) (780216673540,780216673557) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw30,pw126,![pw127,pw128,pw129,pw130]⟩

private def pw131 := cornerPower qLo qHi (23141679/33554432:ℚ) (5549557221802,5549557221827) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (31384273/33554432:ℚ) (8994481777475,8994481777485) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (2170159/33554432:ℚ) (130337723612,130337723619) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (10412753/33554432:ℚ) (1565117334478,1565117334501) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw3,pw126,![pw131,pw132,pw133,pw134]⟩

private def gap14Cap : ℚ := 4*(pw123.cert.values.hi)

private theorem gap14 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_uniform pw123 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap15Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw29.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw29 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11011010 : Fin 3 → ℚ := ![(2119669/2097152:ℚ), (5893947/16777216:ℚ), (-177265/1048576:ℚ)]

private def mixed_11011010 : ℚ := (-103101/262144:ℚ)

private def form_11011010 : CornerBilinear := cornerBilinearOf 1 shift_11011010 mixed_11011010

private theorem check_11011010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11011010) (cross:=mixed_11011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11011010) (ps:=profiles) box_11011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt26 pt13 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw72,pw105,pw50,pw114] (by decide +kernel) (gx:=gap14Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_11011011 : RayRectangle := box_1101101.half true true

private def box_110110110 : RayRectangle := box_11011011.half false false

private def pw135 := cornerPower qLo qHi (11596901/16777216:ℚ) (5569381518111,5569381518136) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (15666075/16777216:ℚ) (8970817055343,8970817055353) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (2159717/16777216:ℚ) (388035405391,388035405403) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (4131739/16777216:ℚ) (1084956686247,1084956686266) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw123,pw126,![pw135,pw136,pw137,pw138]⟩

private def pw139 := cornerPower qLo qHi (6443385/8388608:ℚ) (6582663033628,6582663033650) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (8236679/8388608:ℚ) (9714466370715,9714466370720) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (676217/8388608:ℚ) (184790211112,184790211120) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (1420935/8388608:ℚ) (599529489648,599529489663) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw123,pw89,![pw139,pw140,pw141,pw142]⟩

private def pw143 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw144 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap16Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw144.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw144 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap17Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw67.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw67 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw145 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def shift_110110110 : Fin 3 → ℚ := ![(-1000265/524288:ℚ), (1716499/8388608:ℚ), (18213/2097152:ℚ)]

private def mixed_110110110 : ℚ := (500799/131072:ℚ)

private def form_110110110 : CornerBilinear := cornerBilinearOf 1 shift_110110110 mixed_110110110

private theorem check_110110110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110110110) (cross:=mixed_110110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110110110) (ps:=profiles) box_110110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt25 pt28 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw14,pw52,pw145,pw50] (by decide +kernel) (gx:=gap16Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_110110111 : RayRectangle := box_11011011.half false true

private def pw146 := cornerPower qLo qHi (26441423/33554432:ℚ) (6855067689968,6855067689988) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (32278833/33554432:ℚ) (9404198892444,9404198892451) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (1275599/33554432:ℚ) (56143131382,56143131387) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (7113009/33554432:ℚ) (855492600890,855492600907) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw3,pw89,![pw146,pw147,pw148,pw149]⟩

private def gap18Cap : ℚ := 4*(pw143.cert.values.hi)

private theorem gap18 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_uniform pw143 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw150 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def shift_110110111 : Fin 3 → ℚ := ![(4700729/1048576:ℚ), (10134257/16777216:ℚ), (-37581/65536:ℚ)]

private def mixed_110110111 : ℚ := (-360003/65536:ℚ)

private def form_110110111 : CornerBilinear := cornerBilinearOf 1 shift_110110111 mixed_110110111

private theorem check_110110111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110110111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110110111) (cross:=mixed_110110111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110110111) (ps:=profiles) box_110110111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt29 pt27 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw42,pw52,pw150,pw62] (by decide +kernel) (gx:=gap18Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private theorem check_11011011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11011011 :=
  adaptiveCornerCheck_split box_11011011 false check_110110110 check_110110111

private theorem check_1101101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101101 :=
  adaptiveCornerCheck_split box_1101101 true check_11011010 check_11011011

private theorem check_110110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110110 :=
  adaptiveCornerCheck_split box_110110 false check_1101100 check_1101101

private def box_110111 : RayRectangle := box_11011.half true true

private def box_1101110 : RayRectangle := box_110111.half false false

private def box_11011100 : RayRectangle := box_1101110.half true false

private def pw151 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (14497803/16777216:ℚ) (7933874397140,7933874397156) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (16959477/16777216:ℚ) (10172730298872,10172730298876) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (4012043/16777216:ℚ) (1035563436495,1035563436514) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (1914891/16777216:ℚ) (320665799398,320665799408) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw17,pw151,![pw152,pw153,pw154,pw155]⟩

private def pw156 := cornerPower qLo qHi (7361755/8388608:ℚ) (8130534372566,8130534372580) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (8366885/8388608:ℚ) (9958987172238,9958987172241) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (1070299/8388608:ℚ) (382605011265,382605011276) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (21723/8388608:ℚ) (794449682,794449685) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw30,pw151,![pw156,pw157,pw158,pw159]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw87.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw87 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11011100 : Fin 3 → ℚ := ![(2202961/1048576:ℚ), (7831755/8388608:ℚ), (-251869/262144:ℚ)]

private def mixed_11011100 : ℚ := (-49289/32768:ℚ)

private def form_11011100 : CornerBilinear := cornerBilinearOf 1 shift_11011100 mixed_11011100

private theorem check_11011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11011100) (cross:=mixed_11011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11011100) (ps:=profiles) box_11011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt31 pt25 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw98,pw125,pw124] (by decide +kernel) (gx:=gap13Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_11011101 : RayRectangle := box_1101110.half true true

private def pw160 := cornerPower qLo qHi (32141459/33554432:ℚ) (9340843108520,9340843108528) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (34967405/33554432:ℚ) (10675598816657,10675598816665) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (2781331/33554432:ℚ) (193137884087,193137884095) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw30,pw0,![pw160,pw161,pw162,pw162]⟩

private def gap20Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw83.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw83 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11011101 : Fin 3 → ℚ := ![(2156943/1048576:ℚ), (8408003/16777216:ℚ), (-978451/2097152:ℚ)]

private def mixed_11011101 : ℚ := (-95291/65536:ℚ)

private def form_11011101 : CornerBilinear := cornerBilinearOf 1 shift_11011101 mixed_11011101

private theorem check_11011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11011101) (cross:=mixed_11011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11011101) (ps:=profiles) box_11011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt23 pt32 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw105,pw53,pw50,pw145] (by decide +kernel) (gx:=gap13Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_1101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101110 :=
  adaptiveCornerCheck_split box_1101110 true check_11011100 check_11011101

private def box_1101111 : RayRectangle := box_110111.half false true

private def box_11011110 : RayRectangle := box_1101111.half false false

private def box_110111100 : RayRectangle := box_11011110.half true false

private def pw163 := cornerPower qLo qHi (14841603/16777216:ℚ) (8234136190984,8234136190998) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (16615677/16777216:ℚ) (9847822626805,9847822626809) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (1210115/16777216:ℚ) (154932317188,154932317195) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (887037/16777216:ℚ) (94700984499,94700984505) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw123,pw151,![pw163,pw164,pw165,pw166]⟩

private def shift_110111100 : Fin 3 → ℚ := ![(538877/262144:ℚ), (3892151/4194304:ℚ), (-501097/524288:ℚ)]

private def mixed_110111100 : ℚ := (-95937/65536:ℚ)

private def form_110111100 : CornerBilinear := cornerBilinearOf 1 shift_110111100 mixed_110111100

private theorem check_110111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110111100) (cross:=mixed_110111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110111100) (ps:=profiles) box_110111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt32 pt29 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw52,pw150,pw145] (by decide +kernel) (gx:=gap16Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_110111101 : RayRectangle := box_11011110.half true true

private def pw167 := cornerPower qLo qHi (32680473/33554432:ℚ) (9590336825856,9590336825862) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (34428391/33554432:ℚ) (10415953074624,10415953074630) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (1223193/33554432:ℚ) (52531513047,52531513052) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw123,pw0,![pw167,pw168,pw169,pw169]⟩

private def pw170 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def shift_110111101 : Fin 3 → ℚ := ![(1466093/524288:ℚ), (9958489/16777216:ℚ), (-1202943/2097152:ℚ)]

private def mixed_110111101 : ℚ := (-75707/32768:ℚ)

private def form_110111101 : CornerBilinear := cornerBilinearOf 1 shift_110111101 mixed_110111101

private theorem check_110111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110111101) (cross:=mixed_110111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110111101) (ps:=profiles) box_110111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt33 pt34 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw52,pw97,pw150,pw170] (by decide +kernel) (gx:=gap16Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_11011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11011110 :=
  adaptiveCornerCheck_split box_11011110 true check_110111100 check_110111101

private def box_11011111 : RayRectangle := box_1101111.half false true

private def box_110111110 : RayRectangle := box_11011111.half true false

private def box_1101111100 : RayRectangle := box_110111110.half false false

private def pw171 := cornerPower qLo qHi (13028935/16777216:ℚ) (6698132231173,6698132231194) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (16331193/16777216:ℚ) (9581925571911,9581925571917) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (970311/16777216:ℚ) (109174005696,109174005702) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (3223993/16777216:ℚ) (732234959133,732234959149) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw143,pw89,![pw171,pw172,pw173,pw174]⟩

private def pw175 := cornerPower qLo qHi (29701061/33554432:ℚ) (8241987868961,8241987868975) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (33213499/33554432:ℚ) (9839437632580,9839437632584) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (1389509/33554432:ℚ) (64294458242,64294458247) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (2804795/33554432:ℚ) (195726722048,195726722056) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw143,pw151,![pw175,pw176,pw177,pw178]⟩

private def pw179 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def pw180 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap21Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw180.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw180 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw181 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def shift_1101111100 : Fin 3 → ℚ := ![(-339723/131072:ℚ), (668457/1048576:ℚ), (-319891/524288:ℚ)]

private def mixed_1101111100 : ℚ := (266475/65536:ℚ)

private def form_1101111100 : CornerBilinear := cornerBilinearOf 1 shift_1101111100 mixed_1101111100

private theorem check_1101111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1101111100) (cross:=mixed_1101111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1101111100) (ps:=profiles) box_1101111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt34 pt36 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw52,pw170,pw181] (by decide +kernel) (gx:=gap21Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_1101111101 : RayRectangle := box_110111110.half false true

private def pw182 := cornerPower qLo qHi (29736353/33554432:ℚ) (8257515533936,8257515533950) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (33178207/33554432:ℚ) (9822871699751,9822871699755) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (376225/33554432:ℚ) (8106699658,8106699661) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (3818079/33554432:ℚ) (319114104642,319114104652) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw3,pw151,![pw182,pw183,pw184,pw185]⟩

private def gap22Cap : ℚ := 4*(pw179.cert.values.hi)

private theorem gap22 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_uniform pw179 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1101111101 : Fin 3 → ℚ := ![(-1948831/524288:ℚ), (10105373/16777216:ℚ), (-598889/1048576:ℚ)]

private def mixed_1101111101 : ℚ := (348261/65536:ℚ)

private def form_1101111101 : CornerBilinear := cornerBilinearOf 1 shift_1101111101 mixed_1101111101

private theorem check_1101111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1101111101) (cross:=mixed_1101111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1101111101) (ps:=profiles) box_1101111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt37 pt30 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw52,pw144,pw181] (by decide +kernel) (gx:=gap22Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private theorem check_110111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110111110 :=
  adaptiveCornerCheck_split box_110111110 false check_1101111100 check_1101111101

private def box_110111111 : RayRectangle := box_11011111.half true true

private def box_1101111110 : RayRectangle := box_110111111.half true false

private def box_11011111100 : RayRectangle := box_1101111110.half false false

private def pw186 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (31452305/33554432:ℚ) (9025404055646,9025404055656) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (33559407/33554432:ℚ) (10002350071183,10002350071186) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (2092177/33554432:ℚ) (122992920841,122992920847) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (4975/33554432:ℚ) (8535854,8535857) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw123,pw186,![pw187,pw188,pw189,pw190]⟩

private def pw191 := cornerPower qLo qHi (31656291/33554432:ℚ) (9118355432739,9118355432747) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (33355421/33554432:ℚ) (9906159235965,9906159235969) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (1247587/33554432:ℚ) (54201626135,54201626140) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (849565/33554432:ℚ) (29479690644,29479690648) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw143,pw186,![pw191,pw192,pw193,pw194]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw83.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw83 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11011111100 : Fin 3 → ℚ := ![(3112267/524288:ℚ), (8518677/8388608:ℚ), (-1092785/1048576:ℚ)]

private def mixed_11011111100 : ℚ := (-186131/32768:ℚ)

private def form_11011111100 : CornerBilinear := cornerBilinearOf 1 shift_11011111100 mixed_11011111100

private theorem check_11011111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11011111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11011111100) (cross:=mixed_11011111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11011111100) (ps:=profiles) box_11011111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt39 pt37 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw105,pw98,pw170,pw170] (by decide +kernel) (gx:=gap21Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private def box_11011111101 : RayRectangle := box_1101111110.half false true

private def pw195 := cornerPower qLo qHi (199011/33554432:ℚ) (2954541555,2954541558) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (1898141/33554432:ℚ) (105410488090,105410488096) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw3,pw186,![pw191,pw192,pw195,pw196]⟩

private def shift_11011111101 : Fin 3 → ℚ := ![(-1273/131072:ℚ), (13919995/16777216:ℚ), (-435681/524288:ℚ)]

private def mixed_11011111101 : ℚ := (8823/8192:ℚ)

private def form_11011111101 : CornerBilinear := cornerBilinearOf 1 shift_11011111101 mixed_11011111101

private theorem check_11011111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11011111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11011111101) (cross:=mixed_11011111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11011111101) (ps:=profiles) box_11011111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt40 pt38 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw105,pw52,pw144,pw124] (by decide +kernel) (gx:=gap22Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private theorem check_1101111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101111110 :=
  adaptiveCornerCheck_split box_1101111110 false check_11011111100 check_11011111101

private def box_1101111111 : RayRectangle := box_110111111.half true true

private def box_11011111110 : RayRectangle := box_1101111111.half false false

private def pw197 := cornerPower qLo qHi (16512511/16777216:ℚ) (9751086725367,9751086725372) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (17041921/16777216:ℚ) (10251221279955,10251221279960) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (259583/16777216:ℚ) (13505625631,13505625635) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw143,pw0,![pw197,pw198,pw199,pw199]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (1:ℚ) pw32.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11011111110 : Fin 3 → ℚ := ![(2428747/524288:ℚ), (7556349/16777216:ℚ), (-230359/524288:ℚ)]

private def mixed_11011111110 : ℚ := (-140563/32768:ℚ)

private def form_11011111110 : CornerBilinear := cornerBilinearOf 1 shift_11011111110 mixed_11011111110

private theorem check_11011111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11011111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11011111110) (cross:=mixed_11011111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11011111110) (ps:=profiles) box_11011111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt35 pt40 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw52,pw98,pw144,pw144] (by decide +kernel) (gx:=gap21Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_11011111111 : RayRectangle := box_1101111111.half false true

private def pt43 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw0,pw0,pw3,pw3]⟩

private def shift_11011111111 : Fin 3 → ℚ := ![(4232719/262144:ℚ), (849565/1048576:ℚ), (-849565/1048576:ℚ)]

private def mixed_11011111111 : ℚ := (-264705/16384:ℚ)

private def form_11011111111 : CornerBilinear := cornerBilinearOf 1 shift_11011111111 mixed_11011111111

private theorem check_11011111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11011111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11011111111) (cross:=mixed_11011111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11011111111) (ps:=profiles) box_11011111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt42 pt41 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw52,pw98,pw144,pw144] (by decide +kernel) (gx:=gap22Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_1101111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101111111 :=
  adaptiveCornerCheck_split box_1101111111 false check_11011111110 check_11011111111

private theorem check_110111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110111111 :=
  adaptiveCornerCheck_split box_110111111 true check_1101111110 check_1101111111

private theorem check_11011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11011111 :=
  adaptiveCornerCheck_split box_11011111 true check_110111110 check_110111111

private theorem check_1101111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101111 :=
  adaptiveCornerCheck_split box_1101111 false check_11011110 check_11011111

private theorem check_110111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110111 :=
  adaptiveCornerCheck_split box_110111 false check_1101110 check_1101111

private theorem check_11011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11011 :=
  adaptiveCornerCheck_split box_11011 true check_110110 check_110111

private theorem check_1101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101 :=
  adaptiveCornerCheck_split box_1101 false check_11010 check_11011

private theorem check_110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110 :=
  adaptiveCornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half false true

private def box_1110 : RayRectangle := box_111.half false false

private def box_11100 : RayRectangle := box_1110.half false false

private def box_111000 : RayRectangle := box_11100.half true false

private def box_1110000 : RayRectangle := box_111000.half false false

private def pw200 := cornerPower qLo qHi (10964341/16777216:ℚ) (5095633790093,5095633790119) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (14201483/16777216:ℚ) (7678397498785,7678397498801) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (478581/16777216:ℚ) (35612813487,35612813491) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (7910027/16777216:ℚ) (3036989469247,3036989469275) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw30,pw12,![pw200,pw201,pw202,pw203]⟩

private def pw204 := cornerPower qLo qHi (27456187/33554432:ℚ) (7276699549773,7276699549792) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (31264069/33554432:ℚ) (8939941800976,8939941800986) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (1903941/33554432:ℚ) (105921451894,105921451900) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (10292549/33554432:ℚ) (1536577722624,1536577722647) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw30,pw89,![pw204,pw205,pw206,pw207]⟩

private def gap25Cap : ℚ := 4*(pw123.cert.values.hi)

private theorem gap25 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_uniform pw123 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1110000 : Fin 3 → ℚ := ![(410625/2097152:ℚ), (7590071/16777216:ℚ), (-778561/2097152:ℚ)]

private def mixed_1110000 : ℚ := (223921/524288:ℚ)

private def form_1110000 : CornerBilinear := cornerBilinearOf 1 shift_1110000 mixed_1110000

private theorem check_1110000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110000) (cross:=mixed_1110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110000) (ps:=profiles) box_1110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt30 pt44 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw41,pw105,pw124,pw29] (by decide +kernel) (gx:=gap25Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_1110001 : RayRectangle := box_111000.half false true

private def pw208 := cornerPower qLo qHi (24248359/33554432:ℚ) (5976036502566,5976036502589) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (26083289/33554432:ℚ) (6708491190570,6708491190591) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (917465/33554432:ℚ) (33300396565,33300396569) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (17694681/33554432:ℚ) (3626833196545,3626833196573) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw17,pw12,![pw208,pw209,pw210,pw211]⟩

private def pw212 := cornerPower qLo qHi (28913625/33554432:ℚ) (7898350066380,7898350066396) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (29806631/33554432:ℚ) (8288468343912,8288468343926) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (4640807/33554432:ℚ) (434779790554,434779790566) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (13029415/33554432:ℚ) (2232841116961,2232841116986) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw17,pw89,![pw212,pw213,pw214,pw215]⟩

private def gap26Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw124.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw124 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1110001 : Fin 3 → ℚ := ![(-1947003/2097152:ℚ), (9947699/16777216:ℚ), (-137215/262144:ℚ)]

private def mixed_1110001 : ℚ := (862239/524288:ℚ)

private def form_1110001 : CornerBilinear := cornerBilinearOf 1 shift_1110001 mixed_1110001

private theorem check_1110001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110001) (cross:=mixed_1110001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110001) (ps:=profiles) box_1110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt45 pt46 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw83,pw32,pw150,pw51] (by decide +kernel) (gx:=gap26Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_111000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111000 :=
  adaptiveCornerCheck_split box_111000 false check_1110000 check_1110001

private def box_111001 : RayRectangle := box_11100.half true true

private def box_1110010 : RayRectangle := box_111001.half false false

private def box_11100100 : RayRectangle := box_1110010.half true false

private def box_111001000 : RayRectangle := box_11100100.half false false

private def pw216 := cornerPower qLo qHi (26748123/33554432:ℚ) (6981520422660,6981520422680) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (31972133/33554432:ℚ) (9262969024769,9262969024777) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (514853/33554432:ℚ) (13328227451,13328227455) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (8903461/33554432:ℚ) (1221121345153,1221121345173) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw123,pw89,![pw216,pw217,pw218,pw219]⟩

private def pw220 := cornerPower qLo qHi (30173193/33554432:ℚ) (8450606232943,8450606232956) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (32741367/33554432:ℚ) (9618675242396,9618675242401) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (1284087/33554432:ℚ) (56736398742,56736398747) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (5478391/33554432:ℚ) (565562990631,565562990645) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw123,pw151,![pw220,pw221,pw222,pw223]⟩

private def gap27Cap : ℚ := 4*(pw143.cert.values.hi)

private theorem gap27 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_uniform pw143 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_111001000 : Fin 3 → ℚ := ![(380679/262144:ℚ), (10105373/16777216:ℚ), (-598889/1048576:ℚ)]

private def mixed_111001000 : ℚ := (-32535/32768:ℚ)

private def form_111001000 : CornerBilinear := cornerBilinearOf 1 shift_111001000 mixed_111001000

private theorem check_111001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111001000) (cross:=mixed_111001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111001000) (ps:=profiles) box_111001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt38 pt48 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw52,pw144,pw125] (by decide +kernel) (gx:=gap27Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_111001001 : RayRectangle := box_11100100.half false true

private def pw224 := cornerPower qLo qHi (30281309/33554432:ℚ) (8498649246250,8498649246262) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (32633251/33554432:ℚ) (9568382238620,9568382238626) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (3273123/33554432:ℚ) (249999771732,249999771741) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (7467427/33554432:ℚ) (924031774394,924031774412) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw30,pw151,![pw224,pw225,pw226,pw227]⟩

private def gap28Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw144.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw144 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111001001 : Fin 3 → ℚ := ![(-407397/131072:ℚ), (14887265/16777216:ℚ), (-963933/1048576:ℚ)]

private def mixed_111001001 : ℚ := (149987/32768:ℚ)

private def form_111001001 : CornerBilinear := cornerBilinearOf 1 shift_111001001 mixed_111001001

private theorem check_111001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111001001) (cross:=mixed_111001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111001001) (ps:=profiles) box_111001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt49 pt45 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw52,pw124,pw62] (by decide +kernel) (gx:=gap28Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private theorem check_11100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100100 :=
  adaptiveCornerCheck_split box_11100100 false check_111001000 check_111001001

private def box_11100101 : RayRectangle := box_1110010.half true true

private def box_111001010 : RayRectangle := box_11100101.half false false

private def box_1110010100 : RayRectangle := box_111001010.half false false

private def pw228 := cornerPower qLo qHi (29958601/33554432:ℚ) (8355547090634,8355547090647) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (32955959/33554432:ℚ) (9718786277683,9718786277688) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (450103/33554432:ℚ) (10770999614,10770999618) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (4644407/33554432:ℚ) (435314472903,435314472915) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw143,pw151,![pw228,pw229,pw230,pw231]⟩

private def pt52 : CornerPoint qLo qHi := ⟨pw143,pw0,![pw0,pw0,pw143,pw143]⟩

private def gap29Cap : ℚ := 4*(pw179.cert.values.hi)

private theorem gap29 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_uniform pw179 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1110010100 : Fin 3 → ℚ := ![(-19589/8192:ℚ), (1720927/2097152:ℚ), (-1720927/2097152:ℚ)]

private def mixed_1110010100 : ℚ := (27781/8192:ℚ)

private def form_1110010100 : CornerBilinear := cornerBilinearOf 1 shift_1110010100 mixed_1110010100

private theorem check_1110010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110010100) (cross:=mixed_1110010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110010100) (ps:=profiles) box_1110010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt43 pt51 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw52,pw52,pw180,pw150] (by decide +kernel) (gx:=gap29Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_1110010101 : RayRectangle := box_111001010.half false true

private def pt53 : CornerPoint qLo qHi := ⟨pw123,pw0,![pw0,pw0,pw123,pw123]⟩

private def gap30Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw180.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw180 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1110010101 : Fin 3 → ℚ := ![(-2329/1024:ℚ), (1713271/2097152:ℚ), (-1713271/2097152:ℚ)]

private def mixed_1110010101 : ℚ := (3353/1024:ℚ)

private def form_1110010101 : CornerBilinear := cornerBilinearOf 1 shift_1110010101 mixed_1110010101

private theorem check_1110010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110010101) (cross:=mixed_1110010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110010101) (ps:=profiles) box_1110010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt51 pt52 pt49 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw52,pw52,pw144,pw145] (by decide +kernel) (gx:=gap30Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_111001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111001010 :=
  adaptiveCornerCheck_split box_111001010 false check_1110010100 check_1110010101

private def box_111001011 : RayRectangle := box_11100101.half false true

private def pt54 : CornerPoint qLo qHi := ⟨pw30,pw0,![pw0,pw0,pw30,pw30]⟩

private def shift_111001011 : Fin 3 → ℚ := ![(5739/32768:ℚ), (1392203/2097152:ℚ), (-1392203/2097152:ℚ)]

private def mixed_111001011 : ℚ := (27029/32768:ℚ)

private def form_111001011 : CornerBilinear := cornerBilinearOf 1 shift_111001011 mixed_111001011

private theorem check_111001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111001011) (cross:=mixed_111001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111001011) (ps:=profiles) box_111001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt53 pt50 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw52,pw52,pw124,pw50] (by decide +kernel) (gx:=gap28Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_11100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100101 :=
  adaptiveCornerCheck_split box_11100101 false check_111001010 check_111001011

private theorem check_1110010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110010 :=
  adaptiveCornerCheck_split box_1110010 true check_11100100 check_11100101

private def box_1110011 : RayRectangle := box_111001.half false true

private def box_11100110 : RayRectangle := box_1110011.half true false

private def pw232 := cornerPower qLo qHi (15570537/16777216:ℚ) (8884262296474,8884262296484) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (15886743/16777216:ℚ) (9171917128764,9171917128772) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (3303831/16777216:ℚ) (761182296727,761182296744) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (5400983/16777216:ℚ) (1658848896409,1658848896432) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw17,pw151,![pw232,pw233,pw234,pw235]⟩

private def shift_11100110 : Fin 3 → ℚ := ![(-736581/524288:ℚ), (11315237/16777216:ℚ), (-1325643/2097152:ℚ)]

private def mixed_11100110 : ℚ := (597673/262144:ℚ)

private def form_11100110 : CornerBilinear := cornerBilinearOf 1 shift_11100110 mixed_11100110

private theorem check_11100110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11100110) (cross:=mixed_11100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11100110) (ps:=profiles) box_11100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt50 pt47 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw32,pw52,pw181,pw114] (by decide +kernel) (gx:=gap26Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_11100111 : RayRectangle := box_1110011.half true true

private def pw236 := cornerPower qLo qHi (8480245/8388608:ℚ) (10173693376067,10173693376071) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (8296971/8388608:ℚ) (9827413022177,9827413022181) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (2005515/8388608:ℚ) (1035149048188,1035149048207) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw17,pw0,![pw236,pw237,pw238,pw238]⟩

private def shift_11100111 : Fin 3 → ℚ := ![(-553783/524288:ℚ), (3430013/4194304:ℚ), (-417297/524288:ℚ)]

private def mixed_11100111 : ℚ := (493217/262144:ℚ)

private def form_11100111 : CornerBilinear := cornerBilinearOf 1 shift_11100111 mixed_11100111

private theorem check_11100111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11100111) (cross:=mixed_11100111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11100111) (ps:=profiles) box_11100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt54 pt55 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw98,pw52,pw50,pw34] (by decide +kernel) (gx:=gap26Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_1110011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110011 :=
  adaptiveCornerCheck_split box_1110011 true check_11100110 check_11100111

private theorem check_111001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111001 :=
  adaptiveCornerCheck_split box_111001 false check_1110010 check_1110011

private theorem check_11100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100 :=
  adaptiveCornerCheck_split box_11100 true check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half false true

private def box_111010 : RayRectangle := box_11101.half true false

private def pw239 := cornerPower qLo qHi (30379405/33554432:ℚ) (8542326634558,8542326634570) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (28340851/33554432:ℚ) (7651799778394,7651799778411) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (11563635/33554432:ℚ) (1848027184223,1848027184247) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (19952243/33554432:ℚ) (4387142817054,4387142817081) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw12,pw89,![pw239,pw240,pw241,pw242]⟩

private def pw243 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def shift_111010 : Fin 3 → ℚ := ![(996573/2097152:ℚ), (4060547/16777216:ℚ), (-89511/524288:ℚ)]

private def mixed_111010 : ℚ := (122563/524288:ℚ)

private def form_111010 : CornerBilinear := cornerBilinearOf 1 shift_111010 mixed_111010

private theorem check_111010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010) (cross:=mixed_111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010) (ps:=profiles) box_111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt47 pt16 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw82,pw243,pw87] (by decide +kernel) (gx:=gap5Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_111011 : RayRectangle := box_11101.half true true

private def box_1110110 : RayRectangle := box_111011.half true false

private def pw244 := cornerPower qLo qHi (32565407/33554432:ℚ) (9536872530754,9536872530760) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (30349153/33554432:ℚ) (8528848075464,8528848075476) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (13571937/33554432:ℚ) (2381981979519,2381981979545) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (17766241/33554432:ℚ) (3650108067311,3650108067339) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw12,pw151,![pw244,pw245,pw246,pw247]⟩

private def shift_1110110 : Fin 3 → ℚ := ![(1239921/2097152:ℚ), (2942747/16777216:ℚ), (-5367/65536:ℚ)]

private def mixed_1110110 : ℚ := (41447/524288:ℚ)

private def form_1110110 : CornerBilinear := cornerBilinearOf 1 shift_1110110 mixed_1110110

private theorem check_1110110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110110) (cross:=mixed_1110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110110) (ps:=profiles) box_1110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt55 pt57 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw52,pw105,pw114,pw67] (by decide +kernel) (gx:=gap5Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_1110111 : RayRectangle := box_111011.half true true

private def box_11101110 : RayRectangle := box_1110111.half false false

private def pw248 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (31893495/33554432:ℚ) (9226884797464,9226884797472) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (31021065/33554432:ℚ) (8830058395260,8830058395270) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (10049545/33554432:ℚ) (1479476595782,1479476595804) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (14243849/33554432:ℚ) (2571578246924,2571578246951) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw248,pw151,![pw249,pw250,pw251,pw252]⟩

private def pw253 := cornerPower qLo qHi (8517923/8388608:ℚ) (10245429966801,10245429966806) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (8259293/8388608:ℚ) (9756773315146,9756773315151) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (3016413/8388608:ℚ) (1976792520943,1976792520967) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw248,pw0,![pw253,pw254,pw255,pw255]⟩

private def gap31Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw50.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw50 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11101110 : Fin 3 → ℚ := ![(-89601/65536:ℚ), (3756063/4194304:ℚ), (-471543/524288:ℚ)]

private def mixed_11101110 : ℚ := (601709/262144:ℚ)

private def form_11101110 : CornerBilinear := cornerBilinearOf 1 shift_11101110 mixed_11101110

private theorem check_11101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101110) (cross:=mixed_11101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101110) (ps:=profiles) box_11101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt55 pt56 pt59 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw98,pw52,pw243,pw31] (by decide +kernel) (gx:=gap31Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_11101111 : RayRectangle := box_1110111.half false true

private def pw256 := cornerPower qLo qHi (8658039/8388608:ℚ) (10513830242194,10513830242201) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (8119177/8388608:ℚ) (9495734742412,9495734742418) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (3924873/8388608:ℚ) (3000388327541,3000388327569) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw256,pw257,pw258,pw258]⟩

private def gap32Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw243.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw243 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11101111 : Fin 3 → ℚ := ![(40319/131072:ℚ), (1121811/4194304:ℚ), (-415389/2097152:ℚ)]

private def mixed_11101111 : ℚ := (13931/32768:ℚ)

private def form_11101111 : CornerBilinear := cornerBilinearOf 1 shift_11101111 mixed_11101111

private theorem check_11101111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101111) (cross:=mixed_11101111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101111) (ps:=profiles) box_11101111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt59 pt60 pt58 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw97,pw52,pw68,pw51] (by decide +kernel) (gx:=gap32Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_1110111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110111 :=
  adaptiveCornerCheck_split box_1110111 false check_11101110 check_11101111

private theorem check_111011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111011 :=
  adaptiveCornerCheck_split box_111011 true check_1110110 check_1110111

private theorem check_11101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101 :=
  adaptiveCornerCheck_split box_11101 true check_111010 check_111011

private theorem check_1110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110 :=
  adaptiveCornerCheck_split box_1110 false check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def pw259 := cornerPower qLo qHi (4076505/4194304:ℚ) (9558526805105,9558526805111) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (3263527/4194304:ℚ) (6718655382674,6718655382695) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (4312103/4194304:ℚ) (10448786727211,10448786727217) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw0,pw89,![pw259,pw260,pw260,pw261]⟩

private def shift_11110 : Fin 3 → ℚ := ![(6112725/8388608:ℚ), (967057/8388608:ℚ), (-60063/1048576:ℚ)]

private def mixed_11110 : ℚ := (901/131072:ℚ)

private def form_11110 : CornerBilinear := cornerBilinearOf 1 shift_11110 mixed_11110

private theorem check_11110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11110) (cross:=mixed_11110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11110) (ps:=profiles) box_11110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt57 pt17 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw52,pw83,pw14,pw104] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_11111 : RayRectangle := box_1111.half true true

private def pw262 := cornerPower qLo qHi (36988209/33554432:ℚ) (11669847216345,11669847216360) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (30120655/33554432:ℚ) (8427296470972,8427296470985) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw262,pw263,pw263,pw263]⟩

private def shift_11111 : Fin 3 → ℚ := ![(6526227/8388608:ℚ), (1018445/16777216:ℚ), (64971/4194304:ℚ)]

private def mixed_11111 : ℚ := (-61709/1048576:ℚ)

private def form_11111 : CornerBilinear := cornerBilinearOf 1 shift_11111 mixed_11111

private theorem check_11111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111) (cross:=mixed_11111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111) (ps:=profiles) box_11111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt57 pt61 pt62 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw113,pw105,pw82,pw98] (by decide +kernel) (gx:=gap10Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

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

def weights : Fin 10 → Fin 4 → ℚ := ![![(11/25:ℚ), (327/800:ℚ), (97/800:ℚ), (3/100:ℚ)], ![(11/25:ℚ), (327/800:ℚ), (113/800:ℚ), (1/100:ℚ)], ![(11/25:ℚ), (11/25:ℚ), (9/100:ℚ), (3/100:ℚ)], ![(11/25:ℚ), (11/25:ℚ), (11/100:ℚ), (1/100:ℚ)], ![(283/640:ℚ), (283/640:ℚ), (137/1600:ℚ), (3/100:ℚ)], ![(1447/3200:ℚ), (1447/3200:ℚ), (137/1600:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (327/800:ℚ), (73/800:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (327/800:ℚ), (89/800:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (663/1600:ℚ), (137/1600:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (139/320:ℚ), (137/1600:ℚ), (1/100:ℚ)]]

def coeffs : Fin 10 → Fin 3 → ℚ := ![![(74737149/500000000:ℚ), (418012557/1000000000:ℚ), (86502629/200000000:ℚ)], ![(150701029/1000000000:ℚ), (411009867/1000000000:ℚ), (27393069/62500000:ℚ)], ![(118865317/1000000000:ℚ), (13826541/31250000:ℚ), (438685371/1000000000:ℚ)], ![(119470577/1000000000:ℚ), (219666369/500000000:ℚ), (88239337/200000000:ℚ)], ![(57130789/500000000:ℚ), (444090007/1000000000:ℚ), (88329683/200000000:ℚ)], ![(23812857/250000000:ℚ), (225987773/500000000:ℚ), (226386513/500000000:ℚ)], ![(3008929/25000000:ℚ), (423858703/1000000000:ℚ), (455784137/1000000000:ℚ)], ![(24105607/200000000:ℚ), (207344693/500000000:ℚ), (464782579/1000000000:ℚ)], ![(114925269/1000000000:ℚ), (213825999/500000000:ℚ), (457422733/1000000000:ℚ)], ![(23812857/250000000:ℚ), (87508699/200000000:ℚ), (467205077/1000000000:ℚ)]]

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


end HlawkaSeamThinStrip10011Chart1
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    (let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 10 → Fin 4 → ℚ := ![![(47/100:ℚ), (229/800:ℚ), (171/800:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (229/800:ℚ), (187/800:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (99/320:ℚ), (61/320:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (99/320:ℚ), (337/1600:ℚ), (1/100:ℚ)], ![(757/1600:ℚ), (99/320:ℚ), (3/16:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (229/800:ℚ), (31/160:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (229/800:ℚ), (171/800:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (117/400:ℚ), (3/16:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (99/320:ℚ), (3/16:ℚ), (21/1600:ℚ)], ![(49/100:ℚ), (99/320:ℚ), (61/320:ℚ), (1/100:ℚ)]]
      let A : Fin 10 → Fin 3 → ℚ := ![![(48119677/200000000:ℚ), (155066151/500000000:ℚ), (449269313/1000000000:ℚ)], ![(60310231/250000000:ℚ), (294478577/1000000000:ℚ), (464280499/1000000000:ℚ)], ![(108157369/500000000:ℚ), (334837251/1000000000:ℚ), (448848011/1000000000:ℚ)], ![(109013427/500000000:ℚ), (317015587/1000000000:ℚ), (464957559/1000000000:ℚ)], ![(42492589/200000000:ℚ), (337638261/1000000000:ℚ), (224949397/500000000:ℚ)], ![(6906031/31250000:ℚ), (312540449/1000000000:ℚ), (466466559/1000000000:ℚ)], ![(55277779/250000000:ℚ), (292895779/1000000000:ℚ), (97198621/200000000:ℚ)], ![(214822507/1000000000:ℚ), (159355633/500000000:ℚ), (466466227/1000000000:ℚ)], ![(39650867/200000000:ℚ), (79639913/250000000:ℚ), (483186013/1000000000:ℚ)], ![(99227469/500000000:ℚ), (315577701/1000000000:ℚ), (485967361/1000000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 10,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 10 → Fin 4 → ℚ := ![![(11/25:ℚ), (327/800:ℚ), (97/800:ℚ), (3/100:ℚ)], ![(11/25:ℚ), (327/800:ℚ), (113/800:ℚ), (1/100:ℚ)], ![(11/25:ℚ), (11/25:ℚ), (9/100:ℚ), (3/100:ℚ)], ![(11/25:ℚ), (11/25:ℚ), (11/100:ℚ), (1/100:ℚ)], ![(283/640:ℚ), (283/640:ℚ), (137/1600:ℚ), (3/100:ℚ)], ![(1447/3200:ℚ), (1447/3200:ℚ), (137/1600:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (327/800:ℚ), (73/800:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (327/800:ℚ), (89/800:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (663/1600:ℚ), (137/1600:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (139/320:ℚ), (137/1600:ℚ), (1/100:ℚ)]]
      let A : Fin 10 → Fin 3 → ℚ := ![![(74737149/500000000:ℚ), (418012557/1000000000:ℚ), (86502629/200000000:ℚ)], ![(150701029/1000000000:ℚ), (411009867/1000000000:ℚ), (27393069/62500000:ℚ)], ![(118865317/1000000000:ℚ), (13826541/31250000:ℚ), (438685371/1000000000:ℚ)], ![(119470577/1000000000:ℚ), (219666369/500000000:ℚ), (88239337/200000000:ℚ)], ![(57130789/500000000:ℚ), (444090007/1000000000:ℚ), (88329683/200000000:ℚ)], ![(23812857/250000000:ℚ), (225987773/500000000:ℚ), (226386513/500000000:ℚ)], ![(3008929/25000000:ℚ), (423858703/1000000000:ℚ), (455784137/1000000000:ℚ)], ![(24105607/200000000:ℚ), (207344693/500000000:ℚ), (464782579/1000000000:ℚ)], ![(114925269/1000000000:ℚ), (213825999/500000000:ℚ), (457422733/1000000000:ℚ)], ![(23812857/250000000:ℚ), (87508699/200000000:ℚ), (467205077/1000000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 10,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) := by
  intro x y hx hy
  constructor
  · obtain ⟨h,H⟩ := HlawkaSeamThinStrip110110Chart1.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaSeamThinStrip10011Chart1.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj


#print axioms solution

