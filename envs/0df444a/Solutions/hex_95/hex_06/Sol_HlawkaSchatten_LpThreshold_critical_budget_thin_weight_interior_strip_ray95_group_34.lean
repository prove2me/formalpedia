-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_budget_thin_weight_interior_strip_ray95_group_34
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:20:26.120131+00:00
-- url     : https://prove2.me/submissions/afbe0b57-5dc9-43ee-941f-2e2345e38de9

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

namespace HlawkaSeamThinStrip111001Chart1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(47/100:ℚ), (673/1600:ℚ), (127/1600:ℚ), (3/100:ℚ)],![(108578199/1000000000:ℚ), (10873693/25000000:ℚ), (456474081/1000000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (673/1600:ℚ), (33/400:ℚ), (43/1600:ℚ)],![(108610077/1000000000:ℚ), (216689373/500000000:ℚ), (458011177/1000000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (7/16:ℚ), (33/400:ℚ), (1/100:ℚ)],![(92093857/1000000000:ℚ), (438365861/1000000000:ℚ), (234770141/500000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (71/160:ℚ), (9/160:ℚ), (3/100:ℚ)],![(3432321/40000000:ℚ), (11291529/25000000:ℚ), (92506163/200000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (71/160:ℚ), (61/800:ℚ), (1/100:ℚ)],![(3435389/40000000:ℚ), (444228641/1000000000:ℚ), (234943317/500000000:ℚ)]⟩,
  ⟨![(779/1600:ℚ), (673/1600:ℚ), (33/400:ℚ), (1/100:ℚ)],![(18420753/200000000:ℚ), (26655923/62500000:ℚ), (481401467/1000000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (673/1600:ℚ), (19/320:ℚ), (3/100:ℚ)],![(88675871/1000000000:ℚ), (110526461/250000000:ℚ), (93843657/200000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (673/1600:ℚ), (127/1600:ℚ), (1/100:ℚ)],![(44496653/500000000:ℚ), (26772019/62500000:ℚ), (48265439/100000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (71/160:ℚ), (29/800:ℚ), (3/100:ℚ)],![(16478811/250000000:ℚ), (230753173/500000000:ℚ), (47257841/100000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (71/160:ℚ), (9/160:ℚ), (1/100:ℚ)],![(66030079/1000000000:ℚ), (449114259/1000000000:ℚ), (242427831/500000000:ℚ)]⟩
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

private def pw1 := cornerPower qLo qHi (1074877/33554432:ℚ) (42800230795,42800230800) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (66033987/33554432:ℚ) (29241989403510,29241989403724) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw2,pw1]⟩

private def pw3 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (10047363/33554432:ℚ) (1478967490203,1478967490225) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (23507069/33554432:ℚ) (5689076995516,5689076995541) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (43601795/33554432:ℚ) (15145952150926,15145952150971) (by decide +kernel)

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

private def pw14 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def pw15 := cornerPower (2-qHi) (2-qLo) (32/63:ℚ) (7549181744902,7549181744960) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def shift_0 : Fin 3 → ℚ := ![(25461079/33554432:ℚ), (5366353/33554432:ℚ), (2233609/16777216:ℚ)]

private def mixed_0 : ℚ := (-3421367/16777216:ℚ)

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

private def pw17 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (13524081/33554432:ℚ) (2368683448275,2368683448301) (by decide +kernel)

private def pw19 := cornerPower qLo qHi (28418959/33554432:ℚ) (7685251234251,7685251234268) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (38689905/33554432:ℚ) (12532173505447,12532173505469) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw17,![pw18,pw19,pw20,pw18]⟩

private def pw21 := cornerPower qLo qHi (12846311/33554432:ℚ) (2183312354553,2183312354578) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (20708121/33554432:ℚ) (4653473894626,4653473894653) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw21,pw22,pw21,pw22]⟩

private def pw23 := cornerPower qLo qHi (16817143/33554432:ℚ) (3345915244360,3345915244388) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (25125897/33554432:ℚ) (6322427083636,6322427083658) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (8428535/33554432:ℚ) (1119504880469,1119504880488) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (16737289/33554432:ℚ) (3320768925581,3320768925609) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw17,![pw23,pw24,pw25,pw26]⟩

private def pw27 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def gap2Cap : ℚ := 4*(pw27.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw27 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw28 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def pw29 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw30 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (by decide +kernel)

private def pw31 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def shift_1000 : Fin 3 → ℚ := ![(3494567/4194304:ℚ), (3930905/16777216:ℚ), (13967/262144:ℚ)]

private def mixed_1000 : ℚ := (-247057/2097152:ℚ)

private def form_1000 : CornerBilinear := cornerBilinearOf 1 shift_1000 mixed_1000

private theorem check_1000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1000) (cross:=mixed_1000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1000) (ps:=profiles) box_1000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw28,pw29,pw30,pw31] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_1001 : RayRectangle := box_100.half true true

private def box_10010 : RayRectangle := box_1001.half false false

private def pw32 := cornerPower qLo qHi (18521795/33554432:ℚ) (3899184361387,3899184361415) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (31809853/33554432:ℚ) (9188561487361,9188561487369) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (35299011/33554432:ℚ) (10836504568947,10836504568956) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw32,pw33,pw34,pw32]⟩

private def pw35 := cornerPower qLo qHi (3760645/8388608:ℚ) (2803853901575,2803853901602) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (6725115/8388608:ℚ) (7044645707115,7044645707135) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (5857797/8388608:ℚ) (5659997627873,5659997627897) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (433659/8388608:ℚ) (91386050688,91386050694) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw12,pw17,![pw35,pw36,pw37,pw38]⟩

private def pw39 := cornerPower qLo qHi (9639283/16777216:ℚ) (4154692524842,4154692524870) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (15526541/16777216:ℚ) (8844507387641,8844507387652) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (1250675/16777216:ℚ) (163243249478,163243249486) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw39,pw40,pw39,pw41]⟩

private def pw42 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw42.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw42 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw43 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap4Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw43.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw44 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def pw45 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw46 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private def shift_10010 : Fin 3 → ℚ := ![(6108381/8388608:ℚ), (3690395/16777216:ℚ), (360023/2097152:ℚ)]

private def mixed_10010 : ℚ := (5951/16384:ℚ)

private def form_10010 : CornerBilinear := cornerBilinearOf 1 shift_10010 mixed_10010

private theorem check_10010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010) (cross:=mixed_10010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010) (ps:=profiles) box_10010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt7 pt8 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw45,pw46,pw13] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_10011 : RayRectangle := box_1001.half false true

private def pw47 := cornerPower qLo qHi (2623561/4194304:ℚ) (4753726495288,4753726495315) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (3667895/4194304:ℚ) (8085130114163,8085130114178) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (526409/4194304:ℚ) (372747972916,372747972927) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (1570743/4194304:ℚ) (2108272201542,2108272201567) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw3,pw12,![pw47,pw48,pw49,pw50]⟩

private def gap5Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap5 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw51 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def pw52 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def shift_10011 : Fin 3 → ℚ := ![(1637351/2097152:ℚ), (2065709/8388608:ℚ), (22959/4194304:ℚ)]

private def mixed_10011 : ℚ := (64641/2097152:ℚ)

private def form_10011 : CornerBilinear := cornerBilinearOf 1 shift_10011 mixed_10011

private theorem check_10011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011) (cross:=mixed_10011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011) (ps:=profiles) box_10011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt9 pt6 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw51,pw52,pw14,pw42] (by decide +kernel) (gx:=gap5Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private theorem check_1001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1001 :=
  adaptiveCornerCheck_split box_1001 false check_10010 check_10011

private theorem check_100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100 :=
  adaptiveCornerCheck_split box_100 true check_1000 check_1001

private def box_101 : RayRectangle := box_10.half false true

private def box_1010 : RayRectangle := box_101.half true false

private def pw53 := cornerPower qLo qHi (22329637/33554432:ℚ) (5244094270508,5244094270534) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (19613403/33554432:ℚ) (4269643311953,4269643311981) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (44779227/33554432:ℚ) (15799310016479,15799310016531) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw0,pw17,![pw53,pw54,pw54,pw55]⟩

private def gap6Cap : ℚ := 4*(pw12.cert.values.hi)

private theorem gap6 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_uniform pw12 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw56 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def pw57 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def pw58 := cornerPower (2-qHi) (2-qLo) (32/47:ℚ) (8525313722457,8525313722495) (by decide +kernel)

private def shift_1010 : Fin 3 → ℚ := ![(11482811/16777216:ℚ), (3930905/16777216:ℚ), (13967/262144:ℚ)]

private def mixed_1010 : ℚ := (-218089/4194304:ℚ)

private def form_1010 : CornerBilinear := cornerBilinearOf 1 shift_1010 mixed_1010

private theorem check_1010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010) (cross:=mixed_1010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010) (ps:=profiles) box_1010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt6 pt3 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw56,pw57,pw44,pw58] (by decide +kernel) (gx:=gap6Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_1011 : RayRectangle := box_101.half true true

private def pw59 := cornerPower qLo qHi (13241431/16777216:ℚ) (6872103161670,6872103161690) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (11924393/16777216:ℚ) (5820710916384,5820710916408) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (20313001/16777216:ℚ) (13540596073967,13540596073997) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw59,pw60,pw60,pw61]⟩

private def pw62 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw63 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def shift_1011 : Fin 3 → ℚ := ![(5623301/8388608:ℚ), (2065709/8388608:ℚ), (22959/4194304:ℚ)]

private def mixed_1011 : ℚ := (2265/524288:ℚ)

private def form_1011 : CornerBilinear := cornerBilinearOf 1 shift_1011 mixed_1011

private theorem check_1011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1011) (cross:=mixed_1011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1011) (ps:=profiles) box_1011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt10 pt11 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw29,pw14,pw63] (by decide +kernel) (gx:=gap6Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private theorem check_101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_101 :=
  adaptiveCornerCheck_split box_101 true check_1010 check_1011

private theorem check_10 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10 :=
  adaptiveCornerCheck_split box_10 false check_100 check_101

private def box_11 : RayRectangle := box_1.half true true

private def box_110 : RayRectangle := box_11.half false false

private def box_1100 : RayRectangle := box_110.half false false

private def box_11000 : RayRectangle := box_1100.half true false

private def pw64 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (23112547/33554432:ℚ) (5538488619059,5538488619084) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (35607709/33554432:ℚ) (10987091602762,10987091602772) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (31501155/33554432:ℚ) (9047631776443,9047631776452) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw0,pw64,![pw65,pw66,pw67,pw65]⟩

private def pw68 := cornerPower qLo qHi (24708151/33554432:ℚ) (6156632024015,6156632024038) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (34012105/33554432:ℚ) (10217045238427,10217045238431) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (16319543/33554432:ℚ) (3190364685952,3190364685979) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (7930935/33554432:ℚ) (1016574171683,1016574171702) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw12,pw64,![pw68,pw69,pw70,pw71]⟩

private def gap7Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw42.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw42 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw72 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def shift_11000 : Fin 3 → ℚ := ![(9309503/8388608:ℚ), (9278715/16777216:ℚ), (-1037057/2097152:ℚ)]

private def mixed_11000 : ℚ := (-838833/2097152:ℚ)

private def form_11000 : CornerBilinear := cornerBilinearOf 1 shift_11000 mixed_11000

private theorem check_11000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000) (cross:=mixed_11000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000) (ps:=profiles) box_11000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt13 pt9 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw57,pw72,pw72,pw14] (by decide +kernel) (gx:=gap3Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_11001 : RayRectangle := box_1100.half true true

private def pw73 := cornerPower qLo qHi (13576603/16777216:ℚ) (7149840201605,7149840201625) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (19977829/16777216:ℚ) (13188189030953,13188189030981) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw73,pw74,pw73,pw73]⟩

private def pw75 := cornerPower qLo qHi (3616243/4194304:ℚ) (7905416789070,7905416789085) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (4772365/4194304:ℚ) (12270853943521,12270853943541) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (1519091/4194304:ℚ) (1999451617239,1999451617264) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw75,pw76,pw77,pw77]⟩

private def gap8Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw57.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw57 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw78 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (by decide +kernel)

private def shift_11001 : Fin 3 → ℚ := ![(3668203/4194304:ℚ), (1841121/8388608:ℚ), (-208623/4194304:ℚ)]

private def mixed_11001 : ℚ := (-90567/1048576:ℚ)

private def form_11001 : CornerBilinear := cornerBilinearOf 1 shift_11001 mixed_11001

private theorem check_11001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11001) (cross:=mixed_11001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11001) (ps:=profiles) box_11001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt15 pt14 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw78,pw45,pw62] (by decide +kernel) (gx:=gap3Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_1100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1100 :=
  adaptiveCornerCheck_split box_1100 true check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half false true

private def box_11010 : RayRectangle := box_1101.half true false

private def box_110100 : RayRectangle := box_11010.half false false

private def pw79 := cornerPower qLo qHi (1237315/2097152:ℚ) (4333176984816,4333176984843) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (1908413/2097152:ℚ) (8611599636734,8611599636746) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (713027/2097152:ℚ) (1808869078213,1808869078236) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (335549/2097152:ℚ) (547733896402,547733896416) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw17,pw12,![pw79,pw80,pw81,pw82]⟩

private def pw83 := cornerPower qLo qHi (25547741/33554432:ℚ) (6491492827140,6491492827162) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (33172515/33554432:ℚ) (9820200861120,9820200861124) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (8770525/33554432:ℚ) (1192350216851,1192350216872) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (381917/33554432:ℚ) (8301950922,8301950925) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw17,pw64,![pw83,pw84,pw85,pw86]⟩

private def gap9Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw43.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw87 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def pw88 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def shift_110100 : Fin 3 → ℚ := ![(2159031/2097152:ℚ), (1075667/2097152:ℚ), (-1877513/4194304:ℚ)]

private def mixed_110100 : ℚ := (-80279/262144:ℚ)

private def form_110100 : CornerBilinear := cornerBilinearOf 1 shift_110100 mixed_110100

private theorem check_110100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110100) (cross:=mixed_110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110100) (ps:=profiles) box_110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt14 pt17 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw87,pw88,pw44,pw43] (by decide +kernel) (gx:=gap9Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_110101 : RayRectangle := box_11010.half false true

private def box_1101010 : RayRectangle := box_110101.half false false

private def pw89 := cornerPower qLo qHi (20350429/33554432:ℚ) (4526720420572,4526720420599) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (29981219/33554432:ℚ) (8365547607166,8365547607179) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (7767517/33554432:ℚ) (983575173375,983575173394) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (9009699/33554432:ℚ) (1244295792378,1244295792398) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw27,pw12,![pw89,pw90,pw91,pw92]⟩

private def pw93 := cornerPower qLo qHi (13040961/16777216:ℚ) (6707933949202,6707933949223) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (16319167/16777216:ℚ) (9570744549556,9570744549562) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (2555201/16777216:ℚ) (506545366248,506545366261) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (1639103/16777216:ℚ) (250615392923,250615392932) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw27,pw64,![pw93,pw94,pw95,pw96]⟩

private def pw97 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw98 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap10Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw98.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw98 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw99 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw100 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def pw101 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def shift_1101010 : Fin 3 → ℚ := ![(1505347/2097152:ℚ), (456123/1048576:ℚ), (-1517981/4194304:ℚ)]

private def mixed_1101010 : ℚ := (2401/65536:ℚ)

private def form_1101010 : CornerBilinear := cornerBilinearOf 1 shift_1101010 mixed_1101010

private theorem check_1101010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1101010) (cross:=mixed_1101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1101010) (ps:=profiles) box_1101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt18 pt19 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw87,pw99,pw100,pw101] (by decide +kernel) (gx:=gap10Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_1101011 : RayRectangle := box_110101.half false true

private def pw102 := cornerPower qLo qHi (13203263/16777216:ℚ) (6840733726193,6840733726214) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (16156865/16777216:ℚ) (9420318273031,9420318273037) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (620351/16777216:ℚ) (53728298009,53728298014) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (3573953/16777216:ℚ) (862154411797,862154411815) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw3,pw64,![pw102,pw103,pw104,pw105]⟩

private def gap11Cap : ℚ := 4*(pw97.cert.values.hi)

private theorem gap11 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_uniform pw97 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw106 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def shift_1101011 : Fin 3 → ℚ := ![(832183/2097152:ℚ), (1656201/4194304:ℚ), (-611867/2097152:ℚ)]

private def mixed_1101011 : ℚ := (313455/524288:ℚ)

private def form_1101011 : CornerBilinear := cornerBilinearOf 1 shift_1101011 mixed_1101011

private theorem check_1101011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1101011) (cross:=mixed_1101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1101011) (ps:=profiles) box_1101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt20 pt10 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw99,pw43,pw106] (by decide +kernel) (gx:=gap11Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private theorem check_110101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110101 :=
  adaptiveCornerCheck_split box_110101 false check_1101010 check_1101011

private theorem check_11010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11010 :=
  adaptiveCornerCheck_split box_11010 false check_110100 check_110101

private def box_11011 : RayRectangle := box_1101.half true true

private def box_110110 : RayRectangle := box_11011.half false false

private def pw107 := cornerPower qLo qHi (3767453/4194304:ℚ) (8435709788297,8435709788310) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (4621155/4194304:ℚ) (11660363028578,11660363028593) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (621725/4194304:ℚ) (485253297240,485253297253) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw17,pw0,![pw107,pw108,pw109,pw109]⟩

private def pw110 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def shift_110110 : Fin 3 → ℚ := ![(558123/524288:ℚ), (1318951/4194304:ℚ), (-767669/4194304:ℚ)]

private def mixed_110110 : ℚ := (-185045/524288:ℚ)

private def form_110110 : CornerBilinear := cornerBilinearOf 1 shift_110110 mixed_110110

private theorem check_110110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110110) (cross:=mixed_110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110110) (ps:=profiles) box_110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt16 pt18 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw110,pw46,pw42,pw106] (by decide +kernel) (gx:=gap9Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_110111 : RayRectangle := box_11011.half false true

private def box_1101110 : RayRectangle := box_110111.half false false

private def pw111 := cornerPower qLo qHi (30987235/33554432:ℚ) (8814800687462,8814800687472) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (36121629/33554432:ℚ) (11239485610586,11239485610598) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (1627107/33554432:ℚ) (82571514093,82571514099) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw27,pw0,![pw111,pw112,pw113,pw113]⟩

private def pw114 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def pw115 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def shift_1101110 : Fin 3 → ℚ := ![(2503261/2097152:ℚ), (2908671/8388608:ℚ), (-1024439/4194304:ℚ)]

private def mixed_1101110 : ℚ := (-156715/262144:ℚ)

private def form_1101110 : CornerBilinear := cornerBilinearOf 1 shift_1101110 mixed_1101110

private theorem check_1101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1101110) (cross:=mixed_1101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1101110) (ps:=profiles) box_1101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt22 pt20 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw52,pw114,pw101,pw115] (by decide +kernel) (gx:=gap10Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_1101111 : RayRectangle := box_110111.half false true

private def box_11011110 : RayRectangle := box_1101111.half true false

private def box_110111100 : RayRectangle := box_11011110.half false false

private def pw116 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (28722257/33554432:ℚ) (7815654954257,7815654954273) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (34192303/33554432:ℚ) (10302972847058,10302972847063) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (3556433/33554432:ℚ) (285155113848,285155113858) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (637871/33554432:ℚ) (18717702424,18717702427) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw27,pw116,![pw117,pw118,pw119,pw120]⟩

private def pw121 := cornerPower qLo qHi (26406609/33554432:ℚ) (6840767805355,6840767805375) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (32313647/33554432:ℚ) (9420279922159,9420279922165) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (3337937/33554432:ℚ) (257891394873,257891394883) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (5050671/33554432:ℚ) (497193625967,497193625980) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw97,pw64,![pw121,pw122,pw123,pw124]⟩

private def pw125 := cornerPower qLo qHi (14585323/16777216:ℚ) (8009920142771,8009920142786) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (16871957/16777216:ℚ) (10089650601812,10089650601815) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (953835/16777216:ℚ) (106250447773,106250447780) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (1143317/16777216:ℚ) (141597917979,141597917986) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw97,pw116,![pw125,pw126,pw127,pw128]⟩

private def pw129 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw130 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap12Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw130.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw130 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap13Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw57.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw57 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110111100 : Fin 3 → ℚ := ![(1466101/1048576:ℚ), (3686177/8388608:ℚ), (-790587/2097152:ℚ)]

private def mixed_110111100 : ℚ := (-61851/65536:ℚ)

private def form_110111100 : CornerBilinear := cornerBilinearOf 1 shift_110111100 mixed_110111100

private theorem check_110111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110111100) (cross:=mixed_110111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110111100) (ps:=profiles) box_110111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt24 pt25 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw88,pw115,pw115] (by decide +kernel) (gx:=gap12Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_110111101 : RayRectangle := box_11011110.half false true

private def box_1101111010 : RayRectangle := box_110111101.half true false

private def pw131 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (27649609/33554432:ℚ) (7358115995130,7358115995148) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (33167799/33554432:ℚ) (9817988190850,9817988190854) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (2483785/33554432:ℚ) (161430097773,161430097780) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (3807671/33554432:ℚ) (317736448495,317736448506) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw97,pw131,![pw132,pw133,pw134,pw135]⟩

private def pw136 := cornerPower qLo qHi (14078615/16777216:ℚ) (7573372427792,7573372427809) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (16330089/16777216:ℚ) (9580898940945,9580898940951) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (447127/16777216:ℚ) (31975030647,31975030651) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (2698601/16777216:ℚ) (552336224057,552336224071) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw3,pw131,![pw136,pw137,pw138,pw139]⟩

private def gap14Cap : ℚ := 4*(pw129.cert.values.hi)

private theorem gap14 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_uniform pw129 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap15Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (13/16:ℚ) pw57.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((13/16:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw57 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw140 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw141 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def shift_1101111010 : Fin 3 → ℚ := ![(7141107/1048576:ℚ), (5689569/8388608:ℚ), (-43883/65536:ℚ)]

private def mixed_1101111010 : ℚ := (-63463/8192:ℚ)

private def form_1101111010 : CornerBilinear := cornerBilinearOf 1 shift_1101111010 mixed_1101111010

private theorem check_1101111010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1101111010) (cross:=mixed_1101111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1101111010) (ps:=profiles) box_1101111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt27 pt21 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw140,pw99,pw98,pw141] (by decide +kernel) (gx:=gap14Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_1101111011 : RayRectangle := box_110111101.half true true

private def box_11011110110 : RayRectangle := box_1101111011.half false false

private def pw142 := cornerPower qLo qHi (27877397/33554432:ℚ) (7454426018284,7454426018302) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (32940011/33554432:ℚ) (9711333094091,9711333094096) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (1662997/33554432:ℚ) (85476814015,85476814020) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (4628459/33554432:ℚ) (432947673480,432947673493) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw129,pw131,![pw142,pw143,pw144,pw145]⟩

private def pw146 := cornerPower qLo qHi (29428359/33554432:ℚ) (8122369467633,8122369467648) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (33486201/33554432:ℚ) (9967789876291,9967789876294) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (1116807/33554432:ℚ) (45476514274,45476514279) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (3077497/33554432:ℚ) (226735010767,226735010776) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw129,pw116,![pw146,pw147,pw148,pw149]⟩

private def pw150 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def pw151 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap16Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw151.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw151 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap17Cap : ℚ := cornerBlendUpper qHi (13/16:ℚ) (7/8:ℚ) pw62.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((13/16:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw62 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw152 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def shift_11011110110 : Fin 3 → ℚ := ![(685525/524288:ℚ), (4611781/8388608:ℚ), (-532311/1048576:ℚ)]

private def mixed_11011110110 : ℚ := (-29925/32768:ℚ)

private def form_11011110110 : CornerBilinear := cornerBilinearOf 1 shift_11011110110 mixed_11011110110

private theorem check_11011110110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11011110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11011110110) (cross:=mixed_11011110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11011110110) (ps:=profiles) box_11011110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt26 pt29 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw110,pw88,pw152,pw115] (by decide +kernel) (gx:=gap16Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_11011110111 : RayRectangle := box_1101111011.half false true

private def pw153 := cornerPower qLo qHi (29708225/33554432:ℚ) (8245138990920,8245138990934) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (33206335/33554432:ℚ) (9836074044415,9836074044419) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (348097/33554432:ℚ) (7167303030,7167303034) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (3846207/33554432:ℚ) (322848263282,322848263293) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw3,pw116,![pw153,pw154,pw155,pw156]⟩

private def gap18Cap : ℚ := 4*(pw150.cert.values.hi)

private theorem gap18 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_uniform pw150 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw157 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def shift_11011110111 : Fin 3 → ℚ := ![(61221/131072:ℚ), (8782921/16777216:ℚ), (-502419/1048576:ℚ)]

private def mixed_11011110111 : ℚ := (-33/32768:ℚ)

private def form_11011110111 : CornerBilinear := cornerBilinearOf 1 shift_11011110111 mixed_11011110111

private theorem check_11011110111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11011110111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11011110111) (cross:=mixed_11011110111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11011110111) (ps:=profiles) box_11011110111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt30 pt28 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw110,pw99,pw130,pw157] (by decide +kernel) (gx:=gap18Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private theorem check_1101111011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101111011 :=
  adaptiveCornerCheck_split box_1101111011 false check_11011110110 check_11011110111

private theorem check_110111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110111101 :=
  adaptiveCornerCheck_split box_110111101 true check_1101111010 check_1101111011

private theorem check_11011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11011110 :=
  adaptiveCornerCheck_split box_11011110 false check_110111100 check_110111101

private def box_11011111 : RayRectangle := box_1101111.half true true

private def box_110111110 : RayRectangle := box_11011111.half false false

private def pw158 := cornerPower qLo qHi (31646187/33554432:ℚ) (9113743018864,9113743018873) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (35462677/33554432:ℚ) (10916247522078,10916247522088) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (188907/33554432:ℚ) (2720344697,2720344700) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw97,pw0,![pw158,pw159,pw160,pw160]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw29.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw29 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw161 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def shift_110111110 : Fin 3 → ℚ := ![(129633/65536:ℚ), (5960909/16777216:ℚ), (-73619/262144:ℚ)]

private def mixed_110111110 : ℚ := (-210563/131072:ℚ)

private def form_110111110 : CornerBilinear := cornerBilinearOf 1 shift_110111110 mixed_110111110

private theorem check_110111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110111110) (cross:=mixed_110111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110111110) (ps:=profiles) box_110111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt23 pt26 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw161,pw98,pw152] (by decide +kernel) (gx:=gap12Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_110111111 : RayRectangle := box_11011111.half false true

private def box_1101111110 : RayRectangle := box_110111111.half true false

private def box_11011111100 : RayRectangle := box_1101111110.half false false

private def pw162 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (30381439/33554432:ℚ) (8543233150309,8543233150321) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (34630273/33554432:ℚ) (10512924209569,10512924209575) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (1021311/33554432:ℚ) (39469237639,39469237643) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (1075841/33554432:ℚ) (42861085934,42861085939) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw97,pw162,![pw163,pw164,pw165,pw166]⟩

private def pw167 := cornerPower qLo qHi (30717687/33554432:ℚ) (8693579900521,8693579900532) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (34294025/33554432:ℚ) (10351596284410,10351596284415) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (308983/33554432:ℚ) (5933474516,5933474519) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (1788169/33554432:ℚ) (95896275794,95896275800) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw129,pw162,![pw167,pw168,pw169,pw170]⟩

private def gap20Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw29.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw29 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11011111100 : Fin 3 → ℚ := ![(1366065/524288:ℚ), (3120613/8388608:ℚ), (-319287/1048576:ℚ)]

private def mixed_11011111100 : ℚ := (-78535/32768:ℚ)

private def form_11011111100 : CornerBilinear := cornerBilinearOf 1 shift_11011111100 mixed_11011111100

private theorem check_11011111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11011111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11011111100) (cross:=mixed_11011111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11011111100) (ps:=profiles) box_11011111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt33 pt30 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw52,pw72,pw130,pw152] (by decide +kernel) (gx:=gap16Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_11011111101 : RayRectangle := box_1101111110.half false true

private def pw171 := cornerPower qLo qHi (31267533/33554432:ℚ) (8941511802737,8941511802746) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (33744179/33554432:ℚ) (10089776189346,10089776189350) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (189747/33554432:ℚ) (2739541914,2739541917) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (2286899/33554432:ℚ) (141623927946,141623927953) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw3,pw162,![pw171,pw172,pw173,pw174]⟩

private def shift_11011111101 : Fin 3 → ℚ := ![(2012071/262144:ℚ), (8899303/16777216:ℚ), (-127683/262144:ℚ)]

private def mixed_11011111101 : ℚ := (-67495/8192:ℚ)

private def form_11011111101 : CornerBilinear := cornerBilinearOf 1 shift_11011111101 mixed_11011111101

private theorem check_11011111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11011111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11011111101) (cross:=mixed_11011111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11011111101) (ps:=profiles) box_11011111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt34 pt31 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw52,pw88,pw130,pw98] (by decide +kernel) (gx:=gap18Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_1101111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101111110 :=
  adaptiveCornerCheck_split box_1101111110 false check_11011111100 check_11011111101

private def box_1101111111 : RayRectangle := box_110111111.half true true

private def pw175 := cornerPower qLo qHi (16293501/16777216:ℚ) (9546898027122,9546898027128) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (17260931/16777216:ℚ) (10460809303829,10460809303835) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (483715/16777216:ℚ) (36220226640,36220226644) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw175,pw176,pw177,pw177]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (1:ℚ) pw52.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw52 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1101111111 : Fin 3 → ℚ := ![(983297/1048576:ℚ), (2650859/8388608:ℚ), (-270893/1048576:ℚ)]

private def mixed_1101111111 : ℚ := (-54721/65536:ℚ)

private def form_1101111111 : CornerBilinear := cornerBilinearOf 1 shift_1101111111 mixed_1101111111

private theorem check_1101111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1101111111) (cross:=mixed_1101111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1101111111) (ps:=profiles) box_1101111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt32 pt35 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw99,pw72,pw151,pw152] (by decide +kernel) (gx:=gap14Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_110111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110111111 :=
  adaptiveCornerCheck_split box_110111111 true check_1101111110 check_1101111111

private theorem check_11011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11011111 :=
  adaptiveCornerCheck_split box_11011111 false check_110111110 check_110111111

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

private def box_1110000 : RayRectangle := box_111000.half true false

private def pw178 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (23193031/33554432:ℚ) (5569088088342,5569088088367) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (31332921/33554432:ℚ) (8971166934683,8971166934692) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (2221511/33554432:ℚ) (135259712222,135259712229) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (10361401/33554432:ℚ) (1552901296457,1552901296479) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw3,pw178,![pw179,pw180,pw181,pw182]⟩

private def pw183 := cornerPower qLo qHi (23284217/33554432:ℚ) (5603831509660,5603831509684) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (27047431/33554432:ℚ) (7105745959684,7105745959704) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (1881607/33554432:ℚ) (103958901070,103958901076) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (18658823/33554432:ℚ) (3945004539896,3945004539924) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw17,pw12,![pw183,pw184,pw185,pw186]⟩

private def pw187 := cornerPower qLo qHi (25578077/33554432:ℚ) (6503714204760,6503714204781) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (28947875/33554432:ℚ) (7913184255711,7913184255726) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (3782051/33554432:ℚ) (314354636819,314354636829) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (16364963/33554432:ℚ) (3204449519027,3204449519054) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw17,pw178,![pw187,pw188,pw189,pw190]⟩

private def gap22Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw42.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw42 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1110000 : Fin 3 → ℚ := ![(2255843/4194304:ℚ), (1151725/4194304:ℚ), (-107391/2097152:ℚ)]

private def mixed_1110000 : ℚ := (-89317/524288:ℚ)

private def form_1110000 : CornerBilinear := cornerBilinearOf 1 shift_1110000 mixed_1110000

private theorem check_1110000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110000) (cross:=mixed_1110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110000) (ps:=profiles) box_1110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt37 pt38 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw87,pw52,pw115,pw13] (by decide +kernel) (gx:=gap2Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private def box_1110001 : RayRectangle := box_111000.half true true

private def box_11100010 : RayRectangle := box_1110001.half false false

private def pw191 := cornerPower qLo qHi (769625/1048576:ℚ) (6125007903604,6125007903628) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (934311/1048576:ℚ) (8328753019797,8328753019810) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (16807/1048576:ℚ) (14282966574,14282966578) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (410023/1048576:ℚ) (2257695962373,2257695962399) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw27,pw178,![pw191,pw192,pw193,pw194]⟩

private def pw195 := cornerPower qLo qHi (13520263/16777216:ℚ) (7102870985831,7102870985850) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (15839865/16777216:ℚ) (9129058508233,9129058508242) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (1159801/16777216:ℚ) (144847262144,144847262151) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (5354105/16777216:ℚ) (1636086559298,1636086559321) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw27,pw64,![pw195,pw196,pw197,pw198]⟩

private def gap23Cap : ℚ := 4*(pw97.cert.values.hi)

private theorem gap23 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_uniform pw97 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap24Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw31.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw31 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw199 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def shift_11100010 : Fin 3 → ℚ := ![(-1671331/1048576:ℚ), (2412915/4194304:ℚ), (-1116343/2097152:ℚ)]

private def mixed_11100010 : ℚ := (800969/262144:ℚ)

private def form_11100010 : CornerBilinear := cornerBilinearOf 1 shift_11100010 mixed_11100010

private theorem check_11100010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11100010) (cross:=mixed_11100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11100010) (ps:=profiles) box_11100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt21 pt40 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw45,pw152,pw199] (by decide +kernel) (gx:=gap23Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_11100011 : RayRectangle := box_1110001.half false true

private def pw200 := cornerPower qLo qHi (27814469/33554432:ℚ) (7427773515667,7427773515685) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (30905787/33554432:ℚ) (8778106695194,8778106695205) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (5739963/33554432:ℚ) (608956247039,608956247053) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (14128571/33554432:ℚ) (2538669798114,2538669798140) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw17,pw64,![pw200,pw201,pw202,pw203]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw98.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw98 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11100011 : Fin 3 → ℚ := ![(266405/2097152:ℚ), (6042593/16777216:ℚ), (-122877/524288:ℚ)]

private def mixed_11100011 : ℚ := (88067/131072:ℚ)

private def form_11100011 : CornerBilinear := cornerBilinearOf 1 shift_11100011 mixed_11100011

private theorem check_11100011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11100011) (cross:=mixed_11100011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11100011) (ps:=profiles) box_11100011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt41 pt39 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw140,pw45,pw157,pw42] (by decide +kernel) (gx:=gap25Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_1110001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110001 :=
  adaptiveCornerCheck_split box_1110001 false check_11100010 check_11100011

private theorem check_111000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111000 :=
  adaptiveCornerCheck_split box_111000 true check_1110000 check_1110001

private def box_111001 : RayRectangle := box_11100.half false true

private def pw204 := cornerPower qLo qHi (12413313/16777216:ℚ) (6203487127550,6203487127573) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (12752511/16777216:ℚ) (6474297135569,6474297135591) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (4363903/16777216:ℚ) (1183158455133,1183158455153) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw204,pw205,pw206,pw205]⟩

private def pw207 := cornerPower qLo qHi (14533707/16777216:ℚ) (7965038835609,7965038835624) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (14826421/16777216:ℚ) (8220790064393,8220790064406) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (6437813/16777216:ℚ) (2191214336009,2191214336035) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (10632117/16777216:ℚ) (4853093881963,4853093881989) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw12,pw64,![pw207,pw208,pw209,pw210]⟩

private def shift_111001 : Fin 3 → ℚ := ![(2072967/4194304:ℚ), (584355/2097152:ℚ), (-156353/1048576:ℚ)]

private def mixed_111001 : ℚ := (36183/131072:ℚ)

private def form_111001 : CornerBilinear := cornerBilinearOf 1 shift_111001 mixed_111001

private theorem check_111001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111001) (cross:=mixed_111001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111001) (ps:=profiles) box_111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt42 pt43 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw52,pw199,pw87] (by decide +kernel) (gx:=gap4Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private theorem check_11100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100 :=
  adaptiveCornerCheck_split box_11100 false check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half true true

private def box_111010 : RayRectangle := box_11101.half false false

private def box_1110100 : RayRectangle := box_111010.half false false

private def box_11101000 : RayRectangle := box_1110100.half true false

private def box_111010000 : RayRectangle := box_11101000.half false false

private def box_1110100000 : RayRectangle := box_111010000.half true false

private def pw211 := cornerPower qLo qHi (3314411/4194304:ℚ) (6885444291096,6885444291117) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (4025621/4194304:ℚ) (9370113302676,9370113302683) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (93461/4194304:ℚ) (24076603589,24076603593) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (1142037/4194304:ℚ) (1272120684205,1272120684226) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw97,pw64,![pw211,pw212,pw213,pw214]⟩

private def pw215 := cornerPower qLo qHi (28191599/33554432:ℚ) (7588029265032,7588029265050) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (32625809/33554432:ℚ) (9564923976858,9564923976864) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (1168529/33554432:ℚ) (48859576625,48859576629) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (7459985/33554432:ℚ) (922572631076,922572631094) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw97,pw131,![pw215,pw216,pw217,pw218]⟩

private def gap26Cap : ℚ := 4*(pw129.cert.values.hi)

private theorem gap26 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_uniform pw129 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1110100000 : Fin 3 → ℚ := ![(23549/524288:ℚ), (5689569/8388608:ℚ), (-43883/65536:ℚ)]

private def mixed_1110100000 : ℚ := (74393/65536:ℚ)

private def form_1110100000 : CornerBilinear := cornerBilinearOf 1 shift_1110100000 mixed_1110100000

private theorem check_1110100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110100000) (cross:=mixed_1110100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110100000) (ps:=profiles) box_1110100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt28 pt45 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw140,pw99,pw130,pw101] (by decide +kernel) (gx:=gap26Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_1110100001 : RayRectangle := box_111010000.half true true

private def box_11101000010 : RayRectangle := box_1110100001.half false false

private def pw219 := cornerPower qLo qHi (3523943/4194304:ℚ) (7588005801645,7588005801662) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (4078233/4194304:ℚ) (9564949533403,9564949533408) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (15001/4194304:ℚ) (1325337019,1325337022) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (801433/4194304:ℚ) (725672308503,725672308518) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw129,pw131,![pw219,pw220,pw221,pw222]⟩

private def pw223 := cornerPower qLo qHi (936779/1048576:ℚ) (8363650008293,8363650008306) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (1029301/1048576:ℚ) (9710221466366,9710221466371) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (13493/1048576:ℚ) (10084213555,10084213558) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (144565/1048576:ℚ) (432595020853,432595020865) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw129,pw116,![pw223,pw224,pw225,pw226]⟩

private def gap27Cap : ℚ := 4*(pw150.cert.values.hi)

private theorem gap27 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_uniform pw150 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_11101000010 : Fin 3 → ℚ := ![(3537031/524288:ℚ), (8782921/16777216:ℚ), (-502419/1048576:ℚ)]

private def mixed_11101000010 : ℚ := (-234389/32768:ℚ)

private def form_11101000010 : CornerBilinear := cornerBilinearOf 1 shift_11101000010 mixed_11101000010

private theorem check_11101000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101000010) (cross:=mixed_11101000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101000010) (ps:=profiles) box_11101000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt31 pt47 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw110,pw99,pw151,pw141] (by decide +kernel) (gx:=gap27Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_11101000011 : RayRectangle := box_1110100001.half false true

private def pw227 := cornerPower qLo qHi (29976981/33554432:ℚ) (8363673445390,8363673445403) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (32937579/33554432:ℚ) (9710196701760,9710196701765) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (1480299/33554432:ℚ) (71078969021,71078969026) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (5674603/33554432:ℚ) (598002645631,598002645645) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw97,pw116,![pw227,pw228,pw229,pw230]⟩

private def gap28Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw151.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw151 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11101000011 : Fin 3 → ℚ := ![(524207/524288:ℚ), (11795745/16777216:ℚ), (-368405/524288:ℚ)]

private def mixed_11101000011 : ℚ := (1/16384:ℚ)

private def form_11101000011 : CornerBilinear := cornerBilinearOf 1 shift_11101000011 mixed_11101000011

private theorem check_11101000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101000011) (cross:=mixed_11101000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101000011) (ps:=profiles) box_11101000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt48 pt46 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw110,pw99,pw130,pw43] (by decide +kernel) (gx:=gap28Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private theorem check_1110100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110100001 :=
  adaptiveCornerCheck_split box_1110100001 false check_11101000010 check_11101000011

private theorem check_111010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111010000 :=
  adaptiveCornerCheck_split box_111010000 true check_1110100000 check_1110100001

private def box_111010001 : RayRectangle := box_11101000.half false true

private def pw231 := cornerPower qLo qHi (29977141/33554432:ℚ) (8363744199036,8363744199050) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (32937419/33554432:ℚ) (9710121940827,9710121940832) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (3577291/33554432:ℚ) (287810342465,287810342475) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (7771595/33554432:ℚ) (984393747923,984393747941) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw27,pw116,![pw231,pw232,pw233,pw234]⟩

private def gap29Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw130.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw130 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111010001 : Fin 3 → ℚ := ![(-1313565/524288:ℚ), (919237/1048576:ℚ), (-1889619/2097152:ℚ)]

private def mixed_111010001 : ℚ := (262539/65536:ℚ)

private def form_111010001 : CornerBilinear := cornerBilinearOf 1 shift_111010001 mixed_111010001

private theorem check_111010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010001) (cross:=mixed_111010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010001) (ps:=profiles) box_111010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt49 pt41 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw110,pw99,pw98,pw100] (by decide +kernel) (gx:=gap29Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private theorem check_11101000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101000 :=
  adaptiveCornerCheck_split box_11101000 false check_111010000 check_111010001

private def box_11101001 : RayRectangle := box_1110100.half true true

private def box_111010010 : RayRectangle := box_11101001.half false false

private def box_1110100100 : RayRectangle := box_111010010.half true false

private def box_11101001000 : RayRectangle := box_1110100100.half false false

private def pw235 := cornerPower qLo qHi (31622663/33554432:ℚ) (9103007794908,9103007794917) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (33389049/33554432:ℚ) (9921993100782,9921993100785) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (883193/33554432:ℚ) (31350452537,31350452541) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (2980345/33554432:ℚ) (215495555737,215495555745) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw129,pw162,![pw235,pw236,pw237,pw238]⟩

private def shift_11101001000 : Fin 3 → ℚ := ![(1465563/524288:ℚ), (8899303/16777216:ℚ), (-127683/262144:ℚ)]

private def mixed_11101001000 : ℚ := (-86427/32768:ℚ)

private def form_11101001000 : CornerBilinear := cornerBilinearOf 1 shift_11101001000 mixed_11101001000

private theorem check_11101001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101001000) (cross:=mixed_11101001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101001000) (ps:=profiles) box_11101001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt35 pt48 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw88,pw151,pw115] (by decide +kernel) (gx:=gap27Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_11101001001 : RayRectangle := box_1110100100.half false true

private def pw239 := cornerPower qLo qHi (31763241/33554432:ℚ) (9167230233488,9167230233496) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (33248471/33554432:ℚ) (9855863519033,9855863519037) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (1791191/33554432:ℚ) (96153268736,96153268742) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (3888343/33554432:ℚ) (328472004681,328472004692) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw97,pw162,![pw239,pw240,pw241,pw242]⟩

private def shift_11101001001 : Fin 3 → ℚ := ![(2491585/524288:ℚ), (7873281/16777216:ℚ), (-228317/524288:ℚ)]

private def mixed_11101001001 : ℚ := (-140525/32768:ℚ)

private def form_11101001001 : CornerBilinear := cornerBilinearOf 1 shift_11101001001 mixed_11101001001

private theorem check_11101001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101001001) (cross:=mixed_11101001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101001001) (ps:=profiles) box_11101001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt51 pt49 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw99,pw130,pw157] (by decide +kernel) (gx:=gap28Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_1110100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110100100 :=
  adaptiveCornerCheck_split box_1110100100 false check_11101001000 check_11101001001

private def box_1110100101 : RayRectangle := box_111010010.half true true

private def box_11101001010 : RayRectangle := box_1110100101.half false false

private def pw243 := cornerPower qLo qHi (32864923/33554432:ℚ) (9676269623758,9676269623763) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (34243941/33554432:ℚ) (10327645415206,10327645415211) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (1738085/33554432:ℚ) (91674212323,91674212329) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw129,pw0,![pw243,pw244,pw245,pw245]⟩

private def shift_11101001010 : Fin 3 → ℚ := ![(-988977/524288:ℚ), (2650859/8388608:ℚ), (-270893/1048576:ℚ)]

private def mixed_11101001010 : ℚ := (77209/32768:ℚ)

private def form_11101001010 : CornerBilinear := cornerBilinearOf 1 shift_11101001010 mixed_11101001010

private theorem check_11101001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101001010) (cross:=mixed_11101001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101001010) (ps:=profiles) box_11101001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt36 pt51 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw99,pw88,pw130,pw152] (by decide +kernel) (gx:=gap27Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_11101001011 : RayRectangle := box_1110100101.half false true

private def pw246 := cornerPower qLo qHi (33104819/33554432:ℚ) (9788456645419,9788456645423) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (34004045/33554432:ℚ) (10213208026945,10213208026949) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (2546765/33554432:ℚ) (167965766191,167965766198) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw97,pw0,![pw246,pw247,pw248,pw248]⟩

private def shift_11101001011 : Fin 3 → ℚ := ![(234185/65536:ℚ), (2439261/16777216:ℚ), (-47183/524288:ℚ)]

private def mixed_11101001011 : ℚ := (-49659/16384:ℚ)

private def form_11101001011 : CornerBilinear := cornerBilinearOf 1 shift_11101001011 mixed_11101001011

private theorem check_11101001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101001011) (cross:=mixed_11101001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101001011) (ps:=profiles) box_11101001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt51 pt53 pt52 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw99,pw88,pw152,pw98] (by decide +kernel) (gx:=gap28Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_1110100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110100101 :=
  adaptiveCornerCheck_split box_1110100101 false check_11101001010 check_11101001011

private theorem check_111010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111010010 :=
  adaptiveCornerCheck_split box_111010010 true check_1110100100 check_1110100101

private def box_111010011 : RayRectangle := box_11101001.half false true

private def box_1110100110 : RayRectangle := box_111010011.half true false

private def pw249 := cornerPower qLo qHi (31751645/33554432:ℚ) (9161926347874,9161926347882) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (33260067/33554432:ℚ) (9861312239123,9861312239127) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (3899939/33554432:ℚ) (330025963423,330025963434) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (5997091/33554432:ℚ) (652755254936,652755254951) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw27,pw162,![pw249,pw250,pw251,pw252]⟩

private def shift_1110100110 : Fin 3 → ℚ := ![(110479/131072:ℚ), (11972619/16777216:ℚ), (-5855/8192:ℚ)]

private def mixed_1110100110 : ℚ := (2939/16384:ℚ)

private def form_1110100110 : CornerBilinear := cornerBilinearOf 1 shift_1110100110 mixed_1110100110

private theorem check_1110100110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110100110) (cross:=mixed_1110100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110100110) (ps:=profiles) box_1110100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt52 pt50 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw99,pw98,pw43] (by decide +kernel) (gx:=gap29Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_1110100111 : RayRectangle := box_111010011.half true true

private def pw253 := cornerPower qLo qHi (33440255/33554432:ℚ) (9946121551354,9946121551357) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (33668609/33554432:ℚ) (10053985799307,10053985799311) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (4308481/33554432:ℚ) (386477022186,386477022197) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw27,pw0,![pw253,pw254,pw255,pw255]⟩

private def shift_1110100111 : Fin 3 → ℚ := ![(1566413/262144:ℚ), (-79431/16777216:ℚ), (27015/524288:ℚ)]

private def mixed_1110100111 : ℚ := (-43379/8192:ℚ)

private def form_1110100111 : CornerBilinear := cornerBilinearOf 1 shift_1110100111 mixed_1110100111

private theorem check_1110100111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110100111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110100111) (cross:=mixed_1110100111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110100111) (ps:=profiles) box_1110100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt52 pt54 pt55 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw99,pw88,pw115,pw157] (by decide +kernel) (gx:=gap29Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_111010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111010011 :=
  adaptiveCornerCheck_split box_111010011 true check_1110100110 check_1110100111

private theorem check_11101001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101001 :=
  adaptiveCornerCheck_split box_11101001 false check_111010010 check_111010011

private theorem check_1110100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110100 :=
  adaptiveCornerCheck_split box_1110100 true check_11101000 check_11101001

private def box_1110101 : RayRectangle := box_111010.half false true

private def box_11101010 : RayRectangle := box_1110101.half true false

private def pw256 := cornerPower qLo qHi (7557959/8388608:ℚ) (8476652680845,8476652680857) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (8170681/8388608:ℚ) (9591383830872,9591383830878) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (1879225/8388608:ℚ) (933753494754,933753494772) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (2927801/8388608:ℚ) (1885545492749,1885545492773) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw17,pw116,![pw256,pw257,pw258,pw259]⟩

private def pw260 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def shift_11101010 : Fin 3 → ℚ := ![(-1792279/2097152:ℚ), (11245811/16777216:ℚ), (-1358711/2097152:ℚ)]

private def mixed_11101010 : ℚ := (32453/16384:ℚ)

private def form_11101010 : CornerBilinear := cornerBilinearOf 1 shift_11101010 mixed_11101010

private theorem check_11101010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101010) (cross:=mixed_11101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101010) (ps:=profiles) box_11101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt50 pt42 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw110,pw99,pw43,pw260] (by decide +kernel) (gx:=gap25Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_11101011 : RayRectangle := box_1110101.half true true

private def box_111010110 : RayRectangle := box_11101011.half true false

private def pw261 := cornerPower qLo qHi (31831981/33554432:ℚ) (9198694424815,9198694424823) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (33179731/33554432:ℚ) (9823586846802,9823586846806) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (8013907/33554432:ℚ) (1033482091633,1033482091651) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (10111059/33554432:ℚ) (1493855666711,1493855666733) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw17,pw162,![pw261,pw262,pw263,pw264]⟩

private def shift_111010110 : Fin 3 → ℚ := ![(-598569/2097152:ℚ), (3584713/4194304:ℚ), (-900287/1048576:ℚ)]

private def mixed_111010110 : ℚ := (174359/131072:ℚ)

private def form_111010110 : CornerBilinear := cornerBilinearOf 1 shift_111010110 mixed_111010110

private theorem check_111010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010110) (cross:=mixed_111010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010110) (ps:=profiles) box_111010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt55 pt57 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw99,pw43,pw106] (by decide +kernel) (gx:=gap25Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_111010111 : RayRectangle := box_11101011.half true true

private def pw265 := cornerPower qLo qHi (16729895/16777216:ℚ) (9955332211976,9955332211979) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (16824537/16777216:ℚ) (10044741547055,10044741547059) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (4241625/16777216:ℚ) (1131045320266,1131045320285) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw17,pw0,![pw265,pw266,pw267,pw267]⟩

private def pw268 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def shift_111010111 : Fin 3 → ℚ := ![(1104801/2097152:ℚ), (88649/131072:ℚ), (-700835/1048576:ℚ)]

private def mixed_111010111 : ℚ := (60801/131072:ℚ)

private def form_111010111 : CornerBilinear := cornerBilinearOf 1 shift_111010111 mixed_111010111

private theorem check_111010111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010111) (cross:=mixed_111010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010111) (ps:=profiles) box_111010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt55 pt56 pt58 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw99,pw88,pw101,pw268] (by decide +kernel) (gx:=gap25Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_11101011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101011 :=
  adaptiveCornerCheck_split box_11101011 true check_111010110 check_111010111

private theorem check_1110101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110101 :=
  adaptiveCornerCheck_split box_1110101 true check_11101010 check_11101011

private theorem check_111010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111010 :=
  adaptiveCornerCheck_split box_111010 false check_1110100 check_1110101

private def box_111011 : RayRectangle := box_11101.half false true

private def box_1110110 : RayRectangle := box_111011.half true false

private def pw269 := cornerPower qLo qHi (31395793/33554432:ℚ) (8999715156200,8999715156209) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (31518767/33554432:ℚ) (9055650534571,9055650534580) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (14741551/33554432:ℚ) (2715443406563,2715443406590) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (18935855/33554432:ℚ) (4038241952256,4038241952284) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw12,pw116,![pw269,pw270,pw271,pw272]⟩

private def pw273 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def shift_1110110 : Fin 3 → ℚ := ![(2407431/4194304:ℚ), (2626911/8388608:ℚ), (-409203/2097152:ℚ)]

private def mixed_1110110 : ℚ := (22247/131072:ℚ)

private def form_1110110 : CornerBilinear := cornerBilinearOf 1 shift_1110110 mixed_1110110

private theorem check_1110110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110110) (cross:=mixed_1110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110110) (ps:=profiles) box_1110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt57 pt44 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw52,pw99,pw273,pw51] (by decide +kernel) (gx:=gap4Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_1110111 : RayRectangle := box_111011.half true true

private def box_11101110 : RayRectangle := box_1110111.half true false

private def box_111011100 : RayRectangle := box_11101110.half false false

private def pw274 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (15306947/16777216:ℚ) (8647067625745,8647067625757) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (16150333/16777216:ℚ) (9414282647487,9414282647494) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (5664573/16777216:ℚ) (1788984694077,1788984694101) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (7761725/16777216:ℚ) (2947238941951,2947238941978) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw274,pw116,![pw275,pw276,pw277,pw278]⟩

private def pw279 := cornerPower qLo qHi (15996233/16777216:ℚ) (9272307582759,9272307582766) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (16509623/16777216:ℚ) (9748383801193,9748383801198) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (6023863/16777216:ℚ) (1972139619224,1972139619249) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (7072439/16777216:ℚ) (2543315460024,2543315460051) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw274,pw162,![pw279,pw280,pw281,pw282]⟩

private def gap30Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw43.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111011100 : Fin 3 → ℚ := ![(-86683/131072:ℚ), (7957785/8388608:ℚ), (-994715/1048576:ℚ)]

private def mixed_111011100 : ℚ := (221573/131072:ℚ)

private def form_111011100 : CornerBilinear := cornerBilinearOf 1 shift_111011100 mixed_111011100

private theorem check_111011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111011100) (cross:=mixed_111011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111011100) (ps:=profiles) box_111011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt57 pt58 pt61 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw99,pw106,pw273] (by decide +kernel) (gx:=gap30Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_111011101 : RayRectangle := box_11101110.half false true

private def pw283 := cornerPower qLo qHi (16213965/16777216:ℚ) (9473139932478,9473139932484) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (16291891/16777216:ℚ) (9545402892880,9545402892886) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (7903283/16777216:ℚ) (3032886544528,3032886544555) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (8951859/16777216:ℚ) (3694976404084,3694976404112) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw12,pw162,![pw283,pw284,pw285,pw286]⟩

private def gap31Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw106.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw106 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111011101 : Fin 3 → ℚ := ![(-3534837/2097152:ℚ), (22359297/16777216:ℚ), (-1369301/1048576:ℚ)]

private def mixed_111011101 : ℚ := (346435/131072:ℚ)

private def form_111011101 : CornerBilinear := cornerBilinearOf 1 shift_111011101 mixed_111011101

private theorem check_111011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111011101) (cross:=mixed_111011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111011101) (ps:=profiles) box_111011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt61 pt62 pt60 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw99,pw42,pw44] (by decide +kernel) (gx:=gap31Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_11101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101110 :=
  adaptiveCornerCheck_split box_11101110 false check_111011100 check_111011101

private def box_11101111 : RayRectangle := box_1110111.half true true

private def box_111011110 : RayRectangle := box_11101111.half false false

private def pw287 := cornerPower qLo qHi (8369207/8388608:ℚ) (9963368117522,9963368117525) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (8408009/8388608:ℚ) (10036681474925,10036681474928) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (3165129/8388608:ℚ) (2133476062121,2133476062147) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw274,pw0,![pw287,pw288,pw289,pw289]⟩

private def shift_111011110 : Fin 3 → ℚ := ![(-107519/1048576:ℚ), (6993375/8388608:ℚ), (-866127/1048576:ℚ)]

private def mixed_111011110 : ℚ := (143447/131072:ℚ)

private def form_111011110 : CornerBilinear := cornerBilinearOf 1 shift_111011110 mixed_111011110

private theorem check_111011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111011110) (cross:=mixed_111011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111011110) (ps:=profiles) box_111011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt58 pt59 pt62 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw99,pw88,pw199,pw260] (by decide +kernel) (gx:=gap30Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_111011111 : RayRectangle := box_11101111.half false true

private def pw290 := cornerPower qLo qHi (16746447/16777216:ℚ) (9970947775018,9970947775021) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (16807985/16777216:ℚ) (10029083409139,10029083409143) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (8419377/16777216:ℚ) (3352732659576,3352732659604) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw290,pw291,pw292,pw292]⟩

private def shift_111011111 : Fin 3 → ℚ := ![(-2314641/1048576:ℚ), (13614741/8388608:ℚ), (-423495/262144:ℚ)]

private def mixed_111011111 : ℚ := (209699/65536:ℚ)

private def form_111011111 : CornerBilinear := cornerBilinearOf 1 shift_111011111 mixed_111011111

private theorem check_111011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111011111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111011111) (cross:=mixed_111011111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111011111) (ps:=profiles) box_111011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt62 pt64 pt63 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw99,pw88,pw28,pw13] (by decide +kernel) (gx:=gap31Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_11101111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101111 :=
  adaptiveCornerCheck_split box_11101111 false check_111011110 check_111011111

private theorem check_1110111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110111 :=
  adaptiveCornerCheck_split box_1110111 true check_11101110 check_11101111

private theorem check_111011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111011 :=
  adaptiveCornerCheck_split box_111011 true check_1110110 check_1110111

private theorem check_11101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101 :=
  adaptiveCornerCheck_split box_11101 false check_111010 check_111011

private theorem check_1110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110 :=
  adaptiveCornerCheck_split box_1110 true check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def pw293 := cornerPower qLo qHi (15302889/16777216:ℚ) (8643434523386,8643434523398) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (14057239/16777216:ℚ) (7555155217676,7555155217693) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (18251543/16777216:ℚ) (11428189599950,11428189599964) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw0,pw64,![pw293,pw294,pw294,pw295]⟩

private def gap32Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw42.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw42 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11110 : Fin 3 → ℚ := ![(1624157/2097152:ℚ), (1162073/8388608:ℚ), (-41089/1048576:ℚ)]

private def mixed_11110 : ℚ := (7367/131072:ℚ)

private def form_11110 : CornerBilinear := cornerBilinearOf 1 shift_11110 mixed_11110

private theorem check_11110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11110) (cross:=mixed_11110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11110) (ps:=profiles) box_11110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt44 pt12 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw52,pw110,pw140,pw78] (by decide +kernel) (gx:=gap32Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half true false

private def pw296 := cornerPower qLo qHi (16328435/16777216:ℚ) (9579360930311,9579360930316) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (15128845/16777216:ℚ) (8488145199157,8488145199170) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (17225997/16777216:ℚ) (10427273312474,10427273312480) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw0,pw116,![pw296,pw297,pw297,pw298]⟩

private def shift_111110 : Fin 3 → ℚ := ![(2593261/4194304:ℚ), (2441081/8388608:ℚ), (-254257/1048576:ℚ)]

private def mixed_111110 : ℚ := (277287/1048576:ℚ)

private def form_111110 : CornerBilinear := cornerBilinearOf 1 shift_111110 mixed_111110

private theorem check_111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111110) (cross:=mixed_111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111110) (ps:=profiles) box_111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt60 pt66 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw99,pw45,pw110,pw161] (by decide +kernel) (gx:=gap32Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_111111 : RayRectangle := box_11111.half true true

private def box_1111110 : RayRectangle := box_111111.half false false

private def box_11111100 : RayRectangle := box_1111110.half true false

private def pw299 := cornerPower qLo qHi (32075457/33554432:ℚ) (9310459763473,9310459763480) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (30839103/33554432:ℚ) (8748106267766,8748106267777) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (22450495/33554432:ℚ) (5289152038092,5289152038118) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (26644799/33554432:ℚ) (6938824569877,6938824569897) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw64,pw116,![pw299,pw300,pw301,pw302]⟩

private def pw303 := cornerPower qLo qHi (16546409/16777216:ℚ) (9782833058932,9782833058937) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (15959447/16777216:ℚ) (9238533826527,9238533826535) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (11765143/16777216:ℚ) (5697985275179,5697985275204) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (12813719/16777216:ℚ) (6523618256674,6523618256696) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw64,pw162,![pw303,pw304,pw305,pw306]⟩

private def shift_11111100 : Fin 3 → ℚ := ![(12921/16384:ℚ), (1604397/16777216:ℚ), (-13113/1048576:ℚ)]

private def mixed_11111100 : ℚ := (1847/32768:ℚ)

private def form_11111100 : CornerBilinear := cornerBilinearOf 1 shift_11111100 mixed_11111100

private theorem check_11111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111100) (cross:=mixed_11111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111100) (ps:=profiles) box_11111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt60 pt63 pt68 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw99,pw99,pw14,pw62] (by decide +kernel) (gx:=gap7Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_11111101 : RayRectangle := box_1111110.half true true

private def box_111111010 : RayRectangle := box_11111101.half false false

private def pw307 := cornerPower qLo qHi (16386187/16777216:ℚ) (9633116913717,9633116913723) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (16119669/16777216:ℚ) (9385967929168,9385967929175) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (9828213/16777216:ℚ) (4284497084970,4284497084998) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (10876789/16777216:ℚ) (5031293335302,5031293335328) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw178,pw162,![pw307,pw308,pw309,pw310]⟩

private def pw311 := cornerPower qLo qHi (33784861/33554432:ℚ) (10109062850042,10109062850046) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (33324003/33554432:ℚ) (9891374392593,9891374392597) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (20741091/33554432:ℚ) (4665222239101,4665222239128) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw178,pw0,![pw311,pw312,pw313,pw313]⟩

private def shift_111111010 : Fin 3 → ℚ := ![(965553/2097152:ℚ), (2425071/8388608:ℚ), (-28287/131072:ℚ)]

private def mixed_111111010 : ℚ := (52477/131072:ℚ)

private def form_111111010 : CornerBilinear := cornerBilinearOf 1 shift_111111010 mixed_111111010

private theorem check_111111010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111111010) (cross:=mixed_111111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111111010) (ps:=profiles) box_111111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt63 pt65 pt70 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw88,pw31,pw51] (by decide +kernel) (gx:=gap22Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_111111011 : RayRectangle := box_11111101.half false true

private def pw314 := cornerPower qLo qHi (33903679/33554432:ℚ) (10165470274487,10165470274491) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (33205185/33554432:ℚ) (9835534144478,9835534144482) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (24816577/33554432:ℚ) (6199507809969,6199507809992) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw64,pw0,![pw314,pw315,pw316,pw316]⟩

private def shift_111111011 : Fin 3 → ℚ := ![(-623841/1048576:ℚ), (15916317/16777216:ℚ), (-972041/1048576:ℚ)]

private def mixed_111111011 : ℚ := (100813/65536:ℚ)

private def form_111111011 : CornerBilinear := cornerBilinearOf 1 shift_111111011 mixed_111111011

private theorem check_111111011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111111011) (cross:=mixed_111111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111111011) (ps:=profiles) box_111111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt70 pt71 pt69 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw99,pw57,pw87] (by decide +kernel) (gx:=gap24Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_11111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11111101 :=
  adaptiveCornerCheck_split box_11111101 false check_111111010 check_111111011

private theorem check_1111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1111110 :=
  adaptiveCornerCheck_split box_1111110 true check_11111100 check_11111101

private def box_1111111 : RayRectangle := box_111111.half false true

private def pw317 := cornerPower qLo qHi (8675343/8388608:ℚ) (10547154512249,10547154512256) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (8101873/8388608:ℚ) (9463678605749,9463678605756) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw317,pw318,pw318,pw318]⟩

private def shift_1111111 : Fin 3 → ℚ := ![(5126851/4194304:ℚ), (-662291/2097152:ℚ), (458885/1048576:ℚ)]

private def mixed_1111111 : ℚ := (-27035/65536:ℚ)

private def form_1111111 : CornerBilinear := cornerBilinearOf 1 shift_1111111 mixed_1111111

private theorem check_1111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111111) (cross:=mixed_1111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111111) (ps:=profiles) box_1111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt68 pt72 pt67 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw72,pw99,pw45,pw88] (by decide +kernel) (gx:=gap8Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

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

def weights : Fin 10 → Fin 4 → ℚ := ![![(47/100:ℚ), (673/1600:ℚ), (127/1600:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (673/1600:ℚ), (33/400:ℚ), (43/1600:ℚ)], ![(47/100:ℚ), (7/16:ℚ), (33/400:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (71/160:ℚ), (9/160:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (71/160:ℚ), (61/800:ℚ), (1/100:ℚ)], ![(779/1600:ℚ), (673/1600:ℚ), (33/400:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (673/1600:ℚ), (19/320:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (673/1600:ℚ), (127/1600:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (71/160:ℚ), (29/800:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (71/160:ℚ), (9/160:ℚ), (1/100:ℚ)]]

def coeffs : Fin 10 → Fin 3 → ℚ := ![![(108578199/1000000000:ℚ), (10873693/25000000:ℚ), (456474081/1000000000:ℚ)], ![(108610077/1000000000:ℚ), (216689373/500000000:ℚ), (458011177/1000000000:ℚ)], ![(92093857/1000000000:ℚ), (438365861/1000000000:ℚ), (234770141/500000000:ℚ)], ![(3432321/40000000:ℚ), (11291529/25000000:ℚ), (92506163/200000000:ℚ)], ![(3435389/40000000:ℚ), (444228641/1000000000:ℚ), (234943317/500000000:ℚ)], ![(18420753/200000000:ℚ), (26655923/62500000:ℚ), (481401467/1000000000:ℚ)], ![(88675871/1000000000:ℚ), (110526461/250000000:ℚ), (93843657/200000000:ℚ)], ![(44496653/500000000:ℚ), (26772019/62500000:ℚ), (48265439/100000000:ℚ)], ![(16478811/250000000:ℚ), (230753173/500000000:ℚ), (47257841/100000000:ℚ)], ![(66030079/1000000000:ℚ), (449114259/1000000000:ℚ), (242427831/500000000:ℚ)]]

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


end HlawkaSeamThinStrip111001Chart1
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaSeamThinStrip00Chart2

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(97/300:ℚ), (97/300:ℚ), (97/300:ℚ), (3/100:ℚ)],![(169697121/500000000:ℚ), (331150761/1000000000:ℚ), (329454997/1000000000:ℚ)]⟩,
  ⟨![(33/100:ℚ), (33/100:ℚ), (33/100:ℚ), (1/100:ℚ)],![(333879281/1000000000:ℚ), (66543829/200000000:ℚ), (166700787/500000000:ℚ)]⟩,
  ⟨![(19/50:ℚ), (59/200:ℚ), (59/200:ℚ), (3/100:ℚ)],![(156532493/500000000:ℚ), (307516429/1000000000:ℚ), (75883717/200000000:ℚ)]⟩,
  ⟨![(19/50:ℚ), (61/200:ℚ), (61/200:ℚ), (1/100:ℚ)],![(7747841/25000000:ℚ), (38836283/125000000:ℚ), (741008/1953125:ℚ)]⟩,
  ⟨![(19/50:ℚ), (19/50:ℚ), (21/100:ℚ), (3/100:ℚ)],![(232737977/1000000000:ℚ), (1504243/3906250:ℚ), (76435163/200000000:ℚ)]⟩,
  ⟨![(19/50:ℚ), (19/50:ℚ), (23/100:ℚ), (1/100:ℚ)],![(237383281/1000000000:ℚ), (5958361/15625000:ℚ), (76256323/200000000:ℚ)]⟩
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

private def pw4 := cornerPower qLo qHi (4672357/16777216:ℚ) (1318421793089,1318421793110) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (12104859/16777216:ℚ) (5960949751394,5960949751418) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (21449573/16777216:ℚ) (14760923372379,14760923372421) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw4,pw6]⟩

private def pw7 := cornerPower qLo qHi (1661633/8388608:ℚ) (768291490713,768291490730) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (6726975/8388608:ℚ) (7047734057064,7047734057083) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (10050241/8388608:ℚ) (13316751004788,13316751004817) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw7,pw8,pw9]⟩

private def pw10 := cornerPower qLo qHi (24747993/33554432:ℚ) (6172374310226,6172374310249) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (8806439/33554432:ℚ) (1200098055169,1200098055189) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw11,pw10]⟩

private def pw12 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def gap0Cap : ℚ := 4*(pw12.cert.values.hi)

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_uniform pw12 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw13 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def pw14 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw15 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def shift_00 : Fin 3 → ℚ := ![(1373937/16777216:ℚ), (-1324245/16777216:ℚ), (-7970777/16777216:ℚ)]

private def mixed_00 : ℚ := (-8581005/16777216:ℚ)

private def form_00 : CornerBilinear := cornerBilinearOf 2 shift_00 mixed_00

private theorem check_00 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00) (cross:=mixed_00)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00) (ps:=profiles) box_00 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw13,pw13,pw14,pw15] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_01 : RayRectangle := box_0.half true true

private def box_010 : RayRectangle := box_01.half true false

private def box_0100 : RayRectangle := box_010.half false false

private def pw16 := cornerPower qLo qHi (3682237/8388608:ℚ) (2711764812360,2711764812386) (by decide +kernel)

private def pw17 := cornerPower qLo qHi (8900675/8388608:ℚ) (10984642027050,10984642027060) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (7876541/8388608:ℚ) (9049912111478,9049912111487) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw16,pw17,pw16,pw18]⟩

private def pw19 := cornerPower qLo qHi (16200111/33554432:ℚ) (3153437986355,3153437986382) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (17354321/33554432:ℚ) (3516885645293,3516885645321) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (577105/33554432:ℚ) (15971345540,15971345544) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (32977327/33554432:ℚ) (9728775767040,9728775767045) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw12,pw3,![pw19,pw20,pw21,pw22]⟩

private def pw23 := cornerPower qLo qHi (5019169/8388608:ℚ) (4430587375959,4430587375987) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (7563743/8388608:ℚ) (8486936734192,8486936734204) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (824865/8388608:ℚ) (253195591893,253195591902) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw23,pw24,pw25,pw23]⟩

private def pw26 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw27 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap1Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw27.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap2Cap : ℚ := 4*(pw26.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw26 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw28 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def pw29 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def pw30 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def pw31 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (by decide +kernel)

private def shift_0100 : Fin 3 → ℚ := ![(1533211/8388608:ℚ), (47029/65536:ℚ), (-1569573/4194304:ℚ)]

private def mixed_0100 : ℚ := (1507669/4194304:ℚ)

private def form_0100 : CornerBilinear := cornerBilinearOf 2 shift_0100 mixed_0100

private theorem check_0100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0100) (cross:=mixed_0100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0100) (ps:=profiles) box_0100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw28,pw29,pw30,pw31] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_0101 : RayRectangle := box_010.half false true

private def box_01010 : RayRectangle := box_0101.half true false

private def pw32 := cornerPower qLo qHi (8869021/16777216:ℚ) (3640929790162,3640929790190) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (12102499/16777216:ℚ) (5959107868756,5959107868780) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (480413/16777216:ℚ) (35829125683,35829125687) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (13063325/16777216:ℚ) (6726175652290,6726175652311) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw12,pw26,![pw32,pw33,pw34,pw35]⟩

private def pw36 := cornerPower qLo qHi (6939731/8388608:ℚ) (7404277293753,7404277293771) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (3546029/8388608:ℚ) (2554506719481,2554506719507) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (1448877/8388608:ℚ) (618322519260,618322519274) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (4842579/8388608:ℚ) (4186075414765,4186075414792) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw3,pw26,![pw36,pw37,pw38,pw39]⟩

private def gap3Cap : ℚ := 4*(pw26.cert.values.hi)

private theorem gap3 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_uniform pw26 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw40 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def gap4Cap : ℚ := 4*(pw40.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw40 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw41 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw42 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def pw43 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def shift_01010 : Fin 3 → ℚ := ![(-79637/4194304:ℚ), (1183373/4194304:ℚ), (-7970777/16777216:ℚ)]

private def mixed_01010 : ℚ := (-184125/262144:ℚ)

private def form_01010 : CornerBilinear := cornerBilinearOf 2 shift_01010 mixed_01010

private theorem check_01010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01010) (cross:=mixed_01010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01010) (ps:=profiles) box_01010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt7 pt3 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw41,pw13,pw42,pw43] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_01011 : RayRectangle := box_0101.half true true

private def pw44 := cornerPower qLo qHi (15140661/16777216:ℚ) (8498655029043,8498655029055) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (10025163/16777216:ℚ) (4421374349244,4421374349271) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (1636555/16777216:ℚ) (249998197969,249998197979) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (6752053/16777216:ℚ) (2363140799613,2363140799639) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw3,pw12,![pw44,pw45,pw46,pw47]⟩

private def pw48 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap5Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw48.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw48 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw49 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw50 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def pw51 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def shift_01011 : Fin 3 → ℚ := ![(-724255/4194304:ℚ), (835953/2097152:ℚ), (-4229655/8388608:ℚ)]

private def mixed_01011 : ℚ := (-45941/524288:ℚ)

private def form_01011 : CornerBilinear := cornerBilinearOf 2 shift_01011 mixed_01011

private theorem check_01011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01011) (cross:=mixed_01011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01011) (ps:=profiles) box_01011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt6 pt8 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw49,pw49,pw50,pw51] (by decide +kernel) (gx:=gap3Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_0101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101 :=
  adaptiveCornerCheck_split box_0101 true check_01010 check_01011

private theorem check_010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_split box_010 false check_0100 check_0101

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def pw52 := cornerPower qLo qHi (10139833/16777216:ℚ) (4501797828648,4501797828675) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (23414599/16777216:ℚ) (16960942994759,16960942994822) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw52,pw53,pw52,pw52]⟩

private def pw54 := cornerPower qLo qHi (25413531/33554432:ℚ) (6437525904394,6437525904416) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (41695333/33554432:ℚ) (14109820446745,14109820446781) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (8636315/33554432:ℚ) (1163561000877,1163561000897) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw54,pw55,pw56,pw56]⟩

private def gap6Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw27.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw57 := cornerPower (2-qHi) (2-qLo) (32/45:ℚ) (8680575036273,8680575036307) (by decide +kernel)

private def pw58 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def shift_0110 : Fin 3 → ℚ := ![(2827017/8388608:ℚ), (204101/524288:ℚ), (-881049/4194304:ℚ)]

private def mixed_0110 : ℚ := (213863/4194304:ℚ)

private def form_0110 : CornerBilinear := cornerBilinearOf 2 shift_0110 mixed_0110

private theorem check_0110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110) (cross:=mixed_0110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110) (ps:=profiles) box_0110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt10 pt6 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw51,pw57,pw28,pw58] (by decide +kernel) (gx:=gap1Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_0111 : RayRectangle := box_011.half false true

private def box_01110 : RayRectangle := box_0111.half false false

private def pw59 := cornerPower qLo qHi (12408231/16777216:ℚ) (6199462276412,6199462276435) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (12757593/16777216:ℚ) (6478386927247,6478386927269) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (174681/16777216:ℚ) (7208629293,7208629296) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (8213927/16777216:ℚ) (3223989922112,3223989922140) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw26,pw12,![pw59,pw60,pw61,pw62]⟩

private def pw63 := cornerPower qLo qHi (14352455/16777216:ℚ) (7808174750043,7808174750059) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (19201977/16777216:ℚ) (12385686682782,12385686682802) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (1769543/16777216:ℚ) (282953761968,282953761978) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw26,pw0,![pw63,pw64,pw65,pw65]⟩

private def gap7Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw48.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw48 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw66 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw67 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (by decide +kernel)

private def shift_01110 : Fin 3 → ℚ := ![(-1993889/4194304:ℚ), (5948567/8388608:ℚ), (-10338991/16777216:ℚ)]

private def mixed_01110 : ℚ := (1448407/2097152:ℚ)

private def form_01110 : CornerBilinear := cornerBilinearOf 2 shift_01110 mixed_01110

private theorem check_01110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01110) (cross:=mixed_01110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01110) (ps:=profiles) box_01110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt11 pt12 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw66,pw67,pw42,pw28] (by decide +kernel) (gx:=gap7Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_01111 : RayRectangle := box_0111.half false true

private def box_011110 : RayRectangle := box_01111.half true false

private def pw68 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (26512671/33554432:ℚ) (6884367216464,6884367216485) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (32207585/33554432:ℚ) (9371320157432,9371320157439) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (1346847/33554432:ℚ) (61193914341,61193914346) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (9735455/33554432:ℚ) (1406861146353,1406861146374) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw26,pw68,![pw69,pw70,pw71,pw72]⟩

private def pw73 := cornerPower qLo qHi (31901557/33554432:ℚ) (9230581775553,9230581775561) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (26818699/33554432:ℚ) (7010739576635,7010739576655) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (1652875/33554432:ℚ) (84653685391,84653685397) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (6735733/33554432:ℚ) (784698064578,784698064594) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw3,pw68,![pw73,pw74,pw75,pw76]⟩

private def gap8Cap : ℚ := 4*(pw40.cert.values.hi)

private theorem gap8 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_uniform pw40 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap9Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw27.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw77 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def shift_011110 : Fin 3 → ℚ := ![(-177813/524288:ℚ), (2574069/4194304:ℚ), (-2565909/4194304:ℚ)]

private def mixed_011110 : ℚ := (37987/524288:ℚ)

private def form_011110 : CornerBilinear := cornerBilinearOf 2 shift_011110 mixed_011110

private theorem check_011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011110) (cross:=mixed_011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011110) (ps:=profiles) box_011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt14 pt9 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw58,pw58,pw77,pw27] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_011111 : RayRectangle := box_01111.half true true

private def pt16 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw0,pw0,pw3,pw3]⟩

private def gap10Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw13.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw13 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw78 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private def pw79 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def shift_011111 : Fin 3 → ℚ := ![(-1406337/2097152:ℚ), (2541429/4194304:ℚ), (-2541429/4194304:ℚ)]

private def mixed_011111 : ℚ := (134841/262144:ℚ)

private def form_011111 : CornerBilinear := cornerBilinearOf 2 shift_011111 mixed_011111

private theorem check_011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011111) (cross:=mixed_011111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011111) (ps:=profiles) box_011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt13 pt15 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw43,pw78,pw77,pw79] (by decide +kernel) (gx:=gap8Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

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

private def box_1000 : RayRectangle := box_100.half true false

private def pw80 := cornerPower qLo qHi (8193037/16777216:ℚ) (3211003874703,3211003874731) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (195571/16777216:ℚ) (8622020080,8622020084) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (8584179/16777216:ℚ) (3457342626201,3457342626228) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (16581645/16777216:ℚ) (9815872813692,9815872813696) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw3,pw12,![pw80,pw81,pw82,pw83]⟩

private def pw84 := cornerPower qLo qHi (5315187/16777216:ℚ) (1617277647244,1617277647267) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (19850637/16777216:ℚ) (13055356184638,13055356184664) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (13703795/16777216:ℚ) (7256296375966,7256296375985) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw84,pw84,pw85,pw86]⟩

private def pw87 := cornerPower qLo qHi (9360383/16777216:ℚ) (3965782158894,3965782158922) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (971775/16777216:ℚ) (109435197730,109435197736) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (15805441/16777216:ℚ) (9097633267339,9097633267348) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw87,pw88,pw89,pw87]⟩

private def pw90 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def pw91 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def pw92 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private def pw93 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (by decide +kernel)

private def shift_1000 : Fin 3 → ℚ := ![(3851533/4194304:ℚ), (-675467/4194304:ℚ), (-584275/1048576:ℚ)]

private def mixed_1000 : ℚ := (824575/2097152:ℚ)

private def form_1000 : CornerBilinear := cornerBilinearOf 2 shift_1000 mixed_1000

private theorem check_1000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1000) (cross:=mixed_1000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1000) (ps:=profiles) box_1000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt17 pt18 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw90,pw91,pw92,pw93] (by decide +kernel) (gx:=gap2Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_1001 : RayRectangle := box_100.half true true

private def box_10010 : RayRectangle := box_1001.half false false

private def pw94 := cornerPower qLo qHi (17224917/33554432:ℚ) (3475412388650,3475412388678) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (447701/33554432:ℚ) (10680038201,10680038204) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (24718123/33554432:ℚ) (6160570747305,6160570747328) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (25613525/33554432:ℚ) (6518005785107,6518005785129) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw26,pw12,![pw94,pw95,pw96,pw97]⟩

private def pt21 : CornerPoint qLo qHi := ⟨pw26,pw3,![pw36,pw38,pw37,pw39]⟩

private def shift_10010 : Fin 3 → ℚ := ![(1183373/4194304:ℚ), (26689/8388608:ℚ), (-7970777/16777216:ℚ)]

private def mixed_10010 : ℚ := (-271511/262144:ℚ)

private def form_10010 : CornerBilinear := cornerBilinearOf 2 shift_10010 mixed_10010

private theorem check_10010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010) (cross:=mixed_10010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010) (ps:=profiles) box_10010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt3 pt20 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw41,pw42,pw13,pw43] (by decide +kernel) (gx:=gap4Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_10011 : RayRectangle := box_1001.half false true

private def pw98 := cornerPower qLo qHi (7674931/8388608:ℚ) (8685523636175,8685523636186) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (713677/8388608:ℚ) (201275926797,201275926806) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (4907981/8388608:ℚ) (4276035388729,4276035388756) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (3480627/8388608:ℚ) (2480235660243,2480235660269) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw12,pw3,![pw98,pw99,pw100,pw101]⟩

private def pw102 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def shift_10011 : Fin 3 → ℚ := ![(9793/32768:ℚ), (-21889/262144:ℚ), (-2010227/4194304:ℚ)]

private def mixed_10011 : ℚ := (-1444951/2097152:ℚ)

private def form_10011 : CornerBilinear := cornerBilinearOf 2 shift_10011 mixed_10011

private theorem check_10011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011) (cross:=mixed_10011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011) (ps:=profiles) box_10011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt21 pt19 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw50,pw58,pw51] (by decide +kernel) (gx:=gap5Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private theorem check_1001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001 :=
  adaptiveCornerCheck_split box_1001 false check_10010 check_10011

private theorem check_100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100 :=
  adaptiveCornerCheck_split box_100 true check_1000 check_1001

private def box_101 : RayRectangle := box_10.half false true

private def box_1010 : RayRectangle := box_101.half true false

private def pw103 := cornerPower qLo qHi (1925907/4194304:ℚ) (2912350868565,2912350868592) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (6462701/4194304:ℚ) (19841902043880,19841902043975) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw103,pw103,pw104,pw103]⟩

private def pw105 := cornerPower qLo qHi (22823075/33554432:ℚ) (5428948698890,5428948698916) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (6045859/33554432:ℚ) (661188490585,661188490600) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (44285789/33554432:ℚ) (15524261699745,15524261699794) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw105,pw106,pw107,pw106]⟩

private def pw108 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def pw109 := cornerPower (2-qHi) (2-qLo) (16/25:ℚ) (8309165726911,8309165726954) (by decide +kernel)

private def shift_1010 : Fin 3 → ℚ := ![(620109/1048576:ℚ), (-376357/8388608:ℚ), (-3303103/8388608:ℚ)]

private def mixed_1010 : ℚ := (674573/4194304:ℚ)

private def form_1010 : CornerBilinear := cornerBilinearOf 2 shift_1010 mixed_1010

private theorem check_1010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010) (cross:=mixed_1010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010) (ps:=profiles) box_1010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt19 pt23 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw108,pw30,pw109,pw41] (by decide +kernel) (gx:=gap6Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_1011 : RayRectangle := box_101.half true true

private def box_10110 : RayRectangle := box_1011.half true false

private def pw110 := cornerPower qLo qHi (6236577/8388608:ℚ) (6250952568074,6250952568097) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (54879/8388608:ℚ) (3451375617,3451375621) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (6346335/8388608:ℚ) (6426211218504,6426211218526) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (4139425/8388608:ℚ) (3264471939648,3264471939675) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw12,pw26,![pw110,pw111,pw112,pw113]⟩

private def pw114 := cornerPower qLo qHi (13722747/16777216:ℚ) (7272208340393,7272208340412) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (1139835/16777216:ℚ) (140915027941,140915027948) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (19831685/16777216:ℚ) (13035606188686,13035606188712) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw0,pw26,![pw114,pw115,pw116,pw115]⟩

private def pw117 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def shift_10110 : Fin 3 → ℚ := ![(7492545/8388608:ℚ), (-3634361/4194304:ℚ), (-13498571/16777216:ℚ)]

private def mixed_10110 : ℚ := (1603123/2097152:ℚ)

private def form_10110 : CornerBilinear := cornerBilinearOf 2 shift_10110 mixed_10110

private theorem check_10110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10110) (cross:=mixed_10110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10110) (ps:=profiles) box_10110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt25 pt24 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw41,pw50,pw117,pw90] (by decide +kernel) (gx:=gap6Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_10111 : RayRectangle := box_1011.half true true

private def pw118 := cornerPower qLo qHi (16366745/16777216:ℚ) (9615007762606,9615007762611) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (410471/16777216:ℚ) (27921074183,27921074187) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (17187687/16777216:ℚ) (10390542134214,10390542134220) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw118,pw119,pw120,pw119]⟩

private def pw121 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def shift_10111 : Fin 3 → ℚ := ![(3177421/4194304:ℚ), (-506133/1048576:ℚ), (-5944371/8388608:ℚ)]

private def mixed_10111 : ℚ := (116355/524288:ℚ)

private def form_10111 : CornerBilinear := cornerBilinearOf 2 shift_10111 mixed_10111

private theorem check_10111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10111) (cross:=mixed_10111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10111) (ps:=profiles) box_10111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt22 pt26 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw43,pw121,pw92,pw27] (by decide +kernel) (gx:=gap6Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_1011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011 :=
  adaptiveCornerCheck_split box_1011 true check_10110 check_10111

private theorem check_101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101 :=
  adaptiveCornerCheck_split box_101 true check_1010 check_1011

private theorem check_10 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10 :=
  adaptiveCornerCheck_split box_10 false check_100 check_101

private def box_11 : RayRectangle := box_1.half true true

private def box_110 : RayRectangle := box_11.half false false

private def box_1100 : RayRectangle := box_110.half true false

private def box_11000 : RayRectangle := box_1100.half false false

private def box_110000 : RayRectangle := box_11000.half true false

private def box_1100000 : RayRectangle := box_110000.half false false

private def box_11000000 : RayRectangle := box_1100000.half true false

private def pw122 := cornerPower qLo qHi (26318249/33554432:ℚ) (6804523358822,6804523358843) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (11430487/33554432:ℚ) (1814414730791,1814414730814) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (7236183/33554432:ℚ) (879091394125,879091394142) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (22123945/33554432:ℚ) (5167736708473,5167736708499) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw3,pw40,![pw122,pw123,pw124,pw125]⟩

private def pt29 : CornerPoint qLo qHi := ⟨pw40,pw3,![pw122,pw124,pw123,pw125]⟩

private def pw126 := cornerPower qLo qHi (28040901/33554432:ℚ) (7523840985953,7523840985970) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (9707835/33554432:ℚ) (1400540274501,1400540274522) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (19652293/33554432:ℚ) (4283069332293,4283069332321) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw40,pw40,![pw126,pw127,pw127,pw128]⟩

private def pw129 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def gap11Cap : ℚ := 4*(pw129.cert.values.hi)

private theorem gap11 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_uniform pw129 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000 : Fin 3 → ℚ := ![(32931/131072:ℚ), (32931/131072:ℚ), (-7970777/16777216:ℚ)]

private def mixed_11000000 : ℚ := (-38099/65536:ℚ)

private def form_11000000 : CornerBilinear := cornerBilinearOf 2 shift_11000000 mixed_11000000

private theorem check_11000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000) (cross:=mixed_11000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000) (ps:=profiles) box_11000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt28 pt29 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw41,pw91,pw91,pw13] (by decide +kernel) (gx:=gap11Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_11000001 : RayRectangle := box_1100000.half true true

private def pw130 := cornerPower qLo qHi (29630919/33554432:ℚ) (8211159044522,8211159044536) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (12312121/33554432:ℚ) (2041175544914,2041175544938) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (8117817/33554432:ℚ) (1054801539612,1054801539631) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (17048007/33554432:ℚ) (3419008096823,3419008096851) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw40,pw26,![pw130,pw131,pw132,pw133]⟩

private def gap12Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw77.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw77 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw134 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def shift_11000001 : Fin 3 → ℚ := ![(523843/2097152:ℚ), (656477/2097152:ℚ), (-4050179/8388608:ℚ)]

private def mixed_11000001 : ℚ := (-149343/262144:ℚ)

private def form_11000001 : CornerBilinear := cornerBilinearOf 2 shift_11000001 mixed_11000001

private theorem check_11000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000001) (cross:=mixed_11000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000001) (ps:=profiles) box_11000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt8 pt30 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw49,pw134,pw79,pw108] (by decide +kernel) (gx:=gap11Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_1100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000 :=
  adaptiveCornerCheck_split box_1100000 true check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half false true

private def box_11000010 : RayRectangle := box_1100001.half true false

private def pt32 : CornerPoint qLo qHi := ⟨pw26,pw40,![pw130,pw132,pw131,pw133]⟩

private def shift_11000010 : Fin 3 → ℚ := ![(656477/2097152:ℚ), (523843/2097152:ℚ), (-4050179/8388608:ℚ)]

private def mixed_11000010 : ℚ := (-149343/262144:ℚ)

private def form_11000010 : CornerBilinear := cornerBilinearOf 2 shift_11000010 mixed_11000010

private theorem check_11000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000010) (cross:=mixed_11000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000010) (ps:=profiles) box_11000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt30 pt21 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw49,pw79,pw134,pw108] (by decide +kernel) (gx:=gap12Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_11000011 : RayRectangle := box_1100001.half true true

private def pw135 := cornerPower qLo qHi (1960099/2097152:ℚ) (8984177760372,8984177760381) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (661341/2097152:ℚ) (1605497833248,1605497833271) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (911523/2097152:ℚ) (2669696301083,2669696301110) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw26,pw26,![pw135,pw136,pw136,pw137]⟩

private def pw138 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def pw139 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def shift_11000011 : Fin 3 → ℚ := ![(647781/2097152:ℚ), (647781/2097152:ℚ), (-1028037/2097152:ℚ)]

private def mixed_11000011 : ℚ := (-140647/262144:ℚ)

private def form_11000011 : CornerBilinear := cornerBilinearOf 2 shift_11000011 mixed_11000011

private theorem check_11000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000011) (cross:=mixed_11000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000011) (ps:=profiles) box_11000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt31 pt32 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw138,pw138,pw139] (by decide +kernel) (gx:=gap12Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_1100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100001 :=
  adaptiveCornerCheck_split box_1100001 true check_11000010 check_11000011

private theorem check_110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000 :=
  adaptiveCornerCheck_split box_110000 false check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half true true

private def box_1100010 : RayRectangle := box_110001.half false false

private def box_11000100 : RayRectangle := box_1100010.half false false

private def pw140 := cornerPower qLo qHi (897327/1048576:ℚ) (7812294205745,7812294205761) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (413393/1048576:ℚ) (2287177335310,2287177335335) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (216785/1048576:ℚ) (822206935761,822206935778) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (569647/1048576:ℚ) (3801843982329,3801843982357) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw129,pw26,![pw140,pw141,pw142,pw143]⟩

private def pw144 := cornerPower qLo qHi (15724071/16777216:ℚ) (9023510741131,9023510741140) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (9441753/16777216:ℚ) (4020561907456,4020561907484) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (2101721/16777216:ℚ) (371650114204,371650114215) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (6286887/16777216:ℚ) (2110354732430,2110354732455) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw129,pw12,![pw144,pw145,pw146,pw147]⟩

private def pw148 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def gap13Cap : ℚ := 4*(pw148.cert.values.hi)

private theorem gap13 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_uniform pw148 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw149 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def shift_11000100 : Fin 3 → ℚ := ![(76079/262144:ℚ), (835953/2097152:ℚ), (-4229655/8388608:ℚ)]

private def mixed_11000100 : ℚ := (-13205/16384:ℚ)

private def form_11000100 : CornerBilinear := cornerBilinearOf 2 shift_11000100 mixed_11000100

private theorem check_11000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000100) (cross:=mixed_11000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000100) (ps:=profiles) box_11000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt9 pt34 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw28,pw149,pw139] (by decide +kernel) (gx:=gap13Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_11000101 : RayRectangle := box_1100010.half false true

private def pw150 := cornerPower qLo qHi (32261787/33554432:ℚ) (9396328826578,9396328826585) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (18069861/33554432:ℚ) (3749469957436,3749469957463) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (5486949/33554432:ℚ) (566963924291,566963924305) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (11290267/33554432:ℚ) (1779263778107,1779263778131) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw40,pw12,![pw150,pw151,pw152,pw153]⟩

private def pw154 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap14Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw154.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw154 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000101 : Fin 3 → ℚ := ![(29311/1048576:ℚ), (169727/524288:ℚ), (-8184305/16777216:ℚ)]

private def mixed_11000101 : ℚ := (51405/131072:ℚ)

private def form_11000101 : CornerBilinear := cornerBilinearOf 2 shift_11000101 mixed_11000101

private theorem check_11000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000101) (cross:=mixed_11000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000101) (ps:=profiles) box_11000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt35 pt31 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw58,pw139,pw48,pw90] (by decide +kernel) (gx:=gap14Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_1100010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100010 :=
  adaptiveCornerCheck_split box_1100010 false check_11000100 check_11000101

private def box_1100011 : RayRectangle := box_110001.half false true

private def box_11000110 : RayRectangle := box_1100011.half true false

private def pw155 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (15552041/16777216:ℚ) (8867541242461,8867541242471) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (7516631/16777216:ℚ) (2801101599795,2801101599822) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (3322327/16777216:ℚ) (767947450183,767947450199) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (7163433/16777216:ℚ) (2595373893413,2595373893439) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw40,pw155,![pw156,pw157,pw158,pw159]⟩

private def pw160 := cornerPower qLo qHi (1017403/1048576:ℚ) (9532922360179,9532922360185) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (424389/1048576:ℚ) (2384349947692,2384349947718) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (293317/1048576:ℚ) (1327698305585,1327698305606) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (362043/1048576:ℚ) (1853537178890,1853537178914) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw26,pw155,![pw160,pw161,pw162,pw163]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw48.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw48 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw164 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def shift_11000110 : Fin 3 → ℚ := ![(-189215/2097152:ℚ), (173069/1048576:ℚ), (-3810505/8388608:ℚ)]

private def mixed_11000110 : ℚ := (277851/262144:ℚ)

private def form_11000110 : CornerBilinear := cornerBilinearOf 2 shift_11000110 mixed_11000110

private theorem check_11000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000110) (cross:=mixed_11000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000110) (ps:=profiles) box_11000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt37 pt33 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw43,pw30,pw91,pw164] (by decide +kernel) (gx:=gap12Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_11000111 : RayRectangle := box_1100011.half true true

private def pw165 := cornerPower qLo qHi (32766893/33554432:ℚ) (9630563527690,9630563527696) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (17564755/33554432:ℚ) (3584715436799,3584715436826) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (9176147/33554432:ℚ) (1280926502802,1280926502822) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (7601069/33554432:ℚ) (950379290084,950379290102) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw26,pw12,![pw165,pw166,pw167,pw168]⟩

private def gap16Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw138.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw138 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000111 : Fin 3 → ℚ := ![(-1099393/1048576:ℚ), (-8261/2097152:ℚ), (-6557813/16777216:ℚ)]

private def mixed_11000111 : ℚ := (236927/65536:ℚ)

private def form_11000111 : CornerBilinear := cornerBilinearOf 2 shift_11000111 mixed_11000111

private theorem check_11000111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000111) (cross:=mixed_11000111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000111) (ps:=profiles) box_11000111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt36 pt38 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw43,pw90,pw42,pw134] (by decide +kernel) (gx:=gap12Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_1100011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100011 :=
  adaptiveCornerCheck_split box_1100011 true check_11000110 check_11000111

private theorem check_110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110001 :=
  adaptiveCornerCheck_split box_110001 false check_1100010 check_1100011

private theorem check_11000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000 :=
  adaptiveCornerCheck_split box_11000 true check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half false true

private def box_110010 : RayRectangle := box_11001.half true false

private def box_1100100 : RayRectangle := box_110010.half true false

private def pw169 := cornerPower qLo qHi (16272243/16777216:ℚ) (9527163647469,9527163647475) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (2602125/16777216:ℚ) (521368084763,521368084776) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (8893581/16777216:ℚ) (3656922993132,3656922993160) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (5786483/16777216:ℚ) (1850391272210,1850391272234) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw12,pw40,![pw169,pw170,pw171,pw172]⟩

private def shift_1100100 : Fin 3 → ℚ := ![(9793/32768:ℚ), (49481/524288:ℚ), (-2010227/4194304:ℚ)]

private def mixed_1100100 : ℚ := (27233/524288:ℚ)

private def form_1100100 : CornerBilinear := cornerBilinearOf 2 shift_1100100 mixed_1100100

private theorem check_1100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100100) (cross:=mixed_1100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100100) (ps:=profiles) box_1100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt32 pt22 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw43,pw48,pw139,pw139] (by decide +kernel) (gx:=gap5Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_1100101 : RayRectangle := box_110010.half true true

private def box_11001010 : RayRectangle := box_1100101.half false false

private def pw173 := cornerPower qLo qHi (15772413/16777216:ℚ) (9067520027527,9067520027536) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (3101955/16777216:ℚ) (688792979338,688792979354) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (7296259/16777216:ℚ) (2672061250288,2672061250315) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (7383805/16777216:ℚ) (2723055405919,2723055405946) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw155,pw40,![pw173,pw174,pw175,pw176]⟩

private def pw177 := cornerPower qLo qHi (8146141/8388608:ℚ) (9545765988964,9545765988970) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (2339619/8388608:ℚ) (1321500553497,1321500553518) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (3388195/8388608:ℚ) (2376655211786,2376655211812) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (2903261/8388608:ℚ) (1860558051211,1860558051235) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw155,pw26,![pw177,pw178,pw179,pw180]⟩

private def shift_11001010 : Fin 3 → ℚ := ![(-253841/1048576:ℚ), (-1015367/2097152:ℚ), (-2956685/8388608:ℚ)]

private def mixed_11001010 : ℚ := (690927/262144:ℚ)

private def form_11001010 : CornerBilinear := cornerBilinearOf 2 shift_11001010 mixed_11001010

private theorem check_11001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11001010) (cross:=mixed_11001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11001010) (ps:=profiles) box_11001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt33 pt41 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw43,pw91,pw134,pw164] (by decide +kernel) (gx:=gap15Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_11001011 : RayRectangle := box_1100101.half false true

private def pw181 := cornerPower qLo qHi (32650325/33554432:ℚ) (9576318188075,9576318188081) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (9292715/33554432:ℚ) (1306812804177,1306812804198) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (17681323/33554432:ℚ) (3622494599032,3622494599060) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (7484501/33554432:ℚ) (927382666412,927382666429) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw12,pw26,![pw181,pw182,pw183,pw184]⟩

private def shift_11001011 : Fin 3 → ℚ := ![(163593/2097152:ℚ), (-1744283/2097152:ℚ), (-7927195/16777216:ℚ)]

private def mixed_11001011 : ℚ := (933899/262144:ℚ)

private def form_11001011 : CornerBilinear := cornerBilinearOf 2 shift_11001011 mixed_11001011

private theorem check_11001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11001011) (cross:=mixed_11001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11001011) (ps:=profiles) box_11001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt42 pt40 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw43,pw42,pw164,pw30] (by decide +kernel) (gx:=gap16Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_1100101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100101 :=
  adaptiveCornerCheck_split box_1100101 false check_11001010 check_11001011

private theorem check_110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110010 :=
  adaptiveCornerCheck_split box_110010 true check_1100100 check_1100101

private def box_110011 : RayRectangle := box_11001.half true true

private def box_1100110 : RayRectangle := box_110011.half true false

private def box_11001100 : RayRectangle := box_1100110.half false false

private def pw185 := cornerPower qLo qHi (8175203/8388608:ℚ) (9599798612583,9599798612588) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (3359133/8388608:ℚ) (2344425971007,2344425971033) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (1883747/8388608:ℚ) (937317254813,937317254831) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw155,pw155,![pw185,pw186,pw186,pw187]⟩

private def pw188 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def shift_11001100 : Fin 3 → ℚ := ![(-320989/524288:ℚ), (-39259/65536:ℚ), (-678941/2097152:ℚ)]

private def mixed_11001100 : ℚ := (134883/32768:ℚ)

private def form_11001100 : CornerBilinear := cornerBilinearOf 2 shift_11001100 mixed_11001100

private theorem check_11001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11001100) (cross:=mixed_11001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11001100) (ps:=profiles) box_11001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt38 pt42 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw43,pw188,pw188,pw134] (by decide +kernel) (gx:=gap15Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_11001101 : RayRectangle := box_1100110.half false true

private def pw189 := cornerPower qLo qHi (16600671/16777216:ℚ) (9833730019079,9833730019083) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (6468001/16777216:ℚ) (2207522109666,2207522109692) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (8565153/16777216:ℚ) (3445205148985,3445205149013) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (1920607/16777216:ℚ) (322184242915,322184242925) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw12,pw155,![pw189,pw190,pw191,pw192]⟩

private def shift_11001101 : Fin 3 → ℚ := ![(2900929/2097152:ℚ), (3285211/2097152:ℚ), (-17986183/16777216:ℚ)]

private def mixed_11001101 : ℚ := (-434769/262144:ℚ)

private def form_11001101 : CornerBilinear := cornerBilinearOf 2 shift_11001101 mixed_11001101

private theorem check_11001101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11001101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11001101) (cross:=mixed_11001101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11001101) (ps:=profiles) box_11001101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt44 pt43 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw43,pw188,pw164,pw138] (by decide +kernel) (gx:=gap16Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_1100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100110 :=
  adaptiveCornerCheck_split box_1100110 false check_11001100 check_11001101

private def box_1100111 : RayRectangle := box_110011.half true true

private def box_11001110 : RayRectangle := box_1100111.half false false

private def pt46 : CornerPoint qLo qHi := ⟨pw155,pw12,![pw189,pw191,pw190,pw192]⟩

private def shift_11001110 : Fin 3 → ℚ := ![(2824835/2097152:ℚ), (2468221/2097152:ℚ), (-16605055/16777216:ℚ)]

private def mixed_11001110 : ℚ := (-290533/262144:ℚ)

private def form_11001110 : CornerBilinear := cornerBilinearOf 2 shift_11001110 mixed_11001110

private theorem check_11001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11001110) (cross:=mixed_11001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11001110) (ps:=profiles) box_11001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt39 pt44 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw43,pw164,pw188,pw138] (by decide +kernel) (gx:=gap15Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_11001111 : RayRectangle := box_1100111.half false true

private def pw193 := cornerPower qLo qHi (8689453/8388608:ℚ) (10574356532511,10574356532518) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (3893459/8388608:ℚ) (2962415311191,2962415311219) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (300845/8388608:ℚ) (51189282508,51189282512) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw193,pw194,pw194,pw195]⟩

private def shift_11001111 : Fin 3 → ℚ := ![(2382221/1048576:ℚ), (2382221/1048576:ℚ), (-5605969/4194304:ℚ)]

private def mixed_11001111 : ℚ := (-263985/65536:ℚ)

private def form_11001111 : CornerBilinear := cornerBilinearOf 2 shift_11001111 mixed_11001111

private theorem check_11001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11001111) (cross:=mixed_11001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11001111) (ps:=profiles) box_11001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt46 pt45 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw164,pw164,pw48] (by decide +kernel) (gx:=gap16Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_1100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100111 :=
  adaptiveCornerCheck_split box_1100111 false check_11001110 check_11001111

private theorem check_110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110011 :=
  adaptiveCornerCheck_split box_110011 true check_1100110 check_1100111

private theorem check_11001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11001 :=
  adaptiveCornerCheck_split box_11001 true check_110010 check_110011

private theorem check_1100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100 :=
  adaptiveCornerCheck_split box_1100 false check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half true true

private def box_11010 : RayRectangle := box_1101.half false false

private def box_110100 : RayRectangle := box_11010.half false false

private def box_1101000 : RayRectangle := box_110100.half true false

private def box_11010000 : RayRectangle := box_1101000.half false false

private def pw196 := cornerPower qLo qHi (16451717/16777216:ℚ) (9694247066949,9694247066954) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (12908411/16777216:ℚ) (6600192434530,6600192434551) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (1374075/16777216:ℚ) (189498710993,189498711001) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (2820229/16777216:ℚ) (592309554959,592309554973) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw129,pw68,![pw196,pw197,pw198,pw199]⟩

private def pw200 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def shift_11010000 : Fin 3 → ℚ := ![(-224065/524288:ℚ), (2574069/4194304:ℚ), (-2565909/4194304:ℚ)]

private def mixed_11010000 : ℚ := (164943/262144:ℚ)

private def form_11010000 : CornerBilinear := cornerBilinearOf 2 shift_11010000 mixed_11010000

private theorem check_11010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11010000) (cross:=mixed_11010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11010000) (ps:=profiles) box_11010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt15 pt35 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw43,pw14,pw200,pw188] (by decide +kernel) (gx:=gap13Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_11010001 : RayRectangle := box_1101000.half false true

private def pw201 := cornerPower qLo qHi (33816659/33554432:ℚ) (10124147216605,10124147216609) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (24903597/33554432:ℚ) (6233998220959,6233998220981) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (3932077/33554432:ℚ) (334346845718,334346845729) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (4456531/33554432:ℚ) (407736355217,407736355229) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw40,pw68,![pw201,pw202,pw203,pw204]⟩

private def pw205 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def shift_11010001 : Fin 3 → ℚ := ![(434091/1048576:ℚ), (44353/65536:ℚ), (-11145857/16777216:ℚ)]

private def mixed_11010001 : ℚ := (-24895/65536:ℚ)

private def form_11010001 : CornerBilinear := cornerBilinearOf 2 shift_11010001 mixed_11010001

private theorem check_11010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11010001) (cross:=mixed_11010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11010001) (ps:=profiles) box_11010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt48 pt36 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw205,pw51,pw50,pw138] (by decide +kernel) (gx:=gap14Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_1101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1101000 :=
  adaptiveCornerCheck_split box_1101000 false check_11010000 check_11010001

private def box_1101001 : RayRectangle := box_110100.half true true

private def box_11010010 : RayRectangle := box_1101001.half false false

private def pw206 := cornerPower qLo qHi (34394311/33554432:ℚ) (10399615969911,10399615969917) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (32714553/33554432:ℚ) (9606192931395,9606192931401) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (1257273/33554432:ℚ) (54870106937,54870106942) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw129,pw0,![pw206,pw207,pw208,pw208]⟩

private def shift_11010010 : Fin 3 → ℚ := ![(-439295/1048576:ℚ), (2541429/4194304:ℚ), (-2541429/4194304:ℚ)]

private def mixed_11010010 : ℚ := (80999/131072:ℚ)

private def form_11010010 : CornerBilinear := cornerBilinearOf 2 shift_11010010 mixed_11010010

private theorem check_11010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11010010) (cross:=mixed_11010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11010010) (ps:=profiles) box_11010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt16 pt48 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw205,pw43,pw121,pw149] (by decide +kernel) (gx:=gap13Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_11010011 : RayRectangle := box_1101001.half false true

private def pw209 := cornerPower qLo qHi (538947/524288:ℚ) (10446762818960,10446762818966) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (509629/524288:ℚ) (9560485419808,9560485419814) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (50877/524288:ℚ) (247945504541,247945504550) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw40,pw0,![pw209,pw210,pw211,pw211]⟩

private def shift_11010011 : Fin 3 → ℚ := ![(-2309433/1048576:ℚ), (1888499/4194304:ℚ), (-4147789/8388608:ℚ)]

private def mixed_11010011 : ℚ := (50933/16384:ℚ)

private def form_11010011 : CornerBilinear := cornerBilinearOf 2 shift_11010011 mixed_11010011

private theorem check_11010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11010011) (cross:=mixed_11010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11010011) (ps:=profiles) box_11010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt50 pt49 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw205,pw43,pw77,pw50] (by decide +kernel) (gx:=gap14Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_1101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1101001 :=
  adaptiveCornerCheck_split box_1101001 false check_11010010 check_11010011

private theorem check_110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110100 :=
  adaptiveCornerCheck_split box_110100 true check_1101000 check_1101001

private def box_110101 : RayRectangle := box_11010.half false true

private def box_1101010 : RayRectangle := box_110101.half true false

private def pw212 := cornerPower qLo qHi (4264121/4194304:ℚ) (10265109142879,10265109142884) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (3075911/4194304:ℚ) (6116845619892,6116845619915) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (978759/4194304:ℚ) (996159413515,996159413533) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (69817/4194304:ℚ) (15164539507,15164539511) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw26,pw68,![pw212,pw213,pw214,pw215]⟩

private def shift_1101010 : Fin 3 → ℚ := ![(293613/524288:ℚ), (2430635/4194304:ℚ), (-11452127/16777216:ℚ)]

private def mixed_1101010 : ℚ := (208797/524288:ℚ)

private def form_1101010 : CornerBilinear := cornerBilinearOf 2 shift_1101010 mixed_1101010

private theorem check_1101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1101010) (cross:=mixed_1101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1101010) (ps:=profiles) box_1101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt49 pt39 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw205,pw13,pw42,pw91] (by decide +kernel) (gx:=gap12Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_1101011 : RayRectangle := box_110101.half true true

private def pw216 := cornerPower qLo qHi (18219715/16777216:ℚ) (11396618873696,11396618873709) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (15334717/16777216:ℚ) (8671945053610,8671945053621) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (2751805/16777216:ℚ) (569694976029,569694976043) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw26,pw0,![pw216,pw217,pw218,pw218]⟩

private def pw219 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def shift_1101011 : Fin 3 → ℚ := ![(3376191/1048576:ℚ), (1292217/1048576:ℚ), (-9833413/8388608:ℚ)]

private def mixed_1101011 : ℚ := (-1650513/524288:ℚ)

private def form_1101011 : CornerBilinear := cornerBilinearOf 2 shift_1101011 mixed_1101011

private theorem check_1101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1101011) (cross:=mixed_1101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1101011) (ps:=profiles) box_1101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt51 pt52 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw219,pw43,pw48,pw50] (by decide +kernel) (gx:=gap12Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_110101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110101 :=
  adaptiveCornerCheck_split box_110101 true check_1101010 check_1101011

private theorem check_11010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11010 :=
  adaptiveCornerCheck_split box_11010 false check_110100 check_110101

private def box_11011 : RayRectangle := box_1101.half false true

private def box_110110 : RayRectangle := box_11011.half true false

private def box_1101100 : RayRectangle := box_110110.half false false

private def pw220 := cornerPower qLo qHi (36001949/33554432:ℚ) (11180520051105,11180520051116) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (22718307/33554432:ℚ) (5389502480899,5389502480924) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (10135395/33554432:ℚ) (1499558434673,1499558434695) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (1746787/33554432:ℚ) (92402745447,92402745453) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw155,pw68,![pw220,pw221,pw222,pw223]⟩

private def shift_1101100 : Fin 3 → ℚ := ![(4571767/2097152:ℚ), (5757293/4194304:ℚ), (-18246757/16777216:ℚ)]

private def mixed_1101100 : ℚ := (-363633/131072:ℚ)

private def form_1101100 : CornerBilinear := cornerBilinearOf 2 shift_1101100 mixed_1101100

private theorem check_1101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1101100) (cross:=mixed_1101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1101100) (ps:=profiles) box_1101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt52 pt46 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw219,pw13,pw188,pw48] (by decide +kernel) (gx:=gap15Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_1101101 : RayRectangle := box_110110.half false true

private def pw224 := cornerPower qLo qHi (37719591/33554432:ℚ) (12037690458383,12037690458401) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (21000665/33554432:ℚ) (4758098554335,4758098554362) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (12612057/33554432:ℚ) (2120547712520,2120547712545) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (4223449/33554432:ℚ) (374457705874,374457705885) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw12,pw68,![pw224,pw225,pw226,pw227]⟩

private def pw228 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def shift_1101101 : Fin 3 → ℚ := ![(431513/1048576:ℚ), (1877213/4194304:ℚ), (-3560267/8388608:ℚ)]

private def mixed_1101101 : ℚ := (-40293/131072:ℚ)

private def form_1101101 : CornerBilinear := cornerBilinearOf 2 shift_1101101 mixed_1101101

private theorem check_1101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1101101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1101101) (cross:=mixed_1101101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1101101) (ps:=profiles) box_1101101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt54 pt47 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw228,pw108,pw30,pw200] (by decide +kernel) (gx:=gap16Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110110 :=
  adaptiveCornerCheck_split box_110110 false check_1101100 check_1101101

private def box_110111 : RayRectangle := box_11011.half true true

private def pw229 := cornerPower qLo qHi (40296981/33554432:ℚ) (13367197629652,13367197629681) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (26811883/33554432:ℚ) (7007915721478,7007915721497) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (10034667/33554432:ℚ) (1476006534748,1476006534770) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw229,pw230,pw231,pw231]⟩

private def shift_110111 : Fin 3 → ℚ := ![(1340465/4194304:ℚ), (1059385/2097152:ℚ), (-7502527/16777216:ℚ)]

private def mixed_110111 : ℚ := (-15683/65536:ℚ)

private def form_110111 : CornerBilinear := cornerBilinearOf 2 shift_110111 mixed_110111

private theorem check_110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110111) (cross:=mixed_110111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110111) (ps:=profiles) box_110111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt52 pt53 pt55 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw93,pw102,pw188,pw79] (by decide +kernel) (gx:=gap5Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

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

private def box_11100000 : RayRectangle := box_1110000.half true false

private def pw232 := cornerPower qLo qHi (15912351/16777216:ℚ) (9195360742678,9195360742686) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (1913441/16777216:ℚ) (320281031019,320281031030) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (9253473/16777216:ℚ) (3894230942708,3894230942735) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (6475167/16777216:ℚ) (2211399785190,2211399785216) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw12,pw129,![pw232,pw233,pw234,pw235]⟩

private def pw236 := cornerPower qLo qHi (16267097/16777216:ℚ) (9522388741720,9522388741726) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (510119/16777216:ℚ) (39403534525,39403534530) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (13093031/16777216:ℚ) (6750434284196,6750434284216) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (3684185/16777216:ℚ) (904679647676,904679647694) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw68,pw3,![pw236,pw237,pw238,pw239]⟩

private def pw240 := cornerPower qLo qHi (16318697/16777216:ℚ) (9570307670798,9570307670804) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (1507095/16777216:ℚ) (219387110348,219387110357) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (13041431/16777216:ℚ) (6708317127240,6708317127261) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (2687209/16777216:ℚ) (548645199358,548645199372) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw68,pw129,![pw240,pw241,pw242,pw243]⟩

private def shift_11100000 : Fin 3 → ℚ := ![(1179917/2097152:ℚ), (-1059979/524288:ℚ), (-40053/65536:ℚ)]

private def mixed_11100000 : ℚ := (510889/131072:ℚ)

private def form_11100000 : CornerBilinear := cornerBilinearOf 2 shift_11100000 mixed_11100000

private theorem check_11100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11100000) (cross:=mixed_11100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11100000) (ps:=profiles) box_11100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt57 pt58 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw43,pw77,pw51,pw134] (by decide +kernel) (gx:=gap9Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_11100001 : RayRectangle := box_1110000.half true true

private def pw244 := cornerPower qLo qHi (32684071/33554432:ℚ) (9592010379592,9592010379598) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (5064665/33554432:ℚ) (499378814948,499378814961) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (26036185/33554432:ℚ) (6689299652997,6689299653018) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (3323943/33554432:ℚ) (256179857418,256179857427) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw68,pw40,![pw244,pw245,pw246,pw247]⟩

private def shift_11100001 : Fin 3 → ℚ := ![(2708505/4194304:ℚ), (-508711/524288:ℚ), (-1419513/2097152:ℚ)]

private def mixed_11100001 : ℚ := (673107/262144:ℚ)

private def form_11100001 : CornerBilinear := cornerBilinearOf 2 shift_11100001 mixed_11100001

private theorem check_11100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11100001) (cross:=mixed_11100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11100001) (ps:=profiles) box_11100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt57 pt40 pt59 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw43,pw200,pw51,pw188] (by decide +kernel) (gx:=gap9Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_1110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110000 :=
  adaptiveCornerCheck_split box_1110000 true check_11100000 check_11100001

private def box_1110001 : RayRectangle := box_111000.half false true

private def pw248 := cornerPower qLo qHi (34274543/33554432:ℚ) (10342277286279,10342277286284) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (3474193/33554432:ℚ) (274774768755,274774768765) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (32834321/33554432:ℚ) (9661992989417,9661992989422) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw0,pw40,![pw248,pw249,pw250,pw249]⟩

private def shift_1110001 : Fin 3 → ℚ := ![(31211/32768:ℚ), (6120803/2097152:ℚ), (-7579545/8388608:ℚ)]

private def mixed_1110001 : ℚ := (-173897/65536:ℚ)

private def form_1110001 : CornerBilinear := cornerBilinearOf 2 shift_1110001 mixed_1110001

private theorem check_1110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110001) (cross:=mixed_1110001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110001) (ps:=profiles) box_1110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt58 pt60 pt27 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw205,pw200,pw205,pw48] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111000 :=
  adaptiveCornerCheck_split box_111000 false check_1110000 check_1110001

private def box_111001 : RayRectangle := box_11100.half true true

private def box_1110010 : RayRectangle := box_111001.half false false

private def pt62 : CornerPoint qLo qHi := ⟨pw68,pw26,![pw212,pw214,pw213,pw215]⟩

private def shift_1110010 : Fin 3 → ℚ := ![(5377777/4194304:ℚ), (4637429/2097152:ℚ), (-18028377/16777216:ℚ)]

private def mixed_1110010 : ℚ := (-661529/262144:ℚ)

private def form_1110010 : CornerBilinear := cornerBilinearOf 2 shift_1110010 mixed_1110010

private theorem check_1110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110010) (cross:=mixed_1110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110010) (ps:=profiles) box_1110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt43 pt60 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw205,pw42,pw51,pw138] (by decide +kernel) (gx:=gap9Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_1110011 : RayRectangle := box_111001.half false true

private def pw251 := cornerPower qLo qHi (35473367/33554432:ℚ) (10921463513180,10921463513190) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (6469673/33554432:ℚ) (736142213295,736142213311) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (31635497/33554432:ℚ) (9108864037345,9108864037353) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw0,pw26,![pw251,pw252,pw253,pw252]⟩

private def shift_1110011 : Fin 3 → ℚ := ![(2373759/4194304:ℚ), (-5491/524288:ℚ), (-9016323/16777216:ℚ)]

private def mixed_1110011 : ℚ := (230073/524288:ℚ)

private def form_1110011 : CornerBilinear := cornerBilinearOf 2 shift_1110011 mixed_1110011

private theorem check_1110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110011) (cross:=mixed_1110011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110011) (ps:=profiles) box_1110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt60 pt62 pt61 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw48,pw43,pw149] (by decide +kernel) (gx:=gap10Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111001 :=
  adaptiveCornerCheck_split box_111001 false check_1110010 check_1110011

private theorem check_11100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11100 :=
  adaptiveCornerCheck_split box_11100 true check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half true true

private def box_111010 : RayRectangle := box_11101.half false false

private def pw254 := cornerPower qLo qHi (9258155/8388608:ℚ) (11692063114355,11692063114370) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (3324757/8388608:ℚ) (2306513686658,2306513686683) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (5421909/8388608:ℚ) (5007141804332,5007141804358) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (1227605/8388608:ℚ) (475489317325,475489317338) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw68,pw12,![pw254,pw255,pw256,pw257]⟩

private def shift_111010 : Fin 3 → ℚ := ![(1771913/2097152:ℚ), (3711147/4194304:ℚ), (-6232333/8388608:ℚ)]

private def mixed_111010 : ℚ := (-812165/1048576:ℚ)

private def form_111010 : CornerBilinear := cornerBilinearOf 2 shift_111010 mixed_111010

private theorem check_111010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010) (cross:=mixed_111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010) (ps:=profiles) box_111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt47 pt62 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw228,pw30,pw13,pw48] (by decide +kernel) (gx:=gap9Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_111011 : RayRectangle := box_11101.half false true

private def pw258 := cornerPower qLo qHi (38957257/33554432:ℚ) (12669706591405,12669706591428) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (11374391/33554432:ℚ) (1800321892537,1800321892561) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (28151607/33554432:ℚ) (7570975466101,7570975466119) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw258,pw259,pw260,pw259]⟩

private def shift_111011 : Fin 3 → ℚ := ![(3398143/4194304:ℚ), (1483683/2097152:ℚ), (-12027617/16777216:ℚ)]

private def mixed_111011 : ℚ := (-282119/524288:ℚ)

private def form_111011 : CornerBilinear := cornerBilinearOf 2 shift_111011 mixed_111011

private theorem check_111011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111011) (cross:=mixed_111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111011) (ps:=profiles) box_111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt62 pt64 pt63 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw188,pw58,pw91] (by decide +kernel) (gx:=gap10Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_11101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11101 :=
  adaptiveCornerCheck_split box_11101 false check_111010 check_111011

private theorem check_1110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110 :=
  adaptiveCornerCheck_split box_1110 true check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half true true

private def pt66 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw53,pw52,pw52,pw52]⟩

private def shift_1111 : Fin 3 → ℚ := ![(6521935/8388608:ℚ), (5182211/8388608:ℚ), (-5287377/8388608:ℚ)]

private def mixed_1111 : ℚ := (-583193/1048576:ℚ)

private def form_1111 : CornerBilinear := cornerBilinearOf 2 shift_1111 mixed_1111

private theorem check_1111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111) (cross:=mixed_1111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111) (ps:=profiles) box_1111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt56 pt65 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw57,pw14,pw41,pw28] (by decide +kernel) (gx:=gap6Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111 :=
  adaptiveCornerCheck_split box_111 true check_1110 check_1111

private theorem check_11 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11 :=
  adaptiveCornerCheck_split box_11 false check_110 check_111

private theorem check_1 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_split box_1 true check_10 check_11

private theorem check_root : AdaptiveCornerCheck 2 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 6 → Fin 4 → ℚ := ![![(97/300:ℚ), (97/300:ℚ), (97/300:ℚ), (3/100:ℚ)], ![(33/100:ℚ), (33/100:ℚ), (33/100:ℚ), (1/100:ℚ)], ![(19/50:ℚ), (59/200:ℚ), (59/200:ℚ), (3/100:ℚ)], ![(19/50:ℚ), (61/200:ℚ), (61/200:ℚ), (1/100:ℚ)], ![(19/50:ℚ), (19/50:ℚ), (21/100:ℚ), (3/100:ℚ)], ![(19/50:ℚ), (19/50:ℚ), (23/100:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(169697121/500000000:ℚ), (331150761/1000000000:ℚ), (329454997/1000000000:ℚ)], ![(333879281/1000000000:ℚ), (66543829/200000000:ℚ), (166700787/500000000:ℚ)], ![(156532493/500000000:ℚ), (307516429/1000000000:ℚ), (75883717/200000000:ℚ)], ![(7747841/25000000:ℚ), (38836283/125000000:ℚ), (741008/1953125:ℚ)], ![(232737977/1000000000:ℚ), (1504243/3906250:ℚ), (76435163/200000000:ℚ)], ![(237383281/1000000000:ℚ), (5958361/15625000:ℚ), (76256323/200000000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 6, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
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


end HlawkaSeamThinStrip00Chart2
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    (let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 10 → Fin 4 → ℚ := ![![(47/100:ℚ), (673/1600:ℚ), (127/1600:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (673/1600:ℚ), (33/400:ℚ), (43/1600:ℚ)], ![(47/100:ℚ), (7/16:ℚ), (33/400:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (71/160:ℚ), (9/160:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (71/160:ℚ), (61/800:ℚ), (1/100:ℚ)], ![(779/1600:ℚ), (673/1600:ℚ), (33/400:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (673/1600:ℚ), (19/320:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (673/1600:ℚ), (127/1600:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (71/160:ℚ), (29/800:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (71/160:ℚ), (9/160:ℚ), (1/100:ℚ)]]
      let A : Fin 10 → Fin 3 → ℚ := ![![(108578199/1000000000:ℚ), (10873693/25000000:ℚ), (456474081/1000000000:ℚ)], ![(108610077/1000000000:ℚ), (216689373/500000000:ℚ), (458011177/1000000000:ℚ)], ![(92093857/1000000000:ℚ), (438365861/1000000000:ℚ), (234770141/500000000:ℚ)], ![(3432321/40000000:ℚ), (11291529/25000000:ℚ), (92506163/200000000:ℚ)], ![(3435389/40000000:ℚ), (444228641/1000000000:ℚ), (234943317/500000000:ℚ)], ![(18420753/200000000:ℚ), (26655923/62500000:ℚ), (481401467/1000000000:ℚ)], ![(88675871/1000000000:ℚ), (110526461/250000000:ℚ), (93843657/200000000:ℚ)], ![(44496653/500000000:ℚ), (26772019/62500000:ℚ), (48265439/100000000:ℚ)], ![(16478811/250000000:ℚ), (230753173/500000000:ℚ), (47257841/100000000:ℚ)], ![(66030079/1000000000:ℚ), (449114259/1000000000:ℚ), (242427831/500000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 10,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![x, y, 1]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 6 → Fin 4 → ℚ := ![![(97/300:ℚ), (97/300:ℚ), (97/300:ℚ), (3/100:ℚ)], ![(33/100:ℚ), (33/100:ℚ), (33/100:ℚ), (1/100:ℚ)], ![(19/50:ℚ), (59/200:ℚ), (59/200:ℚ), (3/100:ℚ)], ![(19/50:ℚ), (61/200:ℚ), (61/200:ℚ), (1/100:ℚ)], ![(19/50:ℚ), (19/50:ℚ), (21/100:ℚ), (3/100:ℚ)], ![(19/50:ℚ), (19/50:ℚ), (23/100:ℚ), (1/100:ℚ)]]
      let A : Fin 6 → Fin 3 → ℚ := ![![(169697121/500000000:ℚ), (331150761/1000000000:ℚ), (329454997/1000000000:ℚ)], ![(333879281/1000000000:ℚ), (66543829/200000000:ℚ), (166700787/500000000:ℚ)], ![(156532493/500000000:ℚ), (307516429/1000000000:ℚ), (75883717/200000000:ℚ)], ![(7747841/25000000:ℚ), (38836283/125000000:ℚ), (741008/1953125:ℚ)], ![(232737977/1000000000:ℚ), (1504243/3906250:ℚ), (76435163/200000000:ℚ)], ![(237383281/1000000000:ℚ), (5958361/15625000:ℚ), (76256323/200000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) := by
  intro x y hx hy
  constructor
  · obtain ⟨h,H⟩ := HlawkaSeamThinStrip111001Chart1.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaSeamThinStrip00Chart2.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj


#print axioms solution

