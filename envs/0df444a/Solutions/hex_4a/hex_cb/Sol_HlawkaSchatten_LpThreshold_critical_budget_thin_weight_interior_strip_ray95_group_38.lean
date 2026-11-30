-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_budget_thin_weight_interior_strip_ray95_group_38
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:42:41.07995+00:00
-- url     : https://prove2.me/submissions/7ac639de-7e4f-468d-a666-1d0d9f87ce0d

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

namespace HlawkaSeamThinStrip1000Chart2

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(11/25:ℚ), (151/400:ℚ), (61/400:ℚ), (3/100:ℚ)],![(181085967/1000000000:ℚ), (78431407/200000000:ℚ), (213378499/500000000:ℚ)]⟩,
  ⟨![(11/25:ℚ), (159/400:ℚ), (61/400:ℚ), (1/100:ℚ)],![(40369399/250000000:ℚ), (199966463/500000000:ℚ), (219294739/500000000:ℚ)]⟩,
  ⟨![(11/25:ℚ), (327/800:ℚ), (97/800:ℚ), (3/100:ℚ)],![(149641923/1000000000:ℚ), (416700039/1000000000:ℚ), (216829019/500000000:ℚ)]⟩,
  ⟨![(11/25:ℚ), (327/800:ℚ), (113/800:ℚ), (1/100:ℚ)],![(74982309/500000000:ℚ), (205574813/500000000:ℚ), (109721439/250000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (139/400:ℚ), (61/400:ℚ), (3/100:ℚ)],![(36193707/200000000:ℚ), (368002479/1000000000:ℚ), (225514493/500000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (147/400:ℚ), (61/400:ℚ), (1/100:ℚ)],![(40357443/250000000:ℚ), (372811991/1000000000:ℚ), (465758237/1000000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (327/800:ℚ), (73/800:ℚ), (3/100:ℚ)],![(235301/1953125:ℚ), (211983477/500000000:ℚ), (227779467/500000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (327/800:ℚ), (89/800:ℚ), (1/100:ℚ)],![(235301/1953125:ℚ), (412297319/1000000000:ℚ), (467228569/1000000000:ℚ)]⟩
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

private def box_0 : RayRectangle := box_root.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (87871/16777216:ℚ) (2426049861,2426049864) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (33466561/16777216:ℚ) (29875576322498,29875576322721) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw1,pw2]⟩

private def pw3 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (10848113/33554432:ℚ) (1670095165795,1670095165818) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (22706319/33554432:ℚ) (5384995648576,5384995648602) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (44402545/33554432:ℚ) (15589181833100,15589181833149) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw4,pw6]⟩

private def pw7 := cornerPower qLo qHi (848807/8388608:ℚ) (264942118753,264942118762) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (15928409/8388608:ℚ) (27630218359911,27630218360103) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw7,pw7,pw8,pw7]⟩

private def pw9 := cornerPower qLo qHi (24444159/33554432:ℚ) (6052699518433,6052699518456) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (9110273/33554432:ℚ) (1266382527406,1266382527427) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (42664705/33554432:ℚ) (14633272971982,14633272972023) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw9,pw10,pw11,pw10]⟩

private def gap0Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw12 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def gap1Cap : ℚ := 4*(pw12.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw12 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw13 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def pw14 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def pw15 := cornerPower (2-qHi) (2-qLo) (32/61:ℚ) (7650940999994,7650941000050) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def shift_0 : Fin 3 → ℚ := ![(9979193/16777216:ℚ), (740823/16777216:ℚ), (-108615/2097152:ℚ)]

private def mixed_0 : ℚ := (-2506269/8388608:ℚ)

private def form_0 : CornerBilinear := cornerBilinearOf 2 shift_0 mixed_0

private theorem check_0 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0) (cross:=mixed_0)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0) (ps:=profiles) box_0 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw13,pw14,pw15,pw16] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_1 : RayRectangle := box_root.half true true

private def box_10 : RayRectangle := box_1.half false false

private def box_100 : RayRectangle := box_10.half true false

private def pw17 := cornerPower qLo qHi (16998973/33554432:ℚ) (3403434921186,3403434921214) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (33332675/33554432:ℚ) (9895454492423,9895454492427) (by decide +kernel)

private def pw19 := cornerPower qLo qHi (33776189/33554432:ℚ) (10104950458911,10104950458915) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw17,pw18,pw17,pw19]⟩

private def pw20 := cornerPower qLo qHi (18494105/33554432:ℚ) (3889949238803,3889949238831) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (15060327/33554432:ℚ) (2809098675839,2809098675866) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw20,pw21,pw21,pw20]⟩

private def pw22 := cornerPower qLo qHi (1614163/2097152:ℚ) (6604158192119,6604158192140) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (1531565/2097152:ℚ) (6076610143226,6076610143249) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (482989/2097152:ℚ) (975620758992,975620759010) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (565587/2097152:ℚ) (1252995510401,1252995510422) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw12,![pw22,pw23,pw24,pw25]⟩

private def pw26 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def gap2Cap : ℚ := 4*(pw26.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw26 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw27 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def pw28 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw29 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def pw30 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def shift_100 : Fin 3 → ℚ := ![(1141403/2097152:ℚ), (1056105/8388608:ℚ), (-1716889/16777216:ℚ)]

private def mixed_100 : ℚ := (-1181643/8388608:ℚ)

private def form_100 : CornerBilinear := cornerBilinearOf 2 shift_100 mixed_100

private theorem check_100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100) (cross:=mixed_100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100) (ps:=profiles) box_100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw28,pw29,pw30] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_101 : RayRectangle := box_10.half true true

private def box_1010 : RayRectangle := box_101.half false false

private def pw31 := cornerPower qLo qHi (11652601/16777216:ℚ) (5611838436245,5611838436270) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (21901831/16777216:ℚ) (15257244125580,15257244125627) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw31,pw32,pw31,pw31]⟩

private def pw33 := cornerPower qLo qHi (20314883/33554432:ℚ) (4514194840409,4514194840436) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (30016765/33554432:ℚ) (8381273139836,8381273139849) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (3537667/33554432:ℚ) (282773968129,282773968138) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw33,pw34,pw35,pw33]⟩

private def pw36 := cornerPower qLo qHi (13262249/16777216:ℚ) (6889235331025,6889235331045) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (20292183/16777216:ℚ) (13518607783272,13518607783302) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (4873641/16777216:ℚ) (1409570981238,1409570981260) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw36,pw37,pw38,pw38]⟩

private def pw39 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw39.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw39 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap4Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw39.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw39 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw40 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw41 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (by decide +kernel)

private def pw42 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def pw43 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def shift_1010 : Fin 3 → ℚ := ![(1244021/2097152:ℚ), (2275607/8388608:ℚ), (-23143/524288:ℚ)]

private def mixed_1010 : ℚ := (48307/2097152:ℚ)

private def form_1010 : CornerBilinear := cornerBilinearOf 2 shift_1010 mixed_1010

private theorem check_1010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010) (cross:=mixed_1010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010) (ps:=profiles) box_1010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt7 pt8 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw40,pw41,pw42,pw43] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_1011 : RayRectangle := box_101.half false true

private def box_10110 : RayRectangle := box_1011.half false false

private def pw44 := cornerPower qLo qHi (23640829/33554432:ℚ) (5740470732780,5740470732805) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (26690819/33554432:ℚ) (6957829152984,6957829153004) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (1524995/33554432:ℚ) (74510453933,74510453939) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (15252221/33554432:ℚ) (2866039746651,2866039746678) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw26,pw12,![pw44,pw45,pw46,pw47]⟩

private def pw48 := cornerPower qLo qHi (14356095/16777216:ℚ) (7811313638756,7811313638772) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (19198337/16777216:ℚ) (12381965590510,12381965590531) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (1773183/16777216:ℚ) (283876834578,283876834587) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw26,pw0,![pw48,pw49,pw50,pw50]⟩

private def pw51 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw52 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw52.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw52 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw53 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw54 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (by decide +kernel)

private def pw55 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def pw56 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def shift_10110 : Fin 3 → ℚ := ![(-33737/524288:ℚ), (4455501/8388608:ℚ), (-1564113/4194304:ℚ)]

private def mixed_10110 : ℚ := (569127/1048576:ℚ)

private def form_10110 : CornerBilinear := cornerBilinearOf 2 shift_10110 mixed_10110

private theorem check_10110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10110) (cross:=mixed_10110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10110) (ps:=profiles) box_10110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt9 pt10 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw53,pw54,pw55,pw56] (by decide +kernel) (gx:=gap5Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_10111 : RayRectangle := box_1011.half false true

private def box_101110 : RayRectangle := box_10111.half true false

private def pw57 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (12919975/16777216:ℚ) (6609566428121,6609566428143) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (16440153/16777216:ℚ) (9683449134028,9683449134033) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (337063/16777216:ℚ) (20431707672,20431707676) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (4531367/16777216:ℚ) (1255924765804,1255924765825) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw26,pw57,![pw58,pw59,pw60,pw61]⟩

private def pw62 := cornerPower qLo qHi (14637437/16777216:ℚ) (8055328828591,8055328828606) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (14722691/16777216:ℚ) (8129817563381,8129817563395) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (2139779/16777216:ℚ) (382373020964,382373020976) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (2054525/16777216:ℚ) (358509593427,358509593438) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw3,pw57,![pw62,pw63,pw64,pw65]⟩

private def gap6Cap : ℚ := 4*(pw51.cert.values.hi)

private theorem gap6 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_uniform pw51 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap7Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw39.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw39 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw66 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def shift_101110 : Fin 3 → ℚ := ![(4506815/4194304:ℚ), (373019/2097152:ℚ), (-538215/4194304:ℚ)]

private def mixed_101110 : ℚ := (-1249145/1048576:ℚ)

private def form_101110 : CornerBilinear := cornerBilinearOf 2 shift_101110 mixed_101110

private theorem check_101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101110) (cross:=mixed_101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101110) (ps:=profiles) box_101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt12 pt6 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw53,pw28,pw52,pw66] (by decide +kernel) (gx:=gap6Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_101111 : RayRectangle := box_10111.half true true

private def pw67 := cornerPower qLo qHi (8166281/8388608:ℚ) (9583198687891,9583198687897) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (8610935/8388608:ℚ) (10423314094467,10423314094472) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (222327/8388608:ℚ) (31695184375,31695184379) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw67,pw68,pw69,pw69]⟩

private def gap8Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw13.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw13 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw70 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private def pw71 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def pw72 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def shift_101111 : Fin 3 → ℚ := ![(1156705/2097152:ℚ), (402027/2097152:ℚ), (-581727/4194304:ℚ)]

private def mixed_101111 : ℚ := (-259005/524288:ℚ)

private def form_101111 : CornerBilinear := cornerBilinearOf 2 shift_101111 mixed_101111

private theorem check_101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101111) (cross:=mixed_101111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101111) (ps:=profiles) box_101111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt11 pt13 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw28,pw70,pw71,pw72] (by decide +kernel) (gx:=gap6Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_10111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10111 :=
  adaptiveCornerCheck_split box_10111 true check_101110 check_101111

private theorem check_1011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011 :=
  adaptiveCornerCheck_split box_1011 false check_10110 check_10111

private theorem check_101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101 :=
  adaptiveCornerCheck_split box_101 false check_1010 check_1011

private theorem check_10 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10 :=
  adaptiveCornerCheck_split box_10 true check_100 check_101

private def box_11 : RayRectangle := box_1.half false true

private def box_110 : RayRectangle := box_11.half true false

private def box_1100 : RayRectangle := box_110.half false false

private def box_11000 : RayRectangle := box_1100.half true false

private def pw73 := cornerPower qLo qHi (21944183/33554432:ℚ) (5101344027428,5101344027454) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (19998857/33554432:ℚ) (4403399127124,4403399127151) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (11610249/33554432:ℚ) (1859848363339,1859848363363) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (13555575/33554432:ℚ) (2377432111196,2377432111222) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw3,pw26,![pw73,pw74,pw75,pw76]⟩

private def pw77 := cornerPower qLo qHi (5356793/8388608:ℚ) (4912165861618,4912165861644) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (3031815/8388608:ℚ) (1992814421916,1992814421941) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (7226119/8388608:ℚ) (7894389235889,7894389235905) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (1162489/8388608:ℚ) (436139101257,436139101269) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw12,pw3,![pw77,pw78,pw79,pw80]⟩

private def pw81 := cornerPower qLo qHi (12952173/16777216:ℚ) (6635692584199,6635692584221) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (8019347/16777216:ℚ) (3103782720226,3103782720254) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (12213651/16777216:ℚ) (6046085191175,6046085191199) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (369261/16777216:ℚ) (23610469349,23610469353) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw12,pw26,![pw81,pw82,pw83,pw84]⟩

private def gap9Cap : ℚ := 4*(pw51.cert.values.hi)

private theorem gap9 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_uniform pw51 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw85 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def shift_11000 : Fin 3 → ℚ := ![(5455541/8388608:ℚ), (372113/2097152:ℚ), (-1716889/16777216:ℚ)]

private def mixed_11000 : ℚ := (-128387/262144:ℚ)

private def form_11000 : CornerBilinear := cornerBilinearOf 2 shift_11000 mixed_11000

private theorem check_11000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000) (cross:=mixed_11000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000) (ps:=profiles) box_11000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt15 pt16 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw56,pw53,pw85] (by decide +kernel) (gx:=gap2Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_11001 : RayRectangle := box_1100.half true true

private def box_110010 : RayRectangle := box_11001.half false false

private def pw86 := cornerPower qLo qHi (11853155/16777216:ℚ) (5765692217853,5765692217877) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (9118365/16777216:ℚ) (3804497442452,3804497442479) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (3464547/16777216:ℚ) (820699728192,820699728209) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw26,pw26,![pw86,pw87,pw87,pw88]⟩

private def pw89 := cornerPower qLo qHi (854337/1048576:ℚ) (7227444746192,7227444746211) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (718527/1048576:ℚ) (5493101126795,5493101126820) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (456383/1048576:ℚ) (2675468715416,2675468715443) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (67905/1048576:ℚ) (130604455270,130604455277) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw26,pw12,![pw89,pw90,pw91,pw92]⟩

private def gap10Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw52.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw52 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw93 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw94 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def shift_110010 : Fin 3 → ℚ := ![(1091113/2097152:ℚ), (311879/4194304:ℚ), (-642271/8388608:ℚ)]

private def mixed_110010 : ℚ := (249951/1048576:ℚ)

private def form_110010 : CornerBilinear := cornerBilinearOf 2 shift_110010 mixed_110010

private theorem check_110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110010) (cross:=mixed_110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110010) (ps:=profiles) box_110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt6 pt18 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw93,pw13,pw85,pw94] (by decide +kernel) (gx:=gap9Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_110011 : RayRectangle := box_11001.half false true

private def pw95 := cornerPower qLo qHi (30043031/33554432:ℚ) (8392900206529,8392900206542) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (20288617/33554432:ℚ) (4504947547545,4504947547573) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (3511401/33554432:ℚ) (279453568895,279453568905) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw95,pw96,pw96,pw97]⟩

private def pw98 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw99 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def shift_110011 : Fin 3 → ℚ := ![(2502479/4194304:ℚ), (1068041/4194304:ℚ), (-1604795/16777216:ℚ)]

private def mixed_110011 : ℚ := (-506211/1048576:ℚ)

private def form_110011 : CornerBilinear := cornerBilinearOf 2 shift_110011 mixed_110011

private theorem check_110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110011) (cross:=mixed_110011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110011) (ps:=profiles) box_110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt19 pt17 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw98,pw14,pw13,pw99] (by decide +kernel) (gx:=gap10Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_11001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11001 :=
  adaptiveCornerCheck_split box_11001 false check_110010 check_110011

private theorem check_1100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100 :=
  adaptiveCornerCheck_split box_1100 true check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half false true

private def box_11010 : RayRectangle := box_1101.half true false

private def pw100 := cornerPower qLo qHi (28701947/33554432:ℚ) (7806897338413,7806897338429) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (13241093/33554432:ℚ) (2290608378174,2290608378199) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (38406917/33554432:ℚ) (12387201305936,12387201305957) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw0,pw26,![pw100,pw101,pw102,pw101]⟩

private def pw103 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (by decide +kernel)

private def shift_11010 : Fin 3 → ℚ := ![(5371621/8388608:ℚ), (-31391/262144:ℚ), (-1632969/16777216:ℚ)]

private def mixed_11010 : ℚ := (109693/1048576:ℚ)

private def form_11010 : CornerBilinear := cornerBilinearOf 2 shift_11010 mixed_11010

private theorem check_11010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11010) (cross:=mixed_11010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11010) (ps:=profiles) box_11010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt17 pt3 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw53,pw39,pw103,pw94] (by decide +kernel) (gx:=gap4Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_11011 : RayRectangle := box_1101.half true true

private def pw104 := cornerPower qLo qHi (4092857/4194304:ℚ) (9619368569087,9619368569093) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (2198599/4194304:ℚ) (3592493753202,3592493753229) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (4295751/4194304:ℚ) (10386055410686,10386055410692) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw104,pw105,pw106,pw105]⟩

private def shift_11011 : Fin 3 → ℚ := ![(5493231/8388608:ℚ), (-42157/4194304:ℚ), (-523267/4194304:ℚ)]

private def mixed_11011 : ℚ := (6111/131072:ℚ)

private def form_11011 : CornerBilinear := cornerBilinearOf 2 shift_11011 mixed_11011

private theorem check_11011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11011) (cross:=mixed_11011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11011) (ps:=profiles) box_11011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt20 pt21 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw28,pw56,pw70,pw29] (by decide +kernel) (gx:=gap4Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_1101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1101 :=
  adaptiveCornerCheck_split box_1101 true check_11010 check_11011

private theorem check_110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110 :=
  adaptiveCornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half true true

private def box_1110 : RayRectangle := box_111.half false false

private def box_11100 : RayRectangle := box_1110.half false false

private def box_111000 : RayRectangle := box_11100.half true false

private def box_1110000 : RayRectangle := box_111000.half false false

private def pw107 := cornerPower qLo qHi (26302459/33554432:ℚ) (6798053934796,6798053934817) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (24029189/33554432:ℚ) (5890651829561,5890651829585) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (11446277/33554432:ℚ) (1818388918267,1818388918290) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (5330939/33554432:ℚ) (541626951658,541626951671) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw51,pw12,![pw107,pw108,pw109,pw110]⟩

private def pw111 := cornerPower qLo qHi (30218293/33554432:ℚ) (8470634893648,8470634893661) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (28501963/33554432:ℚ) (7720858498579,7720858498595) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (7530443/33554432:ℚ) (936421311991,936421312009) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (858165/33554432:ℚ) (29954070125,29954070129) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw51,pw57,![pw111,pw112,pw113,pw114]⟩

private def pw115 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def gap11Cap : ℚ := 4*(pw115.cert.values.hi)

private theorem gap11 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_uniform pw115 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw116 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def shift_1110000 : Fin 3 → ℚ := ![(2556437/2097152:ℚ), (373019/2097152:ℚ), (-538215/4194304:ℚ)]

private def mixed_1110000 : ℚ := (-29223/32768:ℚ)

private def form_1110000 : CornerBilinear := cornerBilinearOf 2 shift_1110000 mixed_1110000

private theorem check_1110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110000) (cross:=mixed_1110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110000) (ps:=profiles) box_1110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt13 pt23 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw98,pw98,pw116,pw72] (by decide +kernel) (gx:=gap11Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_1110001 : RayRectangle := box_111000.half false true

private def pw117 := cornerPower qLo qHi (1947631/2097152:ℚ) (8893769800984,8893769800994) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (1722385/2097152:ℚ) (7319581020889,7319581020907) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (673809/2097152:ℚ) (1653735026151,1653735026174) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (149521/2097152:ℚ) (152111685666,152111685673) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw26,pw57,![pw117,pw118,pw119,pw120]⟩

private def pw121 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap12Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw121.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw121 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw122 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw123 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def pw124 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def shift_1110001 : Fin 3 → ℚ := ![(875783/2097152:ℚ), (46487/1048576:ℚ), (-236103/8388608:ℚ)]

private def mixed_1110001 : ℚ := (46261/262144:ℚ)

private def form_1110001 : CornerBilinear := cornerBilinearOf 2 shift_1110001 mixed_1110001

private theorem check_1110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110001) (cross:=mixed_1110001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110001) (ps:=profiles) box_1110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt24 pt19 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw122,pw53,pw123,pw124] (by decide +kernel) (gx:=gap12Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private theorem check_111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111000 :=
  adaptiveCornerCheck_split box_111000 false check_1110000 check_1110001

private def box_111001 : RayRectangle := box_11100.half true true

private def box_1110010 : RayRectangle := box_111001.half false false

private def box_11100100 : RayRectangle := box_1110010.half true false

private def pw125 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (30939869/33554432:ℚ) (8793454460344,8793454460355) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (31974691/33554432:ℚ) (9264143674260,9264143674268) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (2614563/33554432:ℚ) (175107833597,175107833604) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (1579741/33554432:ℚ) (78794304208,78794304214) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw3,pw125,![pw126,pw127,pw128,pw129]⟩

private def pw130 := cornerPower qLo qHi (32241353/33554432:ℚ) (9386897740707,9386897740714) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (30673207/33554432:ℚ) (8673636009111,8673636009123) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (5507383/33554432:ℚ) (570314114227,570314114241) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (1313079/33554432:ℚ) (58780084607,58780084612) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw51,pw125,![pw130,pw131,pw132,pw133]⟩

private def gap13Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw13.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw13 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw134 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def shift_11100100 : Fin 3 → ℚ := ![(3302123/2097152:ℚ), (432157/2097152:ℚ), (-313461/2097152:ℚ)]

private def mixed_11100100 : ℚ := (-358065/262144:ℚ)

private def form_11100100 : CornerBilinear := cornerBilinearOf 2 shift_11100100 mixed_11100100

private theorem check_11100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11100100) (cross:=mixed_11100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11100100) (ps:=profiles) box_11100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt26 pt24 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw134,pw134,pw52,pw121] (by decide +kernel) (gx:=gap11Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_11100101 : RayRectangle := box_1110010.half true true

private def box_111001010 : RayRectangle := box_11100101.half false false

private def pw135 := cornerPower qLo qHi (15834385/16777216:ℚ) (9124053208205,9124053208214) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (15622895/16777216:ℚ) (8931658826232,8931658826242) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (1991407/16777216:ℚ) (341210446721,341210446732) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (105745/16777216:ℚ) (3253518865,3253518868) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw115,pw125,![pw135,pw136,pw137,pw138]⟩

private def pw139 := cornerPower qLo qHi (4138249/4194304:ℚ) (9789006369179,9789006369183) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (4250359/4194304:ℚ) (10212649628478,10212649628482) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (318199/4194304:ℚ) (167843166212,167843166220) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw115,pw0,![pw139,pw140,pw141,pw141]⟩

private def pw142 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def gap14Cap : ℚ := 4*(pw142.cert.values.hi)

private theorem gap14 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_uniform pw142 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap15Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw53.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw53 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw143 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def shift_111001010 : Fin 3 → ℚ := ![(-424139/262144:ℚ), (371897/2097152:ℚ), (-521467/4194304:ℚ)]

private def mixed_111001010 : ℚ := (288033/131072:ℚ)

private def form_111001010 : CornerBilinear := cornerBilinearOf 2 shift_111001010 mixed_111001010

private theorem check_111001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111001010) (cross:=mixed_111001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111001010) (ps:=profiles) box_111001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt14 pt28 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw28,pw43,pw121,pw143] (by decide +kernel) (gx:=gap14Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_111001011 : RayRectangle := box_11100101.half false true

private def pw144 := cornerPower qLo qHi (4174073/4194304:ℚ) (9923658110331,9923658110335) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (4214535/4194304:ℚ) (10076557595753,10076557595757) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (544519/4194304:ℚ) (393276472194,393276472206) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw51,pw0,![pw144,pw145,pw146,pw146]⟩

private def pw147 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap16Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw147.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw147 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111001011 : Fin 3 → ℚ := ![(-190743/131072:ℚ), (373939/2097152:ℚ), (-70515/524288:ℚ)]

private def mixed_111001011 : ℚ := (285991/131072:ℚ)

private def form_111001011 : CornerBilinear := cornerBilinearOf 2 shift_111001011 mixed_111001011

private theorem check_111001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111001011) (cross:=mixed_111001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111001011) (ps:=profiles) box_111001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt29 pt27 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw28,pw43,pw124,pw71] (by decide +kernel) (gx:=gap16Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_11100101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11100101 :=
  adaptiveCornerCheck_split box_11100101 false check_111001010 check_111001011

private theorem check_1110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110010 :=
  adaptiveCornerCheck_split box_1110010 true check_11100100 check_11100101

private def box_1110011 : RayRectangle := box_111001.half false true

private def box_11100110 : RayRectangle := box_1110011.half true false

private def pw148 := cornerPower qLo qHi (32860991/33554432:ℚ) (9674434807223,9674434807229) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (30053569/33554432:ℚ) (8397566693415,8397566693428) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (9082049/33554432:ℚ) (1260169872885,1260169872906) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (4887745/33554432:ℚ) (472013947059,472013947072) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw26,pw125,![pw148,pw149,pw150,pw151]⟩

private def shift_11100110 : Fin 3 → ℚ := ![(-791641/2097152:ℚ), (-250073/2097152:ℚ), (396519/4194304:ℚ)]

private def mixed_11100110 : ℚ := (324165/262144:ℚ)

private def form_11100110 : CornerBilinear := cornerBilinearOf 2 shift_11100110 mixed_11100110

private theorem check_11100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11100110) (cross:=mixed_11100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11100110) (ps:=profiles) box_11100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt27 pt25 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw28,pw122,pw116,pw71] (by decide +kernel) (gx:=gap12Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_11100111 : RayRectangle := box_1110011.half true true

private def pw152 := cornerPower qLo qHi (33429453/33554432:ℚ) (9941029810275,9941029810278) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (33679411/33554432:ℚ) (10059098813606,10059098813609) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (8513587/33554432:ℚ) (1137462779973,1137462779992) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw26,pw0,![pw152,pw153,pw154,pw154]⟩

private def shift_11100111 : Fin 3 → ℚ := ![(-2601869/2097152:ℚ), (22697/131072:ℚ), (-2706499/16777216:ℚ)]

private def mixed_11100111 : ℚ := (582769/262144:ℚ)

private def form_11100111 : CornerBilinear := cornerBilinearOf 2 shift_11100111 mixed_11100111

private theorem check_11100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11100111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11100111) (cross:=mixed_11100111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11100111) (ps:=profiles) box_11100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt30 pt31 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw28,pw43,pw72,pw72] (by decide +kernel) (gx:=gap12Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_1110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110011 :=
  adaptiveCornerCheck_split box_1110011 true check_11100110 check_11100111

private theorem check_111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111001 :=
  adaptiveCornerCheck_split box_111001 false check_1110010 check_1110011

private theorem check_11100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11100 :=
  adaptiveCornerCheck_split box_11100 true check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half false true

private def box_111010 : RayRectangle := box_11101.half true false

private def pw155 := cornerPower qLo qHi (16470849/16777216:ℚ) (9712121401648,9712121401653) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (12889279/16777216:ℚ) (6584694463943,6584694463964) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (8694975/16777216:ℚ) (3528336393783,3528336393811) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (4500671/16777216:ℚ) (1242466997940,1242466997961) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw12,pw57,![pw155,pw156,pw157,pw158]⟩

private def shift_111010 : Fin 3 → ℚ := ![(-359233/4194304:ℚ), (-553653/4194304:ℚ), (1638593/16777216:ℚ)]

private def mixed_111010 : ℚ := (924645/1048576:ℚ)

private def form_111010 : CornerBilinear := cornerBilinearOf 2 shift_111010 mixed_111010

private theorem check_111010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010) (cross:=mixed_111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010) (ps:=profiles) box_111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt25 pt20 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw28,pw93,pw56,pw72] (by decide +kernel) (gx:=gap10Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_111011 : RayRectangle := box_11101.half true true

private def box_1110110 : RayRectangle := box_111011.half true false

private def box_11101100 : RayRectangle := box_1110110.half false false

private def pw159 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (32256413/33554432:ℚ) (9393848177790,9393848177797) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (26463843/33554432:ℚ) (6864282559735,6864282559756) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (13880931/33554432:ℚ) (2468506471935,2468506471961) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (5492323/33554432:ℚ) (567844294888,567844294902) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw159,pw57,![pw160,pw161,pw162,pw163]⟩

private def pw164 := cornerPower qLo qHi (33226791/33554432:ℚ) (9845679518107,9845679518111) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (29687769/33554432:ℚ) (8236142492612,8236142492626) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (12910553/33554432:ℚ) (2200642803017,2200642803043) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (8716249/33554432:ℚ) (1180676272857,1180676272877) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw159,pw125,![pw164,pw165,pw166,pw167]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw52.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw52 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11101100 : Fin 3 → ℚ := ![(-3368267/2097152:ℚ), (-1058777/2097152:ℚ), (52651/131072:ℚ)]

private def mixed_11101100 : ℚ := (728517/262144:ℚ)

private def form_11101100 : CornerBilinear := cornerBilinearOf 2 shift_11101100 mixed_11101100

private theorem check_11101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101100) (cross:=mixed_11101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101100) (ps:=profiles) box_11101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt31 pt34 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw28,pw98,pw123,pw72] (by decide +kernel) (gx:=gap17Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_11101101 : RayRectangle := box_1110110.half false true

private def pw168 := cornerPower qLo qHi (16668657/16777216:ℚ) (9897637356127,9897637356130) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (14788623/16777216:ℚ) (8187597486848,8187597486862) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (8497167/16777216:ℚ) (3401962935918,3401962935946) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (6400015/16777216:ℚ) (2170858577846,2170858577871) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw12,pw125,![pw168,pw169,pw170,pw171]⟩

private def pw172 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def gap18Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw172.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw172 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11101101 : Fin 3 → ℚ := ![(-2036705/2097152:ℚ), (-74689/262144:ℚ), (1372321/8388608:ℚ)]

private def mixed_11101101 : ℚ := (287381/131072:ℚ)

private def form_11101101 : CornerBilinear := cornerBilinearOf 2 shift_11101101 mixed_11101101

private theorem check_11101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11101101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101101) (cross:=mixed_11101101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101101) (ps:=profiles) box_11101101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt35 pt33 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw28,pw98,pw29,pw94] (by decide +kernel) (gx:=gap18Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private theorem check_1110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110110 :=
  adaptiveCornerCheck_split box_1110110 false check_11101100 check_11101101

private def box_1110111 : RayRectangle := box_111011.half true true

private def pw173 := cornerPower qLo qHi (33871649/33554432:ℚ) (10150253011645,10150253011649) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (33237215/33554432:ℚ) (9850575621001,9850575621005) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (16459999/33554432:ℚ) (3233994382641,3233994382668) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw173,pw174,pw175,pw175]⟩

private def shift_1110111 : Fin 3 → ℚ := ![(869773/1048576:ℚ), (1494563/2097152:ℚ), (-11389329/16777216:ℚ)]

private def mixed_1110111 : ℚ := (34127/524288:ℚ)

private def form_1110111 : CornerBilinear := cornerBilinearOf 2 shift_1110111 mixed_1110111

private theorem check_1110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110111) (cross:=mixed_1110111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110111) (ps:=profiles) box_1110111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt32 pt36 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw43,pw43,pw29,pw39] (by decide +kernel) (gx:=gap10Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_111011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111011 :=
  adaptiveCornerCheck_split box_111011 true check_1110110 check_1110111

private theorem check_11101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11101 :=
  adaptiveCornerCheck_split box_11101 true check_111010 check_111011

private theorem check_1110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110 :=
  adaptiveCornerCheck_split box_1110 false check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def box_111100 : RayRectangle := box_11110.half false false

private def pw176 := cornerPower qLo qHi (15736831/16777216:ℚ) (9035119432472,9035119432482) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (9428993/16777216:ℚ) (4011953316864,4011953316892) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (13623297/16777216:ℚ) (7188854313954,7188854313973) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (5234689/16777216:ℚ) (1578628668523,1578628668546) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw57,pw12,![pw176,pw177,pw178,pw179]⟩

private def pw180 := cornerPower qLo qHi (33158027/33554432:ℚ) (9813403913599,9813403913603) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (25562229/33554432:ℚ) (6497328507932,6497328507954) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (17173621/33554432:ℚ) (3459022609472,3459022609500) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw57,pw57,![pw180,pw181,pw181,pw182]⟩

private def shift_111100 : Fin 3 → ℚ := ![(335069/4194304:ℚ), (-1132967/4194304:ℚ), (249989/16777216:ℚ)]

private def mixed_111100 : ℚ := (607151/524288:ℚ)

private def form_111100 : CornerBilinear := cornerBilinearOf 2 shift_111100 mixed_111100

private theorem check_111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111100) (cross:=mixed_111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111100) (ps:=profiles) box_111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt33 pt38 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw28,pw27,pw40,pw29] (by decide +kernel) (gx:=gap7Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_111101 : RayRectangle := box_11110.half false true

private def pw183 := cornerPower qLo qHi (16819107/16777216:ℚ) (10039603791154,10039603791157) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (12541021/16777216:ℚ) (6304945589709,6304945589732) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (16735325/16777216:ℚ) (9960454011634,9960454011638) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw0,pw57,![pw183,pw184,pw185,pw184]⟩

private def shift_111101 : Fin 3 → ℚ := ![(168387/524288:ℚ), (71459/2097152:ℚ), (-696523/4194304:ℚ)]

private def mixed_111101 : ℚ := (789007/1048576:ℚ)

private def form_111101 : CornerBilinear := cornerBilinearOf 2 shift_111101 mixed_111101

private theorem check_111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111101) (cross:=mixed_111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111101) (ps:=profiles) box_111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt39 pt22 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw43,pw27,pw43,pw13] (by decide +kernel) (gx:=gap8Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private theorem check_11110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11110 :=
  adaptiveCornerCheck_split box_11110 false check_111100 check_111101

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half false false

private def box_1111100 : RayRectangle := box_111110.half true false

private def pw186 := cornerPower qLo qHi (33904395/33554432:ℚ) (10165810537970,10165810537974) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (29010165/33554432:ℚ) (7940189311119,7940189311134) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (24815861/33554432:ℚ) (6199224316093,6199224316116) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (20621557/33554432:ℚ) (4622680236626,4622680236653) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw57,pw125,![pw186,pw187,pw188,pw189]⟩

private def shift_1111100 : Fin 3 → ℚ := ![(6082487/4194304:ℚ), (75095/65536:ℚ), (-1097947/1048576:ℚ)]

private def mixed_1111100 : ℚ := (-10961/16384:ℚ)

private def form_1111100 : CornerBilinear := cornerBilinearOf 2 shift_1111100 mixed_1111100

private theorem check_1111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111100) (cross:=mixed_1111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111100) (ps:=profiles) box_1111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt36 pt39 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw43,pw98,pw27,pw56] (by decide +kernel) (gx:=gap7Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_1111101 : RayRectangle := box_111110.half true true

private def pw190 := cornerPower qLo qHi (8832519/8388608:ℚ) (10851623768156,10851623768165) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (7944697/8388608:ℚ) (9174343041455,9174343041463) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (5847545/8388608:ℚ) (5644305309838,5644305309863) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw57,pw0,![pw190,pw191,pw192,pw192]⟩

private def pw193 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def shift_1111101 : Fin 3 → ℚ := ![(9866645/4194304:ℚ), (3345509/2097152:ℚ), (-24164435/16777216:ℚ)]

private def mixed_1111101 : ℚ := (-445673/262144:ℚ)

private def form_1111101 : CornerBilinear := cornerBilinearOf 2 shift_1111101 mixed_1111101

private theorem check_1111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111101) (cross:=mixed_1111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111101) (ps:=profiles) box_1111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt37 pt41 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw193,pw28,pw13,pw42] (by decide +kernel) (gx:=gap7Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111110 :=
  adaptiveCornerCheck_split box_111110 true check_1111100 check_1111101

private def box_111111 : RayRectangle := box_11111.half false true

private def pw194 := cornerPower qLo qHi (36988209/33554432:ℚ) (11669847216345,11669847216360) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (30120655/33554432:ℚ) (8427296470972,8427296470985) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw194,pw195,pw195,pw195]⟩

private def pw196 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def shift_111111 : Fin 3 → ℚ := ![(7247955/4194304:ℚ), (5556093/4194304:ℚ), (-19025617/16777216:ℚ)]

private def mixed_111111 : ℚ := (-588973/524288:ℚ)

private def form_111111 : CornerBilinear := cornerBilinearOf 2 shift_111111 mixed_111111

private theorem check_111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111111) (cross:=mixed_111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111111) (ps:=profiles) box_111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt42 pt40 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw196,pw134,pw28,pw98] (by decide +kernel) (gx:=gap8Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_11111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11111 :=
  adaptiveCornerCheck_split box_11111 false check_111110 check_111111

private theorem check_1111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1111 :=
  adaptiveCornerCheck_split box_1111 true check_11110 check_11111

private theorem check_111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111 :=
  adaptiveCornerCheck_split box_111 false check_1110 check_1111

private theorem check_11 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11 :=
  adaptiveCornerCheck_split box_11 true check_110 check_111

private theorem check_1 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_split box_1 false check_10 check_11

private theorem check_root : AdaptiveCornerCheck 2 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root true check_0 check_1

def weights : Fin 8 → Fin 4 → ℚ := ![![(11/25:ℚ), (151/400:ℚ), (61/400:ℚ), (3/100:ℚ)], ![(11/25:ℚ), (159/400:ℚ), (61/400:ℚ), (1/100:ℚ)], ![(11/25:ℚ), (327/800:ℚ), (97/800:ℚ), (3/100:ℚ)], ![(11/25:ℚ), (327/800:ℚ), (113/800:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (139/400:ℚ), (61/400:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (147/400:ℚ), (61/400:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (327/800:ℚ), (73/800:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (327/800:ℚ), (89/800:ℚ), (1/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(181085967/1000000000:ℚ), (78431407/200000000:ℚ), (213378499/500000000:ℚ)], ![(40369399/250000000:ℚ), (199966463/500000000:ℚ), (219294739/500000000:ℚ)], ![(149641923/1000000000:ℚ), (416700039/1000000000:ℚ), (216829019/500000000:ℚ)], ![(74982309/500000000:ℚ), (205574813/500000000:ℚ), (109721439/250000000:ℚ)], ![(36193707/200000000:ℚ), (368002479/1000000000:ℚ), (225514493/500000000:ℚ)], ![(40357443/250000000:ℚ), (372811991/1000000000:ℚ), (465758237/1000000000:ℚ)], ![(235301/1953125:ℚ), (211983477/500000000:ℚ), (227779467/500000000:ℚ)], ![(235301/1953125:ℚ), (412297319/1000000000:ℚ), (467228569/1000000000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 8, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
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


end HlawkaSeamThinStrip1000Chart2
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaSeamThinStrip111111Chart2

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(47/100:ℚ), (671/1600:ℚ), (33/400:ℚ), (9/320:ℚ)],![(54877007/500000000:ℚ), (436074371/1000000000:ℚ), (90834323/200000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (671/1600:ℚ), (161/1600:ℚ), (1/100:ℚ)],![(109956807/1000000000:ℚ), (84169423/200000000:ℚ), (234598039/500000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (7/16:ℚ), (33/400:ℚ), (1/100:ℚ)],![(9198907/100000000:ℚ), (219514951/500000000:ℚ), (117245257/250000000:ℚ)]⟩,
  ⟨![(781/1600:ℚ), (671/1600:ℚ), (33/400:ℚ), (1/100:ℚ)],![(46012109/500000000:ℚ), (5312201/12500000:ℚ), (241499851/500000000:ℚ)]⟩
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

private def box_0 : RayRectangle := box_root.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (78455/16777216:ℚ) (2027122691,2027122694) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (33475977/16777216:ℚ) (29888900069643,29888900069866) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw1,pw2]⟩

private def pw3 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (11473137/33554432:ℚ) (1825156685281,1825156685305) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (22081295/33554432:ℚ) (5151955842577,5151955842603) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (45027569/33554432:ℚ) (15938412231160,15938412231213) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw4,pw6]⟩

private def pw7 := cornerPower qLo qHi (1550533/33554432:ℚ) (76497792035,76497792040) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (65558331/33554432:ℚ) (28908843472561,28908843472770) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw7,pw7,pw8,pw7]⟩

private def pw9 := cornerPower qLo qHi (10620185/16777216:ℚ) (4844464323338,4844464323365) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (6157031/16777216:ℚ) (2041685594069,2041685594094) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (22934247/16777216:ℚ) (16412766214873,16412766214930) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw9,pw10,pw11,pw10]⟩

private def gap0Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw12 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def gap1Cap : ℚ := 4*(pw12.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw12 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw13 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def pw14 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def pw15 := cornerPower (2-qHi) (2-qLo) (32/63:ℚ) (7549181744902,7549181744960) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def shift_0 : Fin 3 → ℚ := ![(23787199/33554432:ℚ), (558637/8388608:ℚ), (840925/33554432:ℚ)]

private def mixed_0 : ℚ := (-4029895/16777216:ℚ)

private def form_0 : CornerBilinear := cornerBilinearOf 2 shift_0 mixed_0

private theorem check_0 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0) (cross:=mixed_0)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0) (ps:=profiles) box_0 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw13,pw14,pw15,pw16] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_1 : RayRectangle := box_root.half true true

private def box_10 : RayRectangle := box_1.half true false

private def box_100 : RayRectangle := box_10.half false false

private def pw17 := cornerPower qLo qHi (1120499/2097152:ℚ) (3702917084564,3702917084592) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (2025229/2097152:ℚ) (9461906904561,9461906904568) (by decide +kernel)

private def pw19 := cornerPower qLo qHi (2169075/2097152:ℚ) (10548998651004,10548998651011) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw17,pw18,pw17,pw19]⟩

private def pw20 := cornerPower qLo qHi (527649/1048576:ℚ) (3367265308730,3367265308757) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (520927/1048576:ℚ) (3299528363811,3299528363839) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw20,pw21,pw21,pw20]⟩

private def pw22 := cornerPower qLo qHi (24274001/33554432:ℚ) (5986055772073,5986055772096) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (26057647/33554432:ℚ) (6698041378529,6698041378550) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (9280431/33554432:ℚ) (1304075887424,1304075887444) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (7496785/33554432:ℚ) (929796255330,929796255347) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw12,![pw22,pw23,pw24,pw25]⟩

private def pw26 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def gap2Cap : ℚ := 4*(pw26.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw26 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw27 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def pw28 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw29 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def pw30 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def shift_100 : Fin 3 → ℚ := ![(11365585/16777216:ℚ), (999375/8388608:ℚ), (-3361/524288:ℚ)]

private def mixed_100 : ℚ := (-467193/4194304:ℚ)

private def form_100 : CornerBilinear := cornerBilinearOf 2 shift_100 mixed_100

private theorem check_100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100) (cross:=mixed_100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100) (ps:=profiles) box_100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw28,pw29,pw30] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_101 : RayRectangle := box_10.half false true

private def box_1010 : RayRectangle := box_101.half true false

private def pw31 := cornerPower qLo qHi (1288235/2097152:ℚ) (4619199876816,4619199876843) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (1333205/2097152:ℚ) (4877368978071,4877368978098) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (808917/2097152:ℚ) (2209326436877,2209326436903) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (763947/2097152:ℚ) (2017847120698,2017847120723) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw3,pw26,![pw31,pw32,pw33,pw34]⟩

private def pw35 := cornerPower qLo qHi (25343597/33554432:ℚ) (6409470823949,6409470823971) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (16599443/33554432:ℚ) (3277525698428,3277525698456) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (41765267/33554432:ℚ) (14147348354332,14147348354368) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw0,pw26,![pw35,pw36,pw37,pw36]⟩

private def gap3Cap : ℚ := 4*(pw12.cert.values.hi)

private theorem gap3 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_uniform pw12 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw38 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def gap4Cap : ℚ := 4*(pw38.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw38 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw39 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def pw40 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (by decide +kernel)

private def pw41 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def shift_1010 : Fin 3 → ℚ := ![(6210807/8388608:ℚ), (29207/262144:ℚ), (-3361/524288:ℚ)]

private def mixed_1010 : ℚ := (-376235/4194304:ℚ)

private def form_1010 : CornerBilinear := cornerBilinearOf 2 shift_1010 mixed_1010

private theorem check_1010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010) (cross:=mixed_1010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010) (ps:=profiles) box_1010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt7 pt3 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw39,pw13,pw40,pw41] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_1011 : RayRectangle := box_101.half true true

private def box_10110 : RayRectangle := box_1011.half false false

private def pw42 := cornerPower qLo qHi (11549177/16777216:ℚ) (5533098992947,5533098992972) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (9422343/16777216:ℚ) (4007469564788,4007469564816) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (13616647/16777216:ℚ) (7183293273151,7183293273170) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (1033735/16777216:ℚ) (120698803706,120698803712) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw12,pw26,![pw42,pw43,pw44,pw45]⟩

private def pw46 := cornerPower qLo qHi (27134489/33554432:ℚ) (7142030348284,7142030348303) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (23197159/33554432:ℚ) (5570659202948,5570659202973) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (6419943/33554432:ℚ) (727193958926,727193958941) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw46,pw47,pw47,pw48]⟩

private def pw49 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap5Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw49.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw49 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw50 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw51 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def shift_10110 : Fin 3 → ℚ := ![(1568977/2097152:ℚ), (532063/4194304:ℚ), (-172303/16777216:ℚ)]

private def mixed_10110 : ℚ := (-186947/1048576:ℚ)

private def form_10110 : CornerBilinear := cornerBilinearOf 2 shift_10110 mixed_10110

private theorem check_10110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10110) (cross:=mixed_10110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10110) (ps:=profiles) box_10110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt6 pt9 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw50,pw39,pw50,pw51] (by decide +kernel) (gx:=gap2Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_10111 : RayRectangle := box_1011.half false true

private def pw52 := cornerPower qLo qHi (14661531/16777216:ℚ) (8076354754076,8076354754090) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (10504293/16777216:ℚ) (4760943325231,4760943325258) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (18892901/16777216:ℚ) (12071198434212,12071198434230) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw52,pw53,pw54,pw53]⟩

private def pw55 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap6Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw55.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw55 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw56 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw57 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def pw58 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (by decide +kernel)

private def shift_10111 : Fin 3 → ℚ := ![(6086695/8388608:ℚ), (101499/4194304:ℚ), (8455/8388608:ℚ)]

private def mixed_10111 : ℚ := (28335/1048576:ℚ)

private def form_10111 : CornerBilinear := cornerBilinearOf 2 shift_10111 mixed_10111

private theorem check_10111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10111) (cross:=mixed_10111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10111) (ps:=profiles) box_10111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt10 pt8 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw56,pw57,pw58,pw13] (by decide +kernel) (gx:=gap6Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_1011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011 :=
  adaptiveCornerCheck_split box_1011 false check_10110 check_10111

private theorem check_101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101 :=
  adaptiveCornerCheck_split box_101 true check_1010 check_1011

private theorem check_10 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10 :=
  adaptiveCornerCheck_split box_10 false check_100 check_101

private def box_11 : RayRectangle := box_1.half true true

private def box_110 : RayRectangle := box_11.half false false

private def box_1100 : RayRectangle := box_110.half false false

private def pw59 := cornerPower qLo qHi (13227691/16777216:ℚ) (6860804457751,6860804457771) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (20326741/16777216:ℚ) (13555115696325,13555115696356) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw59,pw60,pw59,pw59]⟩

private def pw61 := cornerPower qLo qHi (10143299/16777216:ℚ) (4504237021562,4504237021589) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (15022525/16777216:ℚ) (8393794195498,8393794195511) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (1754691/16777216:ℚ) (279198937767,279198937776) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw61,pw62,pw63,pw61]⟩

private def pw64 := cornerPower qLo qHi (14188619/16777216:ℚ) (7667376604767,7667376604783) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (19365813/16777216:ℚ) (12553599420015,12553599420037) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (5800011/16777216:ℚ) (1857252443169,1857252443193) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw64,pw65,pw66,pw66]⟩

private def gap7Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw55.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw55 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw67 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (by decide +kernel)

private def pw68 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def shift_1100 : Fin 3 → ℚ := ![(1398309/2097152:ℚ), (367363/4194304:ℚ), (892943/8388608:ℚ)]

private def mixed_1100 : ℚ := (218379/2097152:ℚ)

private def form_1100 : CornerBilinear := cornerBilinearOf 2 shift_1100 mixed_1100

private theorem check_1100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100) (cross:=mixed_1100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100) (ps:=profiles) box_1100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt12 pt13 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw56,pw67,pw50,pw68] (by decide +kernel) (gx:=gap7Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_1101 : RayRectangle := box_110.half false true

private def box_11010 : RayRectangle := box_1101.half true false

private def pw69 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (25011373/33554432:ℚ) (6276813097104,6276813097127) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (33708883/33554432:ℚ) (10073053957328,10073053957332) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (8234157/33554432:ℚ) (1078861371619,1078861371638) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (16622765/33554432:ℚ) (3284827260256,3284827260284) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw12,pw69,![pw70,pw71,pw72,pw73]⟩

private def pw74 := cornerPower qLo qHi (6972013/8388608:ℚ) (7458942320323,7458942320341) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (7708051/8388608:ℚ) (8745004644606,8745004644617) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (1416595/8388608:ℚ) (596629765055,596629765070) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (680557/8388608:ℚ) (186673493105,186673493113) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw3,pw69,![pw74,pw75,pw76,pw77]⟩

private def gap8Cap : ℚ := 4*(pw26.cert.values.hi)

private theorem gap8 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_uniform pw26 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap9Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw55.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw55 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw78 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw79 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def pw80 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def pw81 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def shift_11010 : Fin 3 → ℚ := ![(2179757/8388608:ℚ), (580253/4194304:ℚ), (-268683/16777216:ℚ)]

private def mixed_11010 : ℚ := (277681/524288:ℚ)

private def form_11010 : CornerBilinear := cornerBilinearOf 2 shift_11010 mixed_11010

private theorem check_11010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11010) (cross:=mixed_11010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11010) (ps:=profiles) box_11010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt15 pt6 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw78,pw79,pw80,pw81] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_11011 : RayRectangle := box_1101.half true true

private def box_110110 : RayRectangle := box_11011.half false false

private def pw82 := cornerPower qLo qHi (26294043/33554432:ℚ) (6794606688413,6794606688433) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (32426213/33554432:ℚ) (9472344950494,9472344950500) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (1128219/33554432:ℚ) (46215241340,46215241345) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (9516827/33554432:ℚ) (1357116217651,1357116217672) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw26,pw69,![pw82,pw83,pw84,pw85]⟩

private def pw86 := cornerPower qLo qHi (29696209/33554432:ℚ) (8239853944512,8239853944525) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (37412655/33554432:ℚ) (11882806303653,11882806303670) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (4530385/33554432:ℚ) (418497802772,418497802784) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw26,pw0,![pw86,pw87,pw88,pw88]⟩

private def gap10Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw49.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw49 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap11Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw27.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw89 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw90 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private def shift_110110 : Fin 3 → ℚ := ![(3020537/4194304:ℚ), (755837/4194304:ℚ), (-1891/65536:ℚ)]

private def mixed_110110 : ℚ := (-36301/1048576:ℚ)

private def form_110110 : CornerBilinear := cornerBilinearOf 2 shift_110110 mixed_110110

private theorem check_110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110110) (cross:=mixed_110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110110) (ps:=profiles) box_110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt14 pt17 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw89,pw90,pw51,pw55] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_110111 : RayRectangle := box_11011.half false true

private def pw91 := cornerPower qLo qHi (32339749/33554432:ℚ) (9432343418318,9432343418325) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (34769115/33554432:ℚ) (10579807273452,10579807273459) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (1214683/33554432:ℚ) (51953432979,51953432984) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw91,pw92,pw93,pw93]⟩

private def gap12Cap : ℚ := 4*(pw38.cert.values.hi)

private theorem gap12 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_uniform pw38 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw94 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def pw95 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def pw96 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def shift_110111 : Fin 3 → ℚ := ![(718611/524288:ℚ), (-257393/4194304:ℚ), (2244255/16777216:ℚ)]

private def mixed_110111 : ℚ := (-1049531/1048576:ℚ)

private def form_110111 : CornerBilinear := cornerBilinearOf 2 shift_110111 mixed_110111

private theorem check_110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110111) (cross:=mixed_110111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110111) (ps:=profiles) box_110111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt18 pt16 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw28,pw94,pw95,pw96] (by decide +kernel) (gx:=gap12Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_11011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11011 :=
  adaptiveCornerCheck_split box_11011 false check_110110 check_110111

private theorem check_1101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1101 :=
  adaptiveCornerCheck_split box_1101 true check_11010 check_11011

private theorem check_110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110 :=
  adaptiveCornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half false true

private def box_1110 : RayRectangle := box_111.half false false

private def box_11100 : RayRectangle := box_1110.half true false

private def box_111000 : RayRectangle := box_11100.half false false

private def pw97 := cornerPower qLo qHi (12835521/16777216:ℚ) (6541219554441,6541219554463) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (12330303/16777216:ℚ) (6137865569360,6137865569383) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (8135999/16777216:ℚ) (3175645431718,3175645431746) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (252609/16777216:ℚ) (12935066859,12935066862) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw26,pw12,![pw97,pw98,pw99,pw100]⟩

private def pw101 := cornerPower qLo qHi (29764903/33554432:ℚ) (8270084765341,8270084765354) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (28955353/33554432:ℚ) (7916424455974,7916424455989) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (12178137/33554432:ℚ) (2006081549775,2006081549799) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (3789529/33554432:ℚ) (315340344079,315340344089) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw26,pw69,![pw101,pw102,pw103,pw104]⟩

private def pw105 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def shift_111000 : Fin 3 → ℚ := ![(3756883/4194304:ℚ), (580253/4194304:ℚ), (-268683/16777216:ℚ)]

private def mixed_111000 : ℚ := (-239905/524288:ℚ)

private def form_111000 : CornerBilinear := cornerBilinearOf 2 shift_111000 mixed_111000

private theorem check_111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111000) (cross:=mixed_111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111000) (ps:=profiles) box_111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt16 pt20 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw89,pw105,pw55,pw49] (by decide +kernel) (gx:=gap4Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_111001 : RayRectangle := box_11100.half false true

private def pw106 := cornerPower qLo qHi (7758839/8388608:ℚ) (8836506721370,8836506721381) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (6921225/8388608:ℚ) (7373006953884,7373006953902) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (4824073/8388608:ℚ) (4160748870603,4160748870631) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (2726921/8388608:ℚ) (1684654360137,1684654360160) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw12,pw69,![pw106,pw107,pw108,pw109]⟩

private def pw110 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def shift_111001 : Fin 3 → ℚ := ![(2344869/4194304:ℚ), (-92551/4194304:ℚ), (1143331/16777216:ℚ)]

private def mixed_111001 : ℚ := (96497/524288:ℚ)

private def form_111001 : CornerBilinear := cornerBilinearOf 2 shift_111001 mixed_111001

private theorem check_111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111001) (cross:=mixed_111001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111001) (ps:=profiles) box_111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt21 pt10 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw105,pw56,pw57,pw110] (by decide +kernel) (gx:=gap5Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_11100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11100 :=
  adaptiveCornerCheck_split box_11100 false check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half true true

private def box_111010 : RayRectangle := box_11101.half false false

private def box_1110100 : RayRectangle := box_111010.half false false

private def box_11101000 : RayRectangle := box_1110100.half true false

private def pw111 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (15183205/16777216:ℚ) (8536535844185,8536535844197) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (16274075/16777216:ℚ) (9528863749418,9528863749424) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (1594011/16777216:ℚ) (239776176478,239776176487) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (503141/16777216:ℚ) (38552652663,38552652667) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw3,pw111,![pw112,pw113,pw114,pw115]⟩

private def pw116 := cornerPower qLo qHi (28938375/33554432:ℚ) (7909068633554,7909068633569) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (29781881/33554432:ℚ) (8277562730764,8277562730777) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (8810361/33554432:ℚ) (1200945281695,1200945281715) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (421753/33554432:ℚ) (9715718258,9715718261) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw38,pw69,![pw116,pw117,pw118,pw119]⟩

private def pw120 := cornerPower qLo qHi (30853719/33554432:ℚ) (8754678607914,8754678607925) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (32060841/33554432:ℚ) (9303736379541,9303736379549) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (6895017/33554432:ℚ) (814311761950,814311761967) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (2700713/33554432:ℚ) (184340506131,184340506139) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw38,pw111,![pw120,pw121,pw122,pw123]⟩

private def pw124 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def gap13Cap : ℚ := 4*(pw124.cert.values.hi)

private theorem gap13 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_uniform pw124 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap14Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw27.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw125 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw126 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def shift_11101000 : Fin 3 → ℚ := ![(-2331255/2097152:ℚ), (-190603/1048576:ℚ), (234957/1048576:ℚ)]

private def mixed_11101000 : ℚ := (281507/131072:ℚ)

private def form_11101000 : CornerBilinear := cornerBilinearOf 2 shift_11101000 mixed_11101000

private theorem check_11101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101000) (cross:=mixed_11101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101000) (ps:=profiles) box_11101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt23 pt24 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw105,pw125,pw80,pw126] (by decide +kernel) (gx:=gap13Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_11101001 : RayRectangle := box_1110100.half true true

private def box_111010010 : RayRectangle := box_11101001.half false false

private def pw127 := cornerPower qLo qHi (3831591/4194304:ℚ) (8664459343181,8664459343193) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (4032729/4194304:ℚ) (9396349599685,9396349599692) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (624857/4194304:ℚ) (489133459472,489133459485) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (100569/4194304:ℚ) (27042725275,27042725279) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw124,pw111,![pw127,pw128,pw129,pw130]⟩

private def pw131 := cornerPower qLo qHi (32864319/33554432:ℚ) (9675987766685,9675987766690) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (34244545/33554432:ℚ) (10327934134462,10327934134467) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (2787265/33554432:ℚ) (193791393981,193791393989) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw124,pw0,![pw131,pw132,pw133,pw133]⟩

private def pw134 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def gap15Cap : ℚ := 4*(pw134.cert.values.hi)

private theorem gap15 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_uniform pw134 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap16Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw56.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw56 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw135 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def shift_111010010 : Fin 3 → ℚ := ![(1215011/524288:ℚ), (123813/2097152:ℚ), (224179/16777216:ℚ)]

private def mixed_111010010 : ℚ := (-59563/32768:ℚ)

private def form_111010010 : CornerBilinear := cornerBilinearOf 2 shift_111010010 mixed_111010010

private theorem check_111010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010010) (cross:=mixed_111010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010010) (ps:=profiles) box_111010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt19 pt26 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw68,pw135,pw126] (by decide +kernel) (gx:=gap15Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_111010011 : RayRectangle := box_11101001.half false true

private def pw136 := cornerPower qLo qHi (33294557/33554432:ℚ) (9877524943268,9877524943272) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (33814307/33554432:ℚ) (10123031188253,10123031188257) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (4454179/33554432:ℚ) (407395341565,407395341577) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw38,pw0,![pw136,pw137,pw138,pw138]⟩

private def pw139 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap17Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw139.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw139 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw140 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def shift_111010011 : Fin 3 → ℚ := ![(1226157/524288:ℚ), (14351/262144:ℚ), (201887/16777216:ℚ)]

private def mixed_111010011 : ℚ := (-229247/131072:ℚ)

private def form_111010011 : CornerBilinear := cornerBilinearOf 2 shift_111010011 mixed_111010011

private theorem check_111010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010011) (cross:=mixed_111010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010011) (ps:=profiles) box_111010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt27 pt25 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw79,pw140,pw135] (by decide +kernel) (gx:=gap17Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_11101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11101001 :=
  adaptiveCornerCheck_split box_11101001 false check_111010010 check_111010011

private theorem check_1110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110100 :=
  adaptiveCornerCheck_split box_1110100 true check_11101000 check_11101001

private def box_1110101 : RayRectangle := box_111010.half false true

private def pw141 := cornerPower qLo qHi (16768093/16777216:ℚ) (9991382769932,9991382769935) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (16786339/16777216:ℚ) (10008619971529,10008619971532) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (4203427/16777216:ℚ) (1114944036523,1114944036542) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw26,pw0,![pw141,pw142,pw143,pw143]⟩

private def pw144 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap18Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw144.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw144 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1110101 : Fin 3 → ℚ := ![(-484073/2097152:ℚ), (-746777/4194304:ℚ), (872153/4194304:ℚ)]

private def mixed_1110101 : ℚ := (584899/524288:ℚ)

private def form_1110101 : CornerBilinear := cornerBilinearOf 2 shift_1110101 mixed_1110101

private theorem check_1110101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110101) (cross:=mixed_1110101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110101) (ps:=profiles) box_1110101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt28 pt21 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw79,pw51,pw80] (by decide +kernel) (gx:=gap18Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_111010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111010 :=
  adaptiveCornerCheck_split box_111010 false check_1110100 check_1110101

private def box_111011 : RayRectangle := box_11101.half false true

private def box_1110110 : RayRectangle := box_111011.half true false

private def pw145 := cornerPower qLo qHi (31643945/33554432:ℚ) (9112719676416,9112719676425) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (31270615/33554432:ℚ) (8942908754735,8942908754745) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (10299095/33554432:ℚ) (1538126922142,1538126922164) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (6104791/33554432:ℚ) (671432552105,671432552120) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw26,pw111,![pw145,pw146,pw147,pw148]⟩

private def pw149 := cornerPower qLo qHi (32945877/33554432:ℚ) (9714074281827,9714074281832) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (29968683/33554432:ℚ) (8360004287228,8360004287241) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (17385771/33554432:ℚ) (3526992600436,3526992600464) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (13191467/33554432:ℚ) (2277016524309,2277016524335) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw12,pw111,![pw149,pw150,pw151,pw152]⟩

private def pw153 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def pw154 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def shift_1110110 : Fin 3 → ℚ := ![(3112725/4194304:ℚ), (249589/2097152:ℚ), (-39491/1048576:ℚ)]

private def mixed_1110110 : ℚ := (-31479/524288:ℚ)

private def form_1110110 : CornerBilinear := cornerBilinearOf 2 shift_1110110 mixed_1110110

private theorem check_1110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110110) (cross:=mixed_1110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110110) (ps:=profiles) box_1110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt30 pt22 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw105,pw153,pw154] (by decide +kernel) (gx:=gap5Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_1110111 : RayRectangle := box_111011.half true true

private def box_11101110 : RayRectangle := box_1110111.half true false

private def pw155 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (32714245/33554432:ℚ) (9606049587624,9606049587629) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (32297467/33554432:ℚ) (9412804913006,9412804913013) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (9228795/33554432:ℚ) (1292594392739,1292594392760) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (7131643/33554432:ℚ) (859047444484,859047444501) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw26,pw155,![pw156,pw157,pw158,pw159]⟩

private def pw160 := cornerPower qLo qHi (33311235/33554432:ℚ) (9885368291094,9885368291098) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (31700477/33554432:ℚ) (9138536187093,9138536187102) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (17020413/33554432:ℚ) (3410241026890,3410241026918) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (14923261/33554432:ℚ) (2768685566542,2768685566568) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw12,pw155,![pw160,pw161,pw162,pw163]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw56.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw56 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw164 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def shift_11101110 : Fin 3 → ℚ := ![(-436051/262144:ℚ), (-363333/524288:ℚ), (11288591/16777216:ℚ)]

private def mixed_11101110 : ℚ := (352471/131072:ℚ)

private def form_11101110 : CornerBilinear := cornerBilinearOf 2 shift_11101110 mixed_11101110

private theorem check_11101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101110) (cross:=mixed_11101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101110) (ps:=profiles) box_11101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt32 pt31 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw28,pw41,pw164] (by decide +kernel) (gx:=gap5Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_11101111 : RayRectangle := box_1110111.half true true

private def box_111011110 : RayRectangle := box_11101111.half false false

private def pw165 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (33262751/33554432:ℚ) (9862573553493,9862573553497) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (31748961/33554432:ℚ) (9160698876617,9160698876625) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (12874593/33554432:ℚ) (2190935707450,2190935707476) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (10777441/33554432:ℚ) (1652883443143,1652883443167) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw165,pw155,![pw166,pw167,pw168,pw169]⟩

private def pw170 := cornerPower qLo qHi (16769121/16777216:ℚ) (9992353641575,9992353641578) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (16785311/16777216:ℚ) (10007648516866,10007648516869) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (6299551/16777216:ℚ) (2117096370353,2117096370378) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw165,pw0,![pw170,pw171,pw172,pw172]⟩

private def gap20Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw49.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw49 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap21Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (1:ℚ) pw105.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw105 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111011110 : Fin 3 → ℚ := ![(-831013/262144:ℚ), (-866265/1048576:ℚ), (6941299/8388608:ℚ)]

private def mixed_111011110 : ℚ := (273225/65536:ℚ)

private def form_111011110 : CornerBilinear := cornerBilinearOf 2 shift_111011110 mixed_111011110

private theorem check_111011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111011110) (cross:=mixed_111011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111011110) (ps:=profiles) box_111011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt29 pt34 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw79,pw154,pw154] (by decide +kernel) (gx:=gap20Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_111011111 : RayRectangle := box_11101111.half false true

private def pw173 := cornerPower qLo qHi (33540747/33554432:ℚ) (9993536584281,9993536584284) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (33568117/33554432:ℚ) (10006464957902,10006464957905) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (16790901/33554432:ℚ) (3337643819241,3337643819269) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw173,pw174,pw175,pw175]⟩

private def gap22Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw51.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw51 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111011111 : Fin 3 → ℚ := ![(1358983/2097152:ℚ), (158787/262144:ℚ), (-10138663/16777216:ℚ)]

private def mixed_111011111 : ℚ := (45979/131072:ℚ)

private def form_111011111 : CornerBilinear := cornerBilinearOf 2 shift_111011111 mixed_111011111

private theorem check_111011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111011111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111011111) (cross:=mixed_111011111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111011111) (ps:=profiles) box_111011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt35 pt33 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw79,pw41,pw41] (by decide +kernel) (gx:=gap22Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_11101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11101111 :=
  adaptiveCornerCheck_split box_11101111 false check_111011110 check_111011111

private theorem check_1110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110111 :=
  adaptiveCornerCheck_split box_1110111 true check_11101110 check_11101111

private theorem check_111011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111011 :=
  adaptiveCornerCheck_split box_111011 true check_1110110 check_1110111

private theorem check_11101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11101 :=
  adaptiveCornerCheck_split box_11101 false check_111010 check_111011

private theorem check_1110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110 :=
  adaptiveCornerCheck_split box_1110 true check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def pw176 := cornerPower qLo qHi (32671449/33554432:ℚ) (9586139926762,9586139926768) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (26048807/33554432:ℚ) (6694440232026,6694440232047) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (34437415/33554432:ℚ) (10420280540557,10420280540563) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw0,pw69,![pw176,pw177,pw178,pw177]⟩

private def shift_11110 : Fin 3 → ℚ := ![(5095075/8388608:ℚ), (-259043/4194304:ℚ), (368997/8388608:ℚ)]

private def mixed_11110 : ℚ := (17265/65536:ℚ)

private def form_11110 : CornerBilinear := cornerBilinearOf 2 shift_11110 mixed_11110

private theorem check_11110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11110) (cross:=mixed_11110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11110) (ps:=profiles) box_11110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt22 pt11 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw78,pw90,pw39] (by decide +kernel) (gx:=gap6Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half true false

private def box_1111100 : RayRectangle := box_111110.half false false

private def pw179 := cornerPower qLo qHi (32270761/33554432:ℚ) (9400471781176,9400471781182) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (26449495/33554432:ℚ) (6858384845558,6858384845578) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (18060887/33554432:ℚ) (3746519040187,3746519040215) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw69,pw69,![pw179,pw180,pw180,pw181]⟩

private def pw182 := cornerPower qLo qHi (8268863/8388608:ℚ) (9774697582103,9774697582107) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (7459777/8388608:ℚ) (8302786749126,8302786749139) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (6411201/8388608:ℚ) (6530626161491,6530626161513) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (5362625/8388608:ℚ) (4920644828001,4920644828028) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw69,pw111,![pw182,pw183,pw184,pw185]⟩

private def shift_1111100 : Fin 3 → ℚ := ![(-3676081/4194304:ℚ), (-2025029/2097152:ℚ), (3236439/4194304:ℚ)]

private def mixed_1111100 : ℚ := (552915/262144:ℚ)

private def form_1111100 : CornerBilinear := cornerBilinearOf 2 shift_1111100 mixed_1111100

private theorem check_1111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111100) (cross:=mixed_1111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111100) (ps:=profiles) box_1111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt31 pt38 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw89,pw50,pw13] (by decide +kernel) (gx:=gap9Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_1111101 : RayRectangle := box_111110.half false true

private def pw186 := cornerPower qLo qHi (33094469/33554432:ℚ) (9783606635478,9783606635482) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (29820091/33554432:ℚ) (8294401459329,8294401459342) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (34014395/33554432:ℚ) (10218135560567,10218135560572) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw0,pw111,![pw186,pw187,pw188,pw187]⟩

private def shift_1111101 : Fin 3 → ℚ := ![(751795/2097152:ℚ), (18431/262144:ℚ), (-2593257/16777216:ℚ)]

private def mixed_1111101 : ℚ := (381671/524288:ℚ)

private def form_1111101 : CornerBilinear := cornerBilinearOf 2 shift_1111101 mixed_1111101

private theorem check_1111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111101) (cross:=mixed_1111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111101) (ps:=profiles) box_1111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt39 pt37 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw89,pw79,pw89] (by decide +kernel) (gx:=gap11Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111110 :=
  adaptiveCornerCheck_split box_111110 false check_1111100 check_1111101

private def box_111111 : RayRectangle := box_11111.half true true

private def box_1111110 : RayRectangle := box_111111.half false false

private def pw189 := cornerPower qLo qHi (4261069/4194304:ℚ) (10253466632377,10253466632382) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (4127539/4194304:ℚ) (9748882623383,9748882623388) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (3078963/4194304:ℚ) (6126468016986,6126468017009) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw69,pw0,![pw189,pw190,pw191,pw191]⟩

private def shift_1111110 : Fin 3 → ℚ := ![(6992339/4194304:ℚ), (1169371/1048576:ℚ), (-17600641/16777216:ℚ)]

private def mixed_1111110 : ℚ := (-209115/262144:ℚ)

private def form_1111110 : CornerBilinear := cornerBilinearOf 2 shift_1111110 mixed_1111110

private theorem check_1111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111110) (cross:=mixed_1111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111110) (ps:=profiles) box_1111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt36 pt39 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw79,pw39,pw27] (by decide +kernel) (gx:=gap9Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_1111111 : RayRectangle := box_111111.half false true

private def pw192 := cornerPower qLo qHi (4364535/4194304:ℚ) (10650870454121,10650870454129) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (4024073/4194304:ℚ) (9364403079861,9364403079868) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw192,pw193,pw193,pw193]⟩

private def shift_1111111 : Fin 3 → ℚ := ![(1229533/524288:ℚ), (3510185/2097152:ℚ), (-408319/262144:ℚ)]

private def mixed_1111111 : ℚ := (-808711/524288:ℚ)

private def form_1111111 : CornerBilinear := cornerBilinearOf 2 shift_1111111 mixed_1111111

private theorem check_1111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111111) (cross:=mixed_1111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111111) (ps:=profiles) box_1111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt41 pt40 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw125,pw79,pw28] (by decide +kernel) (gx:=gap11Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111111 :=
  adaptiveCornerCheck_split box_111111 false check_1111110 check_1111111

private theorem check_11111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11111 :=
  adaptiveCornerCheck_split box_11111 true check_111110 check_111111

private theorem check_1111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1111 :=
  adaptiveCornerCheck_split box_1111 true check_11110 check_11111

private theorem check_111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111 :=
  adaptiveCornerCheck_split box_111 false check_1110 check_1111

private theorem check_11 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11 :=
  adaptiveCornerCheck_split box_11 false check_110 check_111

private theorem check_1 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_split box_1 true check_10 check_11

private theorem check_root : AdaptiveCornerCheck 2 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root true check_0 check_1

def weights : Fin 4 → Fin 4 → ℚ := ![![(47/100:ℚ), (671/1600:ℚ), (33/400:ℚ), (9/320:ℚ)], ![(47/100:ℚ), (671/1600:ℚ), (161/1600:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (7/16:ℚ), (33/400:ℚ), (1/100:ℚ)], ![(781/1600:ℚ), (671/1600:ℚ), (33/400:ℚ), (1/100:ℚ)]]

def coeffs : Fin 4 → Fin 3 → ℚ := ![![(54877007/500000000:ℚ), (436074371/1000000000:ℚ), (90834323/200000000:ℚ)], ![(109956807/1000000000:ℚ), (84169423/200000000:ℚ), (234598039/500000000:ℚ)], ![(9198907/100000000:ℚ), (219514951/500000000:ℚ), (117245257/250000000:ℚ)], ![(46012109/500000000:ℚ), (5312201/12500000:ℚ), (241499851/500000000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 4, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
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


end HlawkaSeamThinStrip111111Chart2
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaSeamThinStrip111100Chart2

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

private def box_0 : RayRectangle := box_root.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (87871/16777216:ℚ) (2426049861,2426049864) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (33466561/16777216:ℚ) (29875576322498,29875576322721) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw1,pw2]⟩

private def pw3 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (1306059/4194304:ℚ) (1573635281252,1573635281275) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (2888245/4194304:ℚ) (5535987041852,5535987041877) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (5500363/4194304:ℚ) (15367383493759,15367383493806) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw4,pw6]⟩

private def pw7 := cornerPower qLo qHi (1056301/16777216:ℚ) (124901452579,124901452586) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (32498131/16777216:ℚ) (28516993567085,28516993567289) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw7,pw7,pw8,pw7]⟩

private def pw9 := cornerPower qLo qHi (21756099/33554432:ℚ) (5032217513026,5032217513052) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (11798333/33554432:ℚ) (1907827803204,1907827803228) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (45352765/33554432:ℚ) (16121241718285,16121241718340) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw9,pw10,pw11,pw10]⟩

private def gap0Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw12 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def gap1Cap : ℚ := 4*(pw12.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw12 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw13 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def pw14 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def pw15 := cornerPower (2-qHi) (2-qLo) (16/31:ℚ) (7599480737076,7599480737133) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def shift_0 : Fin 3 → ℚ := ![(22246805/33554432:ℚ), (3286721/33554432:ℚ), (1349861/33554432:ℚ)]

private def mixed_0 : ℚ := (-9019283/33554432:ℚ)

private def form_0 : CornerBilinear := cornerBilinearOf 2 shift_0 mixed_0

private theorem check_0 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0) (cross:=mixed_0)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0) (ps:=profiles) box_0 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw13,pw14,pw15,pw16] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_1 : RayRectangle := box_root.half true true

private def box_10 : RayRectangle := box_1.half true false

private def box_100 : RayRectangle := box_10.half false false

private def pw17 := cornerPower qLo qHi (256193/524288:ℚ) (3214196685492,3214196685520) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (530239/524288:ℚ) (10180499573409,10180499573413) (by decide +kernel)

private def pw19 := cornerPower qLo qHi (518337/524288:ℚ) (9820694936674,9820694936678) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw17,pw18,pw17,pw19]⟩

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw12,pw12,pw12,pw12]⟩

private def pw20 := cornerPower qLo qHi (11929061/16777216:ℚ) (5824322846246,5824322846270) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (13236763/16777216:ℚ) (6868263793116,6868263793136) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (4848155/16777216:ℚ) (1397905871025,1397905871047) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (3540453/16777216:ℚ) (849381021161,849381021178) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw12,![pw20,pw21,pw22,pw23]⟩

private def pw24 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def gap2Cap : ℚ := 4*(pw24.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw24 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw25 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def pw26 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def pw27 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (by decide +kernel)

private def shift_100 : Fin 3 → ℚ := ![(1306059/2097152:ℚ), (653851/4194304:ℚ), (0:ℚ)]

private def mixed_100 : ℚ := (-566513/4194304:ℚ)

private def form_100 : CornerBilinear := cornerBilinearOf 2 shift_100 mixed_100

private theorem check_100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100) (cross:=mixed_100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100) (ps:=profiles) box_100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw14,pw25,pw26,pw27] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_101 : RayRectangle := box_10.half false true

private def box_1010 : RayRectangle := box_101.half true false

private def pw28 := cornerPower qLo qHi (5088363/8388608:ℚ) (4527786246082,4527786246109) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (5397397/8388608:ℚ) (4971310682503,4971310682529) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (3300245/8388608:ℚ) (2279619686086,2279619686112) (by decide +kernel)

private def pw31 := cornerPower qLo qHi (2991211/8388608:ℚ) (1950679297767,1950679297792) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw3,pw24,![pw28,pw29,pw30,pw31]⟩

private def pw32 := cornerPower qLo qHi (25758281/33554432:ℚ) (6576487174231,6576487174252) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (16184759/33554432:ℚ) (3148702878755,3148702878782) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (41350583/33554432:ℚ) (13925359445600,13925359445634) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw0,pw24,![pw32,pw33,pw34,pw33]⟩

private def gap3Cap : ℚ := 4*(pw12.cert.values.hi)

private theorem gap3 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_uniform pw12 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw35 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def gap4Cap : ℚ := 4*(pw35.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw35 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw36 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def pw37 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (by decide +kernel)

private def shift_1010 : Fin 3 → ℚ := ![(11798333/16777216:ℚ), (154517/1048576:ℚ), (0:ℚ)]

private def mixed_1010 : ℚ := (-212973/2097152:ℚ)

private def form_1010 : CornerBilinear := cornerBilinearOf 2 shift_1010 mixed_1010

private theorem check_1010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010) (cross:=mixed_1010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010) (ps:=profiles) box_1010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt7 pt3 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw36,pw13,pw37,pw26] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_1011 : RayRectangle := box_101.half true true

private def box_10110 : RayRectangle := box_1011.half false false

private def pw38 := cornerPower qLo qHi (11668517/16777216:ℚ) (5623992139700,5623992139725) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (9303003/16777216:ℚ) (3927319903570,3927319903598) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (13497307/16777216:ℚ) (7083765934092,7083765934112) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (914395/16777216:ℚ) (99371876070,99371876076) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw12,pw24,![pw38,pw39,pw40,pw41]⟩

private def pw42 := cornerPower qLo qHi (13547433/16777216:ℚ) (7125507655488,7125507655508) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (11618391/16777216:ℚ) (5585748013274,5585748013299) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (3229783/16777216:ℚ) (734320323411,734320323427) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw42,pw43,pw43,pw44]⟩

private def pw45 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap5Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw45.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw46 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw47 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def shift_10110 : Fin 3 → ℚ := ![(1414547/2097152:ℚ), (344817/2097152:ℚ), (-35783/8388608:ℚ)]

private def mixed_10110 : ℚ := (-126581/1048576:ℚ)

private def form_10110 : CornerBilinear := cornerBilinearOf 2 shift_10110 mixed_10110

private theorem check_10110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10110) (cross:=mixed_10110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10110) (ps:=profiles) box_10110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt6 pt9 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw46,pw46,pw47] (by decide +kernel) (gx:=gap2Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_10111 : RayRectangle := box_1011.half false true

private def pw48 := cornerPower qLo qHi (7403705/8388608:ℚ) (8204089226904,8204089226918) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (5179207/8388608:ℚ) (4656575435622,4656575435649) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (9373511/8388608:ℚ) (11923804179207,11923804179224) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw48,pw49,pw50,pw49]⟩

private def gap6Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw26.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw26 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw51 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw52 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (by decide +kernel)

private def pw53 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def shift_10111 : Fin 3 → ℚ := ![(1516517/2097152:ℚ), (535179/4194304:ℚ), (-239723/8388608:ℚ)]

private def mixed_10111 : ℚ := (-98707/2097152:ℚ)

private def form_10111 : CornerBilinear := cornerBilinearOf 2 shift_10111 mixed_10111

private theorem check_10111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10111) (cross:=mixed_10111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10111) (ps:=profiles) box_10111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt10 pt8 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw51,pw14,pw52,pw53] (by decide +kernel) (gx:=gap6Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_1011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011 :=
  adaptiveCornerCheck_split box_1011 false check_10110 check_10111

private theorem check_101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101 :=
  adaptiveCornerCheck_split box_101 true check_1010 check_1011

private theorem check_10 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10 :=
  adaptiveCornerCheck_split box_10 false check_100 check_101

private def box_11 : RayRectangle := box_1.half true true

private def box_110 : RayRectangle := box_11.half false false

private def box_1100 : RayRectangle := box_110.half false false

private def pw54 := cornerPower qLo qHi (11251265/16777216:ℚ) (5308595289695,5308595289721) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (22303167/16777216:ℚ) (15702734519069,15702734519120) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw54,pw55,pw54,pw54]⟩

private def pw56 := cornerPower qLo qHi (9466859/16777216:ℚ) (4037519653953,4037519653980) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (15698965/16777216:ℚ) (9000686089657,9000686089666) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (1078251/16777216:ℚ) (129040090031,129040090037) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw56,pw57,pw58,pw56]⟩

private def pw59 := cornerPower qLo qHi (6326843/8388608:ℚ) (6394956404426,6394956404448) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (10450373/8388608:ℚ) (14166801834960,14166801834996) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (2132539/8388608:ℚ) (1140973425486,1140973425505) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw59,pw60,pw61,pw61]⟩

private def gap7Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw26.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw26 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw62 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def pw63 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def pw64 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def shift_1100 : Fin 3 → ℚ := ![(3059359/4194304:ℚ), (873739/4194304:ℚ), (973631/8388608:ℚ)]

private def mixed_1100 : ℚ := (-66869/1048576:ℚ)

private def form_1100 : CornerBilinear := cornerBilinearOf 2 shift_1100 mixed_1100

private theorem check_1100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100) (cross:=mixed_1100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100) (ps:=profiles) box_1100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt12 pt13 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw36,pw62,pw63,pw64] (by decide +kernel) (gx:=gap7Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_1101 : RayRectangle := box_110.half false true

private def pw65 := cornerPower qLo qHi (30938485/33554432:ℚ) (8792831026396,8792831026406) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (36170379/33554432:ℚ) (11263537216802,11263537216814) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (2615947/33554432:ℚ) (175254769787,175254769794) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw65,pw66,pw67,pw67]⟩

private def gap8Cap : ℚ := 4*(pw24.cert.values.hi)

private theorem gap8 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_uniform pw24 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw68 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw69 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def pw70 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def shift_1101 : Fin 3 → ℚ := ![(4170913/8388608:ℚ), (1308245/8388608:ℚ), (-543/16777216:ℚ)]

private def mixed_1101 : ℚ := (-706709/4194304:ℚ)

private def form_1101 : CornerBilinear := cornerBilinearOf 2 shift_1101 mixed_1101

private theorem check_1101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1101) (cross:=mixed_1101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1101) (ps:=profiles) box_1101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt14 pt6 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw52,pw69,pw70] (by decide +kernel) (gx:=gap8Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110 :=
  adaptiveCornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half false true

private def box_1110 : RayRectangle := box_111.half false false

private def box_11100 : RayRectangle := box_1110.half false false

private def box_111000 : RayRectangle := box_11100.half true false

private def pw71 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (27324513/33554432:ℚ) (7221465964892,7221465964910) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (31395743/33554432:ℚ) (8999692439455,8999692439464) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (6229919/33554432:ℚ) (693375429608,693375429623) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (2158689/33554432:ℚ) (129247567694,129247567701) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw3,pw71,![pw72,pw73,pw74,pw75]⟩

private def pw76 := cornerPower qLo qHi (12733063/16777216:ℚ) (6458654963481,6458654963503) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (12432761/16777216:ℚ) (6218898490034,6218898490057) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (8238457/16777216:ℚ) (3239263415979,3239263416007) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (150151/16777216:ℚ) (5671435710,5671435713) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw24,pw12,![pw76,pw77,pw78,pw79]⟩

private def pw80 := cornerPower qLo qHi (29407467/33554432:ℚ) (8113232007217,8113232007232) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (29312789/33554432:ℚ) (8071870627712,8071870627727) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (12535573/33554432:ℚ) (2100201664618,2100201664643) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (4146965/33554432:ℚ) (363766840734,363766840745) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw24,pw71,![pw80,pw81,pw82,pw83]⟩

private def gap9Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw26.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw26 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw84 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def shift_111000 : Fin 3 → ℚ := ![(442025/524288:ℚ), (727913/4194304:ℚ), (-37031/4194304:ℚ)]

private def mixed_111000 : ℚ := (-237475/524288:ℚ)

private def form_111000 : CornerBilinear := cornerBilinearOf 2 shift_111000 mixed_111000

private theorem check_111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111000) (cross:=mixed_111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111000) (ps:=profiles) box_111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt16 pt17 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw51,pw68,pw26,pw84] (by decide +kernel) (gx:=gap4Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_111001 : RayRectangle := box_11100.half true true

private def box_1110010 : RayRectangle := box_111001.half false false

private def pw85 := cornerPower qLo qHi (28510201/33554432:ℚ) (7724395769396,7724395769412) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (30210055/33554432:ℚ) (8466975137214,8466975137227) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (9238535/33554432:ℚ) (1294757256857,1294757256878) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (849927/33554432:ℚ) (29499602328,29499602332) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw35,pw71,![pw85,pw86,pw87,pw88]⟩

private def pw89 := cornerPower qLo qHi (32038011/33554432:ℚ) (9293238129325,9293238129332) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (35070853/33554432:ℚ) (10725699702158,10725699702166) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (5710725/33554432:ℚ) (604047217043,604047217058) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw35,pw0,![pw89,pw90,pw91,pw91]⟩

private def pw92 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def gap10Cap : ℚ := 4*(pw92.cert.values.hi)

private theorem gap10 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_uniform pw92 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw93 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap11Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw93.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw93 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw94 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw95 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def pw96 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def pw97 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def shift_1110010 : Fin 3 → ℚ := ![(326489/1048576:ℚ), (145083/1048576:ℚ), (294619/16777216:ℚ)]

private def mixed_1110010 : ℚ := (43081/262144:ℚ)

private def form_1110010 : CornerBilinear := cornerBilinearOf 2 shift_1110010 mixed_1110010

private theorem check_1110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110010) (cross:=mixed_1110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110010) (ps:=profiles) box_1110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt15 pt19 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw94,pw95,pw96,pw97] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_1110011 : RayRectangle := box_111001.half false true

private def pw98 := cornerPower qLo qHi (8237929/8388608:ℚ) (9716803135983,9716803135988) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (8539287/8388608:ℚ) (10286188298762,10286188298767) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (2247831/8388608:ℚ) (1240276029087,1240276029108) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw24,pw0,![pw98,pw99,pw100,pw100]⟩

private def pw101 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap12Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw101.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw101 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw102 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def shift_1110011 : Fin 3 → ℚ := ![(1249203/2097152:ℚ), (682933/4194304:ℚ), (-150803/8388608:ℚ)]

private def mixed_1110011 : ℚ := (-16439/524288:ℚ)

private def form_1110011 : CornerBilinear := cornerBilinearOf 2 shift_1110011 mixed_1110011

private theorem check_1110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110011) (cross:=mixed_1110011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110011) (ps:=profiles) box_1110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt20 pt18 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw64,pw102,pw47,pw96] (by decide +kernel) (gx:=gap12Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111001 :=
  adaptiveCornerCheck_split box_111001 false check_1110010 check_1110011

private theorem check_11100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11100 :=
  adaptiveCornerCheck_split box_11100 true check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half false true

private def box_111010 : RayRectangle := box_11101.half true false

private def pw103 := cornerPower qLo qHi (30853139/33554432:ℚ) (8754417766056,8754417766067) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (27867117/33554432:ℚ) (7450069623297,7450069623315) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (19478509/33554432:ℚ) (4223194465357,4223194465385) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (11089901/33554432:ℚ) (1729477068496,1729477068519) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw12,pw71,![pw103,pw104,pw105,pw106]⟩

private def pw107 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw108 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def shift_111010 : Fin 3 → ℚ := ![(549857/1048576:ℚ), (69895/4194304:ℚ), (148581/2097152:ℚ)]

private def mixed_111010 : ℚ := (45767/262144:ℚ)

private def form_111010 : CornerBilinear := cornerBilinearOf 2 shift_111010 mixed_111010

private theorem check_111010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010) (cross:=mixed_111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010) (ps:=profiles) box_111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt18 pt10 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw107,pw14,pw108] (by decide +kernel) (gx:=gap5Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_111011 : RayRectangle := box_11101.half true true

private def box_1110110 : RayRectangle := box_111011.half true false

private def pw109 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (7800897/8388608:ℚ) (8912546171630,8912546171640) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (7927743/8388608:ℚ) (9143331912656,9143331912664) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (2684863/8388608:ℚ) (1643658679658,1643658679681) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (1636287/8388608:ℚ) (749799941176,749799941192) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw24,pw109,![pw110,pw111,pw112,pw113]⟩

private def pw114 := cornerPower qLo qHi (32158829/33554432:ℚ) (9348845281524,9348845281531) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (30755731/33554432:ℚ) (8710651435287,8710651435298) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (18172819/33554432:ℚ) (3783386902902,3783386902930) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (13978515/33554432:ℚ) (2496068075533,2496068075560) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw12,pw109,![pw114,pw115,pw116,pw117]⟩

private def gap13Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw93.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw93 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw118 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def shift_1110110 : Fin 3 → ℚ := ![(-96977/2097152:ℚ), (-23675/262144:ℚ), (2534733/16777216:ℚ)]

private def mixed_1110110 : ℚ := (490431/524288:ℚ)

private def form_1110110 : CornerBilinear := cornerBilinearOf 2 shift_1110110 mixed_1110110

private theorem check_1110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110110) (cross:=mixed_1110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110110) (ps:=profiles) box_1110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt23 pt22 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw94,pw94,pw70,pw118] (by decide +kernel) (gx:=gap5Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_1110111 : RayRectangle := box_111011.half true true

private def pw119 := cornerPower qLo qHi (16732163/16777216:ℚ) (9957471364753,9957471364757) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (16822269/16777216:ℚ) (10042595493463,10042595493466) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (8433661/16777216:ℚ) (3361752590256,3361752590284) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw119,pw120,pw121,pw121]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw107.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw107 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw122 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def pw123 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def shift_1110111 : Fin 3 → ℚ := ![(70323/2097152:ℚ), (-93607/2097152:ℚ), (932091/8388608:ℚ)]

private def mixed_1110111 : ℚ := (442631/524288:ℚ)

private def form_1110111 : CornerBilinear := cornerBilinearOf 2 shift_1110111 mixed_1110111

private theorem check_1110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110111) (cross:=mixed_1110111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110111) (ps:=profiles) box_1110111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt21 pt24 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw64,pw25,pw122,pw123] (by decide +kernel) (gx:=gap5Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_111011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111011 :=
  adaptiveCornerCheck_split box_111011 true check_1110110 check_1110111

private theorem check_11101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11101 :=
  adaptiveCornerCheck_split box_11101 true check_111010 check_111011

private theorem check_1110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110 :=
  adaptiveCornerCheck_split box_1110 false check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def pw124 := cornerPower qLo qHi (32674895/33554432:ℚ) (9587742518981,9587742518987) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (26045361/33554432:ℚ) (6693036630310,6693036630331) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (34433969/33554432:ℚ) (10418627930388,10418627930394) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw0,pw71,![pw124,pw125,pw126,pw125]⟩

private def pw127 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw128 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def shift_11110 : Fin 3 → ℚ := ![(2236129/4194304:ℚ), (-262167/4194304:ℚ), (557623/8388608:ℚ)]

private def mixed_11110 : ℚ := (349099/1048576:ℚ)

private def form_11110 : CornerBilinear := cornerBilinearOf 2 shift_11110 mixed_11110

private theorem check_11110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11110) (cross:=mixed_11110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11110) (ps:=profiles) box_11110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt22 pt11 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw64,pw127,pw128,pw36] (by decide +kernel) (gx:=gap6Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half false false

private def box_1111100 : RayRectangle := box_111110.half true false

private def pw129 := cornerPower qLo qHi (31917707/33554432:ℚ) (9237989298541,9237989298549) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (26802549/33554432:ℚ) (7004049345196,7004049345215) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (18413941/33554432:ℚ) (3863258676985,3863258677012) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw71,pw71,![pw129,pw130,pw130,pw131]⟩

private def pw132 := cornerPower qLo qHi (16357617/16777216:ℚ) (9606509872860,9606509872866) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (15099663/16777216:ℚ) (8462209621686,8462209621698) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (13002511/16777216:ℚ) (6676614098179,6676614098200) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (10905359/16777216:ℚ) (5052255762534,5052255762560) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw71,pw109,![pw132,pw133,pw134,pw135]⟩

private def shift_1111100 : Fin 3 → ℚ := ![(40379/2097152:ℚ), (-7027/65536:ℚ), (1985309/16777216:ℚ)]

private def mixed_1111100 : ℚ := (508163/524288:ℚ)

private def form_1111100 : CornerBilinear := cornerBilinearOf 2 shift_1111100 mixed_1111100

private theorem check_1111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111100) (cross:=mixed_1111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111100) (ps:=profiles) box_1111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt24 pt27 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw64,pw68,pw46,pw13] (by decide +kernel) (gx:=gap9Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_1111101 : RayRectangle := box_111110.half true true

private def pw136 := cornerPower qLo qHi (33732999/33554432:ℚ) (10084478318423,10084478318426) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (33375865/33554432:ℚ) (9915784254679,9915784254683) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (24987257/33554432:ℚ) (6267223432428,6267223432451) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw71,pw0,![pw136,pw137,pw138,pw138]⟩

private def shift_1111101 : Fin 3 → ℚ := ![(1623775/4194304:ℚ), (216191/2097152:ℚ), (-275519/4194304:ℚ)]

private def mixed_1111101 : ℚ := (71933/131072:ℚ)

private def form_1111101 : CornerBilinear := cornerBilinearOf 2 shift_1111101 mixed_1111101

private theorem check_1111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111101) (cross:=mixed_1111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111101) (ps:=profiles) box_1111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt25 pt28 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw25,pw25,pw36,pw93] (by decide +kernel) (gx:=gap9Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111110 :=
  adaptiveCornerCheck_split box_111110 true check_1111100 check_1111101

private def box_111111 : RayRectangle := box_11111.half false true

private def box_1111110 : RayRectangle := box_111111.half true false

private def pw139 := cornerPower qLo qHi (33279865/33554432:ℚ) (9870617477416,9870617477420) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (29634695/33554432:ℚ) (8212817586647,8212817586661) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (33828999/33554432:ℚ) (10130003313470,10130003313474) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw0,pw109,![pw139,pw140,pw141,pw140]⟩

private def shift_1111110 : Fin 3 → ℚ := ![(1140887/2097152:ℚ), (360977/1048576:ℚ), (-4617739/16777216:ℚ)]

private def mixed_1111110 : ℚ := (192557/524288:ℚ)

private def form_1111110 : CornerBilinear := cornerBilinearOf 2 shift_1111110 mixed_1111110

private theorem check_1111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111110) (cross:=mixed_1111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111110) (ps:=profiles) box_1111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt28 pt26 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw64,pw51,pw25,pw51] (by decide +kernel) (gx:=gap11Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_1111111 : RayRectangle := box_111111.half true true

private def box_11111110 : RayRectangle := box_1111111.half true false

private def pw142 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (33216313/33554432:ℚ) (9840758957096,9840758957100) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (31795399/33554432:ℚ) (9181944882792,9181944882800) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (25503943/33554432:ℚ) (6473863023373,6473863023395) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (23406791/33554432:ℚ) (5650659817284,5650659817308) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw71,pw142,![pw143,pw144,pw145,pw146]⟩

private def pw147 := cornerPower qLo qHi (33826613/33554432:ℚ) (10128870910729,10128870910733) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (31185099/33554432:ℚ) (8904177541102,8904177541112) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (33282251/33554432:ℚ) (9871739137599,9871739137603) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw0,pw142,![pw147,pw148,pw149,pw148]⟩

private def pw150 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def gap15Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw107.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw107 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11111110 : Fin 3 → ℚ := ![(4269039/4194304:ℚ), (85563/131072:ℚ), (-9147117/16777216:ℚ)]

private def mixed_11111110 : ℚ := (-45669/262144:ℚ)

private def form_11111110 : CornerBilinear := cornerBilinearOf 2 shift_11111110 mixed_11111110

private theorem check_11111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111110) (cross:=mixed_11111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111110) (ps:=profiles) box_11111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt31 pt30 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw25,pw94,pw25,pw68] (by decide +kernel) (gx:=gap11Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_11111111 : RayRectangle := box_1111111.half true true

private def pw151 := cornerPower qLo qHi (8675343/8388608:ℚ) (10547154512249,10547154512256) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (8101873/8388608:ℚ) (9463678605749,9463678605756) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw151,pw152,pw152,pw152]⟩

private def gap16Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (1:ℚ) pw68.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw68 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11111111 : Fin 3 → ℚ := ![(8955099/4194304:ℚ), (1606109/1048576:ℚ), (-2871399/2097152:ℚ)]

private def mixed_11111111 : ℚ := (-358073/262144:ℚ)

private def form_11111111 : CornerBilinear := cornerBilinearOf 2 shift_11111111 mixed_11111111

private theorem check_11111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111111) (cross:=mixed_11111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111111) (ps:=profiles) box_11111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt29 pt32 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw64,pw64,pw94] (by decide +kernel) (gx:=gap11Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_1111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1111111 :=
  adaptiveCornerCheck_split box_1111111 true check_11111110 check_11111111

private theorem check_111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111111 :=
  adaptiveCornerCheck_split box_111111 true check_1111110 check_1111111

private theorem check_11111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11111 :=
  adaptiveCornerCheck_split box_11111 false check_111110 check_111111

private theorem check_1111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1111 :=
  adaptiveCornerCheck_split box_1111 true check_11110 check_11111

private theorem check_111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111 :=
  adaptiveCornerCheck_split box_111 false check_1110 check_1111

private theorem check_11 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11 :=
  adaptiveCornerCheck_split box_11 false check_110 check_111

private theorem check_1 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_split box_1 true check_10 check_11

private theorem check_root : AdaptiveCornerCheck 2 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root true check_0 check_1

def weights : Fin 11 → Fin 4 → ℚ := ![![(47/100:ℚ), (61/160:ℚ), (19/160:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (321/800:ℚ), (79/800:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (321/800:ℚ), (19/160:ℚ), (1/100:ℚ)], ![(389/800:ℚ), (73/200:ℚ), (19/160:ℚ), (3/100:ℚ)], ![(389/800:ℚ), (321/800:ℚ), (33/400:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (73/200:ℚ), (23/200:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (73/200:ℚ), (19/160:ℚ), (21/800:ℚ)], ![(49/100:ℚ), (61/160:ℚ), (19/160:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (159/400:ℚ), (33/400:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (321/800:ℚ), (33/400:ℚ), (21/800:ℚ)], ![(49/100:ℚ), (321/800:ℚ), (79/800:ℚ), (1/100:ℚ)]]

def coeffs : Fin 11 → Fin 3 → ℚ := ![![(146656837/1000000000:ℚ), (40140753/100000000:ℚ), (451935633/1000000000:ℚ)], ![(127083169/1000000000:ℚ), (209719733/500000000:ℚ), (90695473/200000000:ℚ)], ![(127831359/1000000000:ℚ), (403701079/1000000000:ℚ), (234233781/500000000:ℚ)], ![(29559011/200000000:ℚ), (390854663/1000000000:ℚ), (230675141/500000000:ℚ)], ![(111336093/1000000000:ℚ), (427437439/1000000000:ℚ), (115306617/250000000:ℚ)], ![(4483857/31250000:ℚ), (391279429/1000000000:ℚ), (465237147/1000000000:ℚ)], ![(143663039/1000000000:ℚ), (193771719/500000000:ℚ), (468793523/1000000000:ℚ)], ![(1997337/15625000:ℚ), (387638067/1000000000:ℚ), (96906473/200000000:ℚ)], ![(27776581/250000000:ℚ), (423619329/1000000000:ℚ), (465274347/1000000000:ℚ)], ![(53772173/500000000:ℚ), (423710177/1000000000:ℚ), (468745477/1000000000:ℚ)], ![(54022101/500000000:ℚ), (203586687/500000000:ℚ), (60597803/125000000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 11, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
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


end HlawkaSeamThinStrip111100Chart2
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaSeamThinStrip111101Chart2

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(47/100:ℚ), (73/200:ℚ), (27/200:ℚ), (3/100:ℚ)],![(162842627/1000000000:ℚ), (605963/1562500:ℚ), (449341053/1000000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (73/200:ℚ), (31/200:ℚ), (1/100:ℚ)],![(20457649/125000000:ℚ), (36879783/100000000:ℚ), (233770489/500000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (61/160:ℚ), (19/160:ℚ), (3/100:ℚ)],![(145931647/1000000000:ℚ), (101030409/250000000:ℚ), (449946717/1000000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (321/800:ℚ), (19/160:ℚ), (1/100:ℚ)],![(127879251/1000000000:ℚ), (100888539/250000000:ℚ), (468566593/1000000000:ℚ)]⟩,
  ⟨![(389/800:ℚ), (73/200:ℚ), (19/160:ℚ), (3/100:ℚ)],![(29492319/200000000:ℚ), (391526321/1000000000:ℚ), (115253021/250000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (73/200:ℚ), (19/160:ℚ), (21/800:ℚ)],![(143222039/1000000000:ℚ), (388316229/1000000000:ℚ), (117115433/250000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (73/200:ℚ), (27/200:ℚ), (1/100:ℚ)],![(143878479/1000000000:ℚ), (93027313/250000000:ℚ), (484012269/1000000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (61/160:ℚ), (19/160:ℚ), (1/100:ℚ)],![(127816069/1000000000:ℚ), (193786583/500000000:ℚ), (96922153/200000000:ℚ)]⟩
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

private def box_0 : RayRectangle := box_root.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (87871/16777216:ℚ) (2426049861,2426049864) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (33466561/16777216:ℚ) (29875576322498,29875576322721) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw1,pw2]⟩

private def pw3 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (9408395/33554432:ℚ) (1332690386706,1332690386727) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (24146037/33554432:ℚ) (5936117263871,5936117263895) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (42962827/33554432:ℚ) (14795667564910,14795667564952) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw4,pw6]⟩

private def pw7 := cornerPower qLo qHi (109459/1048576:ℚ) (278355320628,278355320637) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (1987693/1048576:ℚ) (27556393367023,27556393367214) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw7,pw7,pw8,pw7]⟩

private def pw9 := cornerPower qLo qHi (22808673/33554432:ℚ) (5423519906807,5423519906832) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (10745759/33554432:ℚ) (1645188871645,1645188871668) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (44300191/33554432:ℚ) (15532264273245,15532264273294) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw9,pw10,pw11,pw10]⟩

private def gap0Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw12 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def gap1Cap : ℚ := 4*(pw12.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw12 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw13 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def pw14 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def pw15 := cornerPower (2-qHi) (2-qLo) (32/61:ℚ) (7650940999994,7650941000050) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def shift_0 : Fin 3 → ℚ := ![(10077077/16777216:ℚ), (2332155/16777216:ℚ), (334341/8388608:ℚ)]

private def mixed_0 : ℚ := (-1215231/4194304:ℚ)

private def form_0 : CornerBilinear := cornerBilinearOf 2 shift_0 mixed_0

private theorem check_0 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0) (cross:=mixed_0)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0) (ps:=profiles) box_0 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw13,pw14,pw15,pw16] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_1 : RayRectangle := box_root.half true true

private def box_10 : RayRectangle := box_1.half false false

private def box_100 : RayRectangle := box_10.half true false

private def pw17 := cornerPower qLo qHi (16576985/33554432:ℚ) (3270500303564,3270500303591) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (33754663/33554432:ℚ) (10094745179450,10094745179454) (by decide +kernel)

private def pw19 := cornerPower qLo qHi (33354201/33554432:ℚ) (9905584970031,9905584970035) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw17,pw18,pw17,pw19]⟩

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw12,pw12,pw12,pw12]⟩

private def pw20 := cornerPower qLo qHi (23493745/33554432:ℚ) (5683966948033,5683966948058) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (26837903/33554432:ℚ) (7018698013151,7018698013171) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (10060687/33554432:ℚ) (1482077262098,1482077262120) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (6716529/33554432:ℚ) (781155106922,781155106938) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw12,![pw20,pw21,pw22,pw23]⟩

private def pw24 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def gap2Cap : ℚ := 4*(pw24.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw24 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw25 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def pw26 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def pw27 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def pw28 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (by decide +kernel)

private def shift_100 : Fin 3 → ℚ := ![(9408395/16777216:ℚ), (1672079/8388608:ℚ), (0:ℚ)]

private def mixed_100 : ℚ := (452061/8388608:ℚ)

private def form_100 : CornerBilinear := cornerBilinearOf 2 shift_100 mixed_100

private theorem check_100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100) (cross:=mixed_100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100) (ps:=profiles) box_100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw25,pw26,pw27,pw28] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_101 : RayRectangle := box_10.half true true

private def box_1010 : RayRectangle := box_101.half false false

private def pw29 := cornerPower qLo qHi (11251265/16777216:ℚ) (5308595289695,5308595289721) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (22303167/16777216:ℚ) (15702734519069,15702734519120) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw29,pw30,pw29,pw29]⟩

private def pw31 := cornerPower qLo qHi (286471/524288:ℚ) (3836757725831,3836757725858) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (499961/524288:ℚ) (9274621976623,9274621976631) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (24327/524288:ℚ) (76998461038,76998461044) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw31,pw32,pw33,pw31]⟩

private def pw34 := cornerPower qLo qHi (6326843/8388608:ℚ) (6394956404426,6394956404448) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (10450373/8388608:ℚ) (14166801834960,14166801834996) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (2132539/8388608:ℚ) (1140973425486,1140973425505) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw34,pw35,pw36,pw36]⟩

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw27.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap4Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw27.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw37 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def pw38 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def pw39 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def shift_1010 : Fin 3 → ℚ := ![(1919783/2097152:ℚ), (367697/8388608:ℚ), (588353/2097152:ℚ)]

private def mixed_1010 : ℚ := (-1047683/4194304:ℚ)

private def form_1010 : CornerBilinear := cornerBilinearOf 2 shift_1010 mixed_1010

private theorem check_1010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010) (cross:=mixed_1010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010) (ps:=profiles) box_1010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt7 pt8 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw38,pw13,pw39] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_1011 : RayRectangle := box_101.half false true

private def pw40 := cornerPower qLo qHi (30938485/33554432:ℚ) (8792831026396,8792831026406) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (36170379/33554432:ℚ) (11263537216802,11263537216814) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (2615947/33554432:ℚ) (175254769787,175254769794) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw40,pw41,pw42,pw42]⟩

private def gap5Cap : ℚ := 4*(pw24.cert.values.hi)

private theorem gap5 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_uniform pw24 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw43 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw44 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (by decide +kernel)

private def pw45 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def pw46 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def shift_1011 : Fin 3 → ℚ := ![(3700519/8388608:ℚ), (235967/2097152:ℚ), (728211/16777216:ℚ)]

private def mixed_1011 : ℚ := (-58939/524288:ℚ)

private def form_1011 : CornerBilinear := cornerBilinearOf 2 shift_1011 mixed_1011

private theorem check_1011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1011) (cross:=mixed_1011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1011) (ps:=profiles) box_1011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt9 pt6 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw43,pw44,pw45,pw46] (by decide +kernel) (gx:=gap5Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private theorem check_101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101 :=
  adaptiveCornerCheck_split box_101 false check_1010 check_1011

private theorem check_10 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10 :=
  adaptiveCornerCheck_split box_10 true check_100 check_101

private def box_11 : RayRectangle := box_1.half false true

private def box_110 : RayRectangle := box_11.half true false

private def box_1100 : RayRectangle := box_110.half false false

private def pw47 := cornerPower qLo qHi (19449281/33554432:ℚ) (4213154949339,4213154949366) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (14105151/33554432:ℚ) (2532003216454,2532003216481) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (30882367/33554432:ℚ) (8767565966063,8767565966074) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (2672065/33554432:ℚ) (181250892664,181250892672) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw12,pw3,![pw47,pw48,pw49,pw50]⟩

private def pw51 := cornerPower qLo qHi (13547433/16777216:ℚ) (7125507655488,7125507655508) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (11618391/16777216:ℚ) (5585748013274,5585748013299) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (3229783/16777216:ℚ) (734320323411,734320323427) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw51,pw52,pw52,pw53]⟩

private def pw54 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def shift_1100 : Fin 3 → ℚ := ![(5716543/8388608:ℚ), (1672079/8388608:ℚ), (0:ℚ)]

private def mixed_1100 : ℚ := (-29033/131072:ℚ)

private def form_1100 : CornerBilinear := cornerBilinearOf 2 shift_1100 mixed_1100

private theorem check_1100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100) (cross:=mixed_1100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100) (ps:=profiles) box_1100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt6 pt11 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw54,pw54,pw43,pw27] (by decide +kernel) (gx:=gap2Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_1101 : RayRectangle := box_110.half false true

private def pw55 := cornerPower qLo qHi (943907/1048576:ℚ) (8464740387333,8464740387346) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (628957/1048576:ℚ) (4448070634589,4448070634616) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (1153245/1048576:ℚ) (11627685931580,11627685931595) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw55,pw56,pw57,pw56]⟩

private def pw58 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw59 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def shift_1101 : Fin 3 → ℚ := ![(157163/262144:ℚ), (493789/8388608:ℚ), (687327/16777216:ℚ)]

private def mixed_1101 : ℚ := (124617/2097152:ℚ)

private def form_1101 : CornerBilinear := cornerBilinearOf 2 shift_1101 mixed_1101

private theorem check_1101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1101) (cross:=mixed_1101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1101) (ps:=profiles) box_1101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt12 pt3 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw58,pw25,pw38,pw59] (by decide +kernel) (gx:=gap4Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private theorem check_110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110 :=
  adaptiveCornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half true true

private def box_1110 : RayRectangle := box_111.half false false

private def box_11100 : RayRectangle := box_1110.half false false

private def box_111000 : RayRectangle := box_11100.half true false

private def pw60 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (13424009/16777216:ℚ) (7022891166307,7022891166327) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (15936119/16777216:ℚ) (9217139630773,9217139630781) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (3353207/16777216:ℚ) (779291364529,779291364545) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (841097/16777216:ℚ) (87045986656,87045986662) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw3,pw60,![pw61,pw62,pw63,pw64]⟩

private def pw65 := cornerPower qLo qHi (25314731/33554432:ℚ) (6397903982158,6397903982181) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (25016917/33554432:ℚ) (6279018419211,6279018419234) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (16628309/33554432:ℚ) (3286563836456,3286563836484) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (148907/33554432:ℚ) (1865714157,1865714160) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw24,pw12,![pw65,pw66,pw67,pw68]⟩

private def pw69 := cornerPower qLo qHi (29045821/33554432:ℚ) (7955662803250,7955662803265) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (29674435/33554432:ℚ) (8230280184056,8230280184070) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (12897219/33554432:ℚ) (2197041555884,2197041555910) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (4508611/33554432:ℚ) (415314309435,415314309447) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw24,pw60,![pw69,pw70,pw71,pw72]⟩

private def pw73 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def gap6Cap : ℚ := 4*(pw73.cert.values.hi)

private theorem gap6 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_uniform pw73 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap7Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw27.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw74 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw75 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw76 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def shift_111000 : Fin 3 → ℚ := ![(390869/524288:ℚ), (840031/4194304:ℚ), (-7983/16777216:ℚ)]

private def mixed_111000 : ℚ := (-376817/1048576:ℚ)

private def form_111000 : CornerBilinear := cornerBilinearOf 2 shift_111000 mixed_111000

private theorem check_111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111000) (cross:=mixed_111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111000) (ps:=profiles) box_111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt14 pt15 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw74,pw75,pw27,pw76] (by decide +kernel) (gx:=gap6Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_111001 : RayRectangle := box_11100.half true true

private def box_1110010 : RayRectangle := box_111001.half false false

private def pw77 := cornerPower qLo qHi (28071063/33554432:ℚ) (7536672070330,7536672070348) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (30649193/33554432:ℚ) (8662875668049,8662875668061) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (9677673/33554432:ℚ) (1393649669796,1393649669817) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (1289065/33554432:ℚ) (57085404897,57085404902) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw73,pw60,![pw77,pw78,pw79,pw80]⟩

private def pw81 := cornerPower qLo qHi (32038011/33554432:ℚ) (9293238129325,9293238129332) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (35070853/33554432:ℚ) (10725699702158,10725699702166) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (5710725/33554432:ℚ) (604047217043,604047217058) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw73,pw0,![pw81,pw82,pw83,pw83]⟩

private def pw84 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def gap8Cap : ℚ := 4*(pw84.cert.values.hi)

private theorem gap8 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_uniform pw84 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap9Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw85 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def pw86 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def shift_1110010 : Fin 3 → ℚ := ![(251775/1048576:ℚ), (103837/4194304:ℚ), (2200599/16777216:ℚ)]

private def mixed_1110010 : ℚ := (123519/524288:ℚ)

private def form_1110010 : CornerBilinear := cornerBilinearOf 2 shift_1110010 mixed_1110010

private theorem check_1110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110010) (cross:=mixed_1110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110010) (ps:=profiles) box_1110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt10 pt17 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw75,pw85,pw45,pw86] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_1110011 : RayRectangle := box_111001.half false true

private def pw87 := cornerPower qLo qHi (8237929/8388608:ℚ) (9716803135983,9716803135988) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (8539287/8388608:ℚ) (10286188298762,10286188298767) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (2247831/8388608:ℚ) (1240276029087,1240276029108) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw24,pw0,![pw87,pw88,pw89,pw89]⟩

private def pw90 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap10Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw90.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw90 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw91 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def pw92 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def pw93 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def shift_1110011 : Fin 3 → ℚ := ![(939235/2097152:ℚ), (166303/4194304:ℚ), (882457/8388608:ℚ)]

private def mixed_1110011 : ℚ := (61053/524288:ℚ)

private def form_1110011 : CornerBilinear := cornerBilinearOf 2 shift_1110011 mixed_1110011

private theorem check_1110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110011) (cross:=mixed_1110011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110011) (ps:=profiles) box_1110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt18 pt16 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw39,pw91,pw92,pw93] (by decide +kernel) (gx:=gap10Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111001 :=
  adaptiveCornerCheck_split box_111001 false check_1110010 check_1110011

private theorem check_11100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11100 :=
  adaptiveCornerCheck_split box_11100 true check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half false true

private def box_111010 : RayRectangle := box_11101.half true false

private def pw94 := cornerPower qLo qHi (30531715/33554432:ℚ) (8610306492785,8610306492797) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (28188541/33554432:ℚ) (7586724741308,7586724741325) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (19799933/33554432:ℚ) (4334180657613,4334180657641) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (11411325/33554432:ℚ) (1809596155889,1809596155913) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw12,pw60,![pw94,pw95,pw96,pw97]⟩

private def pw98 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap11Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw98.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw98 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw99 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def shift_111010 : Fin 3 → ℚ := ![(1825687/4194304:ℚ), (168973/4194304:ℚ), (646641/8388608:ℚ)]

private def mixed_111010 : ℚ := (294241/1048576:ℚ)

private def form_111010 : CornerBilinear := cornerBilinearOf 2 shift_111010 mixed_111010

private theorem check_111010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010) (cross:=mixed_111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010) (ps:=profiles) box_111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt16 pt12 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw43,pw58,pw25,pw99] (by decide +kernel) (gx:=gap11Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_111011 : RayRectangle := box_11101.half true true

private def box_1110110 : RayRectangle := box_111011.half true false

private def pw100 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (15668783/16777216:ℚ) (8973274939476,8973274939486) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (15788497/16777216:ℚ) (9082179992535,9082179992544) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (5302737/16777216:ℚ) (1611277572668,1611277572691) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (3205585/16777216:ℚ) (725619568052,725619568067) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw24,pw100,![pw101,pw102,pw103,pw104]⟩

private def pw105 := cornerPower qLo qHi (32403933/33554432:ℚ) (9462031400985,9462031400992) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (30510627/33554432:ℚ) (8600882519538,8600882519549) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (17927715/33554432:ℚ) (3702829023912,3702829023940) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (13733411/33554432:ℚ) (2427055804440,2427055804466) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw12,pw100,![pw105,pw106,pw107,pw108]⟩

private def gap12Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw14.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw109 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def pw110 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def shift_1110110 : Fin 3 → ℚ := ![(11953/262144:ℚ), (-76765/262144:ℚ), (5484921/16777216:ℚ)]

private def mixed_1110110 : ℚ := (419527/524288:ℚ)

private def form_1110110 : CornerBilinear := cornerBilinearOf 2 shift_1110110 mixed_1110110

private theorem check_1110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110110) (cross:=mixed_1110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110110) (ps:=profiles) box_1110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt21 pt20 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw75,pw75,pw109,pw110] (by decide +kernel) (gx:=gap11Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_1110111 : RayRectangle := box_111011.half true true

private def pw111 := cornerPower qLo qHi (33576725/33554432:ℚ) (10010532270193,10010532270196) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (33532139/33554432:ℚ) (9989471822263,9989471822266) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (16754923/33554432:ℚ) (3326315912703,3326315912730) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw111,pw112,pw113,pw113]⟩

private def gap13Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw74.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw74 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1110111 : Fin 3 → ℚ := ![(38431/4194304:ℚ), (10411/524288:ℚ), (894573/16777216:ℚ)]

private def mixed_1110111 : ℚ := (220679/262144:ℚ)

private def form_1110111 : CornerBilinear := cornerBilinearOf 2 shift_1110111 mixed_1110111

private theorem check_1110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110111) (cross:=mixed_1110111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110111) (ps:=profiles) box_1110111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt19 pt22 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw26,pw26,pw46,pw27] (by decide +kernel) (gx:=gap11Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private theorem check_111011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111011 :=
  adaptiveCornerCheck_split box_111011 true check_1110110 check_1110111

private theorem check_11101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11101 :=
  adaptiveCornerCheck_split box_11101 true check_111010 check_111011

private theorem check_1110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110 :=
  adaptiveCornerCheck_split box_1110 false check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def pw114 := cornerPower qLo qHi (32912679/33554432:ℚ) (9698564587887,9698564587892) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (25807577/33554432:ℚ) (6596446723817,6596446723839) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (34196185/33554432:ℚ) (10304826904330,10304826904335) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw0,pw60,![pw114,pw115,pw116,pw115]⟩

private def pw117 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw118 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def shift_11110 : Fin 3 → ℚ := ![(1910031/4194304:ℚ), (28261/4194304:ℚ), (562297/8388608:ℚ)]

private def mixed_11110 : ℚ := (364597/1048576:ℚ)

private def form_11110 : CornerBilinear := cornerBilinearOf 2 shift_11110 mixed_11110

private theorem check_11110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11110) (cross:=mixed_11110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11110) (ps:=profiles) box_11110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt20 pt13 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw39,pw117,pw118,pw37] (by decide +kernel) (gx:=gap4Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half false false

private def box_1111100 : RayRectangle := box_111110.half true false

private def pw119 := cornerPower qLo qHi (8020959/8388608:ℚ) (9314314925506,9314314925513) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (6659105/8388608:ℚ) (6935366412986,6935366413006) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (4561953/8388608:ℚ) (3808162363648,3808162363676) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw60,pw60,![pw119,pw120,pw120,pw121]⟩

private def pw122 := cornerPower qLo qHi (32830393/33554432:ℚ) (9660161037998,9660161038003) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (30084167/33554432:ℚ) (8411121668581,8411121668594) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (25889863/33554432:ℚ) (6629813358691,6629813358712) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (21695559/33554432:ℚ) (5010041368488,5010041368515) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw60,pw100,![pw122,pw123,pw124,pw125]⟩

private def pw126 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def shift_1111100 : Fin 3 → ℚ := ![(-4111783/4194304:ℚ), (-506597/524288:ℚ), (14090983/16777216:ℚ)]

private def mixed_1111100 : ℚ := (1125661/524288:ℚ)

private def form_1111100 : CornerBilinear := cornerBilinearOf 2 shift_1111100 mixed_1111100

private theorem check_1111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111100) (cross:=mixed_1111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111100) (ps:=profiles) box_1111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt22 pt25 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw39,pw43,pw54,pw126] (by decide +kernel) (gx:=gap7Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_1111101 : RayRectangle := box_111110.half true true

private def pw127 := cornerPower qLo qHi (8391669/8388608:ℚ) (10005784139606,10005784139609) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (8385547/8388608:ℚ) (9994217094899,9994217094902) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (6288395/8388608:ℚ) (6333471284710,6333471284732) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw60,pw0,![pw127,pw128,pw129,pw129]⟩

private def shift_1111101 : Fin 3 → ℚ := ![(712281/4194304:ℚ), (25671/1048576:ℚ), (-453127/16777216:ℚ)]

private def mixed_1111101 : ℚ := (436509/524288:ℚ)

private def form_1111101 : CornerBilinear := cornerBilinearOf 2 shift_1111101 mixed_1111101

private theorem check_1111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111101) (cross:=mixed_1111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111101) (ps:=profiles) box_1111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt23 pt26 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw26,pw39,pw37,pw14] (by decide +kernel) (gx:=gap7Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private theorem check_111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111110 :=
  adaptiveCornerCheck_split box_111110 true check_1111100 check_1111101

private def box_111111 : RayRectangle := box_11111.half false true

private def box_1111110 : RayRectangle := box_111111.half true false

private def pw130 := cornerPower qLo qHi (33220127/33554432:ℚ) (9842549939978,9842549939982) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (29694433/33554432:ℚ) (8239072905263,8239072905276) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (33888737/33554432:ℚ) (10158370372026,10158370372030) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw0,pw100,![pw130,pw131,pw132,pw131]⟩

private def shift_1111110 : Fin 3 → ℚ := ![(730807/4194304:ℚ), (8317/524288:ℚ), (-436787/16777216:ℚ)]

private def mixed_1111110 : ℚ := (439109/524288:ℚ)

private def form_1111110 : CornerBilinear := cornerBilinearOf 2 shift_1111110 mixed_1111110

private theorem check_1111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111110) (cross:=mixed_1111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111110) (ps:=profiles) box_1111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt26 pt24 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw39,pw58,pw26,pw58] (by decide +kernel) (gx:=gap9Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_1111111 : RayRectangle := box_111111.half true true

private def box_11111110 : RayRectangle := box_1111111.half true false

private def pw133 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (8302743/8388608:ℚ) (9838251125823,9838251125827) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (7950185/8388608:ℚ) (9184389626336,9184389626344) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (6377321/8388608:ℚ) (6476011963650,6476011963672) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (5853033/8388608:ℚ) (5652703567600,5652703567625) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw60,pw133,![pw134,pw135,pw136,pw137]⟩

private def pw138 := cornerPower qLo qHi (33866831/33554432:ℚ) (10147964736486,10147964736490) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (31144881/33554432:ℚ) (8885983789160,8885983789170) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (33242033/33554432:ℚ) (9852838916097,9852838916101) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw0,pw133,![pw138,pw139,pw140,pw139]⟩

private def pw141 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def gap14Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw74.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw74 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11111110 : Fin 3 → ℚ := ![(470645/262144:ℚ), (366593/262144:ℚ), (-20733119/16777216:ℚ)]

private def mixed_11111110 : ℚ := (-266125/262144:ℚ)

private def form_11111110 : CornerBilinear := cornerBilinearOf 2 shift_11111110 mixed_11111110

private theorem check_11111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111110) (cross:=mixed_11111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111110) (ps:=profiles) box_11111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt29 pt28 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw26,pw75,pw26,pw43] (by decide +kernel) (gx:=gap9Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_11111111 : RayRectangle := box_1111111.half true true

private def pw142 := cornerPower qLo qHi (8675343/8388608:ℚ) (10547154512249,10547154512256) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (8101873/8388608:ℚ) (9463678605749,9463678605756) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw142,pw143,pw143,pw143]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (1:ℚ) pw43.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11111111 : Fin 3 → ℚ := ![(1340125/524288:ℚ), (2129383/1048576:ℚ), (-7669571/4194304:ℚ)]

private def mixed_11111111 : ℚ := (-478837/262144:ℚ)

private def form_11111111 : CornerBilinear := cornerBilinearOf 2 shift_11111111 mixed_11111111

private theorem check_11111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111111) (cross:=mixed_11111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111111) (ps:=profiles) box_11111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt27 pt30 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw91,pw39,pw39,pw75] (by decide +kernel) (gx:=gap9Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_1111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1111111 :=
  adaptiveCornerCheck_split box_1111111 true check_11111110 check_11111111

private theorem check_111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111111 :=
  adaptiveCornerCheck_split box_111111 true check_1111110 check_1111111

private theorem check_11111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11111 :=
  adaptiveCornerCheck_split box_11111 false check_111110 check_111111

private theorem check_1111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1111 :=
  adaptiveCornerCheck_split box_1111 true check_11110 check_11111

private theorem check_111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111 :=
  adaptiveCornerCheck_split box_111 false check_1110 check_1111

private theorem check_11 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11 :=
  adaptiveCornerCheck_split box_11 true check_110 check_111

private theorem check_1 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_split box_1 false check_10 check_11

private theorem check_root : AdaptiveCornerCheck 2 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root true check_0 check_1

def weights : Fin 8 → Fin 4 → ℚ := ![![(47/100:ℚ), (73/200:ℚ), (27/200:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (73/200:ℚ), (31/200:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (61/160:ℚ), (19/160:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (321/800:ℚ), (19/160:ℚ), (1/100:ℚ)], ![(389/800:ℚ), (73/200:ℚ), (19/160:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (73/200:ℚ), (19/160:ℚ), (21/800:ℚ)], ![(49/100:ℚ), (73/200:ℚ), (27/200:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (61/160:ℚ), (19/160:ℚ), (1/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(162842627/1000000000:ℚ), (605963/1562500:ℚ), (449341053/1000000000:ℚ)], ![(20457649/125000000:ℚ), (36879783/100000000:ℚ), (233770489/500000000:ℚ)], ![(145931647/1000000000:ℚ), (101030409/250000000:ℚ), (449946717/1000000000:ℚ)], ![(127879251/1000000000:ℚ), (100888539/250000000:ℚ), (468566593/1000000000:ℚ)], ![(29492319/200000000:ℚ), (391526321/1000000000:ℚ), (115253021/250000000:ℚ)], ![(143222039/1000000000:ℚ), (388316229/1000000000:ℚ), (117115433/250000000:ℚ)], ![(143878479/1000000000:ℚ), (93027313/250000000:ℚ), (484012269/1000000000:ℚ)], ![(127816069/1000000000:ℚ), (193786583/500000000:ℚ), (96922153/200000000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 8, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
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


end HlawkaSeamThinStrip111101Chart2
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    (let z : Fin 3 → ℝ := ![x, y, 1]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(11/25:ℚ), (151/400:ℚ), (61/400:ℚ), (3/100:ℚ)], ![(11/25:ℚ), (159/400:ℚ), (61/400:ℚ), (1/100:ℚ)], ![(11/25:ℚ), (327/800:ℚ), (97/800:ℚ), (3/100:ℚ)], ![(11/25:ℚ), (327/800:ℚ), (113/800:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (139/400:ℚ), (61/400:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (147/400:ℚ), (61/400:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (327/800:ℚ), (73/800:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (327/800:ℚ), (89/800:ℚ), (1/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(181085967/1000000000:ℚ), (78431407/200000000:ℚ), (213378499/500000000:ℚ)], ![(40369399/250000000:ℚ), (199966463/500000000:ℚ), (219294739/500000000:ℚ)], ![(149641923/1000000000:ℚ), (416700039/1000000000:ℚ), (216829019/500000000:ℚ)], ![(74982309/500000000:ℚ), (205574813/500000000:ℚ), (109721439/250000000:ℚ)], ![(36193707/200000000:ℚ), (368002479/1000000000:ℚ), (225514493/500000000:ℚ)], ![(40357443/250000000:ℚ), (372811991/1000000000:ℚ), (465758237/1000000000:ℚ)], ![(235301/1953125:ℚ), (211983477/500000000:ℚ), (227779467/500000000:ℚ)], ![(235301/1953125:ℚ), (412297319/1000000000:ℚ), (467228569/1000000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![x, y, 1]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 4 → Fin 4 → ℚ := ![![(47/100:ℚ), (671/1600:ℚ), (33/400:ℚ), (9/320:ℚ)], ![(47/100:ℚ), (671/1600:ℚ), (161/1600:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (7/16:ℚ), (33/400:ℚ), (1/100:ℚ)], ![(781/1600:ℚ), (671/1600:ℚ), (33/400:ℚ), (1/100:ℚ)]]
      let A : Fin 4 → Fin 3 → ℚ := ![![(54877007/500000000:ℚ), (436074371/1000000000:ℚ), (90834323/200000000:ℚ)], ![(109956807/1000000000:ℚ), (84169423/200000000:ℚ), (234598039/500000000:ℚ)], ![(9198907/100000000:ℚ), (219514951/500000000:ℚ), (117245257/250000000:ℚ)], ![(46012109/500000000:ℚ), (5312201/12500000:ℚ), (241499851/500000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 4,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![x, y, 1]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 11 → Fin 4 → ℚ := ![![(47/100:ℚ), (61/160:ℚ), (19/160:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (321/800:ℚ), (79/800:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (321/800:ℚ), (19/160:ℚ), (1/100:ℚ)], ![(389/800:ℚ), (73/200:ℚ), (19/160:ℚ), (3/100:ℚ)], ![(389/800:ℚ), (321/800:ℚ), (33/400:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (73/200:ℚ), (23/200:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (73/200:ℚ), (19/160:ℚ), (21/800:ℚ)], ![(49/100:ℚ), (61/160:ℚ), (19/160:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (159/400:ℚ), (33/400:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (321/800:ℚ), (33/400:ℚ), (21/800:ℚ)], ![(49/100:ℚ), (321/800:ℚ), (79/800:ℚ), (1/100:ℚ)]]
      let A : Fin 11 → Fin 3 → ℚ := ![![(146656837/1000000000:ℚ), (40140753/100000000:ℚ), (451935633/1000000000:ℚ)], ![(127083169/1000000000:ℚ), (209719733/500000000:ℚ), (90695473/200000000:ℚ)], ![(127831359/1000000000:ℚ), (403701079/1000000000:ℚ), (234233781/500000000:ℚ)], ![(29559011/200000000:ℚ), (390854663/1000000000:ℚ), (230675141/500000000:ℚ)], ![(111336093/1000000000:ℚ), (427437439/1000000000:ℚ), (115306617/250000000:ℚ)], ![(4483857/31250000:ℚ), (391279429/1000000000:ℚ), (465237147/1000000000:ℚ)], ![(143663039/1000000000:ℚ), (193771719/500000000:ℚ), (468793523/1000000000:ℚ)], ![(1997337/15625000:ℚ), (387638067/1000000000:ℚ), (96906473/200000000:ℚ)], ![(27776581/250000000:ℚ), (423619329/1000000000:ℚ), (465274347/1000000000:ℚ)], ![(53772173/500000000:ℚ), (423710177/1000000000:ℚ), (468745477/1000000000:ℚ)], ![(54022101/500000000:ℚ), (203586687/500000000:ℚ), (60597803/125000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 11,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![x, y, 1]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(47/100:ℚ), (73/200:ℚ), (27/200:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (73/200:ℚ), (31/200:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (61/160:ℚ), (19/160:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (321/800:ℚ), (19/160:ℚ), (1/100:ℚ)], ![(389/800:ℚ), (73/200:ℚ), (19/160:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (73/200:ℚ), (19/160:ℚ), (21/800:ℚ)], ![(49/100:ℚ), (73/200:ℚ), (27/200:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (61/160:ℚ), (19/160:ℚ), (1/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(162842627/1000000000:ℚ), (605963/1562500:ℚ), (449341053/1000000000:ℚ)], ![(20457649/125000000:ℚ), (36879783/100000000:ℚ), (233770489/500000000:ℚ)], ![(145931647/1000000000:ℚ), (101030409/250000000:ℚ), (449946717/1000000000:ℚ)], ![(127879251/1000000000:ℚ), (100888539/250000000:ℚ), (468566593/1000000000:ℚ)], ![(29492319/200000000:ℚ), (391526321/1000000000:ℚ), (115253021/250000000:ℚ)], ![(143222039/1000000000:ℚ), (388316229/1000000000:ℚ), (117115433/250000000:ℚ)], ![(143878479/1000000000:ℚ), (93027313/250000000:ℚ), (484012269/1000000000:ℚ)], ![(127816069/1000000000:ℚ), (193786583/500000000:ℚ), (96922153/200000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) := by
  intro x y hx hy
  refine ⟨?_,?_,?_,?_⟩
  · obtain ⟨h,H⟩ := HlawkaSeamThinStrip1000Chart2.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaSeamThinStrip111111Chart2.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaSeamThinStrip111100Chart2.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaSeamThinStrip111101Chart2.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj


#print axioms solution

