-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_sorted_compact_interior_band_11_2
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T14:18:55.251668+00:00
-- url     : https://prove2.me/submissions/4f793eca-cd6f-4225-a590-a2020b60b2a0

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

namespace HlawkaCompactBox11Chart2

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

def center : Fin 3 → ℚ := ![(486797/4194304:ℚ), (791193/4194304:ℚ), (-297239/4194304:ℚ)]

private def form : CornerChart := cornerChartOf 2 center

private def profiles : List CornerProfile := [
  cornerProfileOf 2 ![(29/100:ℚ), (29/100:ℚ), (21/100:ℚ), (21/100:ℚ)] ![(32536271/100000000:ℚ), (337671561/1000000000:ℚ), (336965729/1000000000:ℚ)],
  cornerProfileOf 2 ![(29/100:ℚ), (29/100:ℚ), (29/100:ℚ), (13/100:ℚ)] ![(41481021/125000000:ℚ), (331876021/1000000000:ℚ), (336275811/1000000000:ℚ)],
  cornerProfileOf 2 ![(91/300:ℚ), (91/300:ℚ), (59/300:ℚ), (59/300:ℚ)] ![(315586223/1000000000:ℚ), (170685257/500000000:ℚ), (343043263/1000000000:ℚ)],
  cornerProfileOf 2 ![(91/300:ℚ), (91/300:ℚ), (91/300:ℚ), (9/100:ℚ)] ![(40969631/125000000:ℚ), (6660419/20000000:ℚ), (169611001/500000000:ℚ)],
  cornerProfileOf 2 ![(19/60:ℚ), (29/100:ℚ), (59/300:ℚ), (59/300:ℚ)] ![(7878929/25000000:ℚ), (170014273/500000000:ℚ), (172407147/500000000:ℚ)],
  cornerProfileOf 2 ![(33/100:ℚ), (29/100:ℚ), (29/100:ℚ), (9/100:ℚ)] ![(320813657/1000000000:ℚ), (333402889/1000000000:ℚ), (172891727/500000000:ℚ)],
  cornerProfileOf 2 ![(107/300:ℚ), (107/300:ℚ), (59/300:ℚ), (9/100:ℚ)] ![(135975303/500000000:ℚ), (361786457/1000000000:ℚ), (366262937/1000000000:ℚ)],
  cornerProfileOf 2 ![(127/300:ℚ), (29/100:ℚ), (59/300:ℚ), (9/100:ℚ)] ![(137516813/500000000:ℚ), (173703799/500000000:ℚ), (47194847/125000000:ℚ)]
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

private def pw1 := cornerPower qLo qHi (2619075/8388608:ℚ) (1580283270958,1580283270981) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (14158141/8388608:ℚ) (22923866117126,22923866117256) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw1,pw2]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (1835039/16777216:ℚ) (299731787045,299731787055) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (10223647/16777216:ℚ) (4560918346788,4560918346815) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (23330785/16777216:ℚ) (16864816373234,16864816373296) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw4,pw6]⟩

private def pw7 := cornerPower qLo qHi (1530643/16777216:ℚ) (224844933171,224844933179) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (9919251/16777216:ℚ) (4347569651859,4347569651886) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (23635181/16777216:ℚ) (17214891570793,17214891570859) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw7,pw8,pw9]⟩

private def pw10 := cornerPower qLo qHi (468117/4194304:ℚ) (309479229378,309479229388) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (1629035/4194304:ℚ) (2233619340657,2233619340683) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (4662421/4194304:ℚ) (11825827333688,11825827333704) (by decide +kernel)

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

private def pw16 := cornerPower qLo qHi (68027/524288:ℚ) (392929674778,392929674789) (by decide +kernel)

private def pw17 := cornerPower qLo qHi (456261/524288:ℚ) (8023005695132,8023005695147) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (592315/524288:ℚ) (12133211621480,12133211621499) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw16,pw16,pw17,pw18]⟩

private def pw19 := cornerPower qLo qHi (5579975/16777216:ℚ) (1746823452975,1746823452999) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (2808633/16777216:ℚ) (588454161846,588454161860) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (11197241/16777216:ℚ) (5268251820226,5268251820252) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (13968583/16777216:ℚ) (7479773168633,7479773168651) (by decide +kernel)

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

private def pw23 := cornerPower qLo qHi (196009/2097152:ℚ) (233621428395,233621428404) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (1901143/2097152:ℚ) (8559662206953,8559662206965) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (2293161/2097152:ℚ) (11521363962392,11521363962406) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw23,pw24,pw23,pw25]⟩

private def pw26 := cornerPower qLo qHi (5275579/16777216:ℚ) (1598217802006,1598217802028) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (11501637/16777216:ℚ) (5497043445649,5497043445674) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (3113029/16777216:ℚ) (692694462548,692694462563) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (13664187/16777216:ℚ) (7223083335994,7223083336013) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw26,pw27,pw28,pw29]⟩

private theorem check_0010 : CornerCheck form profiles criticalQ box_0010 :=
  cornerCheck_leaf box_0010 qloPos qBounds.1 qBounds.2 qOne.le
    pt1 pt6 pt3 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_0011 : RayRectangle := box_001.half false true

private def box_00110 : RayRectangle := box_0011.half true false

private def pw30 := cornerPower qLo qHi (7148047/33554432:ℚ) (862181367263,862181367280) (by decide +kernel)

private def pw31 := cornerPower qLo qHi (18017777/33554432:ℚ) (3732355152238,3732355152265) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (9629169/33554432:ℚ) (1382595104310,1382595104331) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (32313871/33554432:ℚ) (9420383423439,9420383423446) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw30,pw31,pw32,pw33]⟩

private def pw34 := cornerPower qLo qHi (14563061/33554432:ℚ) (2663517134664,2663517134691) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (10602763/33554432:ℚ) (1610624808487,1610624808510) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (18991371/33554432:ℚ) (4057022863932,4057022863959) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (22951669/33554432:ℚ) (5477510616635,5477510616661) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw15,pw13,![pw34,pw35,pw36,pw37]⟩

private def pw38 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw39 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap2Cap : ℚ := cornerSeparatedError qHi (-1/2:ℚ) (-1/4:ℚ) pw39.cert.values.hi

private theorem gap2 : MomentGapBound criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentGapBound_rational_separated pw39 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_00110 : CornerCheck form profiles criticalQ box_00110 :=
  cornerCheck_leaf box_00110 qloPos qBounds.1 qBounds.2 qOne.le
    pt3 pt8 pt5 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_00111 : RayRectangle := box_0011.half true true

private def box_001110 : RayRectangle := box_00111.half false false

private def pw40 := cornerPower qLo qHi (5427777/16777216:ℚ) (1671911201680,1671911201703) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (7155135/16777216:ℚ) (2590610417640,2590610417667) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (13816385/16777216:ℚ) (7351014732872,7351014732891) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw40,pw41,pw41,pw42]⟩

private def pw43 := cornerPower qLo qHi (14258665/33554432:ℚ) (2575819111745,2575819111772) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (19295767/33554432:ℚ) (4160569449931,4160569449958) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (10907159/33554432:ℚ) (1684525846136,1684525846160) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (22647273/33554432:ℚ) (5362817895825,5362817895850) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw13,pw15,![pw43,pw44,pw45,pw46]⟩

private def gap3Cap : ℚ := pw38.cert.values.hi

private theorem gap3 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentGapBound_rational_uniform pw38 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_001110 : CornerCheck form profiles criticalQ box_001110 :=
  cornerCheck_leaf box_001110 qloPos qBounds.1 qBounds.2 qOne.le
    pt8 pt7 pt10 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_001111 : RayRectangle := box_00111.half false true

private def box_0011110 : RayRectangle := box_001111.half true false

private def pw47 := cornerPower qLo qHi (25114219/67108864:ℚ) (2105923416851,2105923416876) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (33606037/67108864:ℚ) (3341462291655,3341462291683) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (25217429/67108864:ℚ) (2119657038336,2119657038361) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (50280043/67108864:ℚ) (6328061198842,6328061198864) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw13,pw38,![pw47,pw48,pw49,pw50]⟩

private def pw51 := cornerPower qLo qHi (32529233/67108864:ℚ) (3173362477982,3173362478009) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (26191023/67108864:ℚ) (2250820459266,2250820459291) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (34579631/67108864:ℚ) (3496189297337,3496189297364) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (40917841/67108864:ℚ) (4565029433696,4565029433723) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw15,pw38,![pw51,pw52,pw53,pw54]⟩

private def pw55 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw56 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap4Cap : ℚ := cornerSeparatedError qHi (-1/4:ℚ) (-1/8:ℚ) pw56.cert.values.hi

private theorem gap4 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentGapBound_rational_separated pw56 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0011110 : CornerCheck form profiles criticalQ box_0011110 :=
  cornerCheck_leaf box_0011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt10 pt12 pt9 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_0011111 : RayRectangle := box_001111.half true true

private def box_00111110 : RayRectangle := box_0011111.half false false

private def pw57 := cornerPower qLo qHi (14410863/33554432:ℚ) (2619532672545,2619532672572) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (14949265/33554432:ℚ) (2776336074666,2776336074693) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (22799471/33554432:ℚ) (5420052289294,5420052289319) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw38,pw38,![pw57,pw58,pw58,pw59]⟩

private def pw60 := cornerPower qLo qHi (32224837/67108864:ℚ) (3126425839616,3126425839643) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (34884027/67108864:ℚ) (3545093690959,3545093690987) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (26495419/67108864:ℚ) (2292422797992,2292422798018) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (40613445/67108864:ℚ) (4511321079028,4511321079055) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw38,pw15,![pw60,pw61,pw62,pw63]⟩

private def gap5Cap : ℚ := pw55.cert.values.hi

private theorem gap5 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentGapBound_rational_uniform pw55 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_00111110 : CornerCheck form profiles criticalQ box_00111110 :=
  cornerCheck_leaf box_00111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt12 pt11 pt14 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_00111111 : RayRectangle := box_0011111.half false true

private def box_001111110 : RayRectangle := box_00111111.half true false

private def pw64 := cornerPower qLo qHi (61046563/134217728:ℚ) (2868845735387,2868845735414) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (64782557/134217728:ℚ) (3152058467163,3152058467191) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (56393949/134217728:ℚ) (2530107540146,2530107540173) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (86212387/134217728:ℚ) (4957999412836,4957999412862) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw38,pw55,![pw64,pw65,pw66,pw67]⟩

private def pw68 := cornerPower qLo qHi (68461577/134217728:ℚ) (3440453033648,3440453033676) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (57367543/134217728:ℚ) (2599687728662,2599687728689) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (65756151/134217728:ℚ) (3227469333183,3227469333210) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (76850185/134217728:ℚ) (4132164578024,4132164578052) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw15,pw55,![pw68,pw69,pw70,pw71]⟩

private def pw72 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw73 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap6Cap : ℚ := cornerSeparatedError qHi (-1/8:ℚ) (-1/16:ℚ) pw73.cert.values.hi

private theorem gap6 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentGapBound_rational_separated pw73 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_001111110 : CornerCheck form profiles criticalQ box_001111110 :=
  cornerCheck_leaf box_001111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt14 pt16 pt13 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_001111111 : RayRectangle := box_00111111.half true true

private def box_0011111110 : RayRectangle := box_001111111.half false false

private def pw74 := cornerPower qLo qHi (32377035/67108864:ℚ) (3149861892233,3149861892260) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (30537525/67108864:ℚ) (2870967860339,2870967860366) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (40765643/67108864:ℚ) (4538145932236,4538145932263) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw55,pw55,![pw74,pw75,pw75,pw76]⟩

private def pw77 := cornerPower qLo qHi (68157181/134217728:ℚ) (3416239332501,3416239332529) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (66060547/134217728:ℚ) (3251181481898,3251181481926) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (57671939/134217728:ℚ) (2621584790456,2621584790483) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (76545789/134217728:ℚ) (4106253413477,4106253413505) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw55,pw15,![pw77,pw78,pw79,pw80]⟩

private def gap7Cap : ℚ := pw72.cert.values.hi

private theorem gap7 : MomentGapBound criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentGapBound_rational_uniform pw72 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0011111110 : CornerCheck form profiles criticalQ box_0011111110 :=
  cornerCheck_leaf box_0011111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt16 pt15 pt18 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private def box_0011111111 : RayRectangle := box_001111111.half false true

private def pw81 := cornerPower qLo qHi (4491543/8388608:ℚ) (3715426264567,3715426264595) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (3897065/8388608:ℚ) (2966765145011,2966765145039) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw81,pw82,pw82,pw81]⟩

private theorem check_0011111111 : CornerCheck form profiles criticalQ box_0011111111 :=
  cornerCheck_leaf box_0011111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt18 pt19 pt17 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private theorem check_001111111 : CornerCheck form profiles criticalQ box_001111111 :=
  cornerCheck_split box_001111111 false check_0011111110 check_0011111111

private theorem check_00111111 : CornerCheck form profiles criticalQ box_00111111 :=
  cornerCheck_split box_00111111 true check_001111110 check_001111111

private theorem check_0011111 : CornerCheck form profiles criticalQ box_0011111 :=
  cornerCheck_split box_0011111 false check_00111110 check_00111111

private theorem check_001111 : CornerCheck form profiles criticalQ box_001111 :=
  cornerCheck_split box_001111 true check_0011110 check_0011111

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

private def pw83 := cornerPower qLo qHi (5884371/16777216:ℚ) (1900249388836,1900249388860) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (19281453/16777216:ℚ) (12467036065249,12467036065270) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (14272979/16777216:ℚ) (7739756205899,7739756205916) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw83,pw83,pw84,pw85]⟩

private def pw86 := cornerPower qLo qHi (4643741/8388608:ℚ) (3916939845481,3916939845508) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (449437/8388608:ℚ) (96711752868,96711752874) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (7939171/8388608:ℚ) (9164230993065,9164230993073) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw86,pw87,pw88,pw86]⟩

private def gap8Cap : ℚ := pw13.cert.values.hi

private theorem gap8 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentGapBound_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0100 : CornerCheck form profiles criticalQ box_0100 :=
  cornerCheck_leaf box_0100 qloPos qBounds.1 qBounds.2 qOne.le
    pt4 pt5 pt21 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_0101 : RayRectangle := box_010.half false true

private def pw89 := cornerPower qLo qHi (4795939/8388608:ℚ) (4122354630476,4122354630504) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (11981277/8388608:ℚ) (17594346081592,17594346081662) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw89,pw89,pw90,pw89]⟩

private def pw91 := cornerPower qLo qHi (12994989/16777216:ℚ) (6670493302666,6670493302687) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (4606381/16777216:ℚ) (1289037012658,1289037012679) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (20559443/16777216:ℚ) (13801892330099,13801892330132) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw91,pw92,pw93,pw92]⟩

private def gap9Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap9 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0101 : CornerCheck form profiles criticalQ box_0101 :=
  cornerCheck_leaf box_0101 qloPos qBounds.1 qBounds.2 qOne.le
    pt21 pt22 pt23 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private theorem check_010 : CornerCheck form profiles criticalQ box_010 :=
  cornerCheck_split box_010 false check_0100 check_0101

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def pw94 := cornerPower qLo qHi (21978075/33554432:ℚ) (5113837336437,5113837336463) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (3187749/33554432:ℚ) (239743633636,239743633645) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (28353573/33554432:ℚ) (7657244580577,7657244580594) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (13589467/33554432:ℚ) (2386860201416,2386860201442) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw94,pw95,pw96,pw97]⟩

private theorem check_01100 : CornerCheck form profiles criticalQ box_01100 :=
  cornerCheck_leaf box_01100 qloPos qBounds.1 qBounds.2 qOne.le
    pt5 pt9 pt22 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_01101 : RayRectangle := box_0110.half true true

private def box_011010 : RayRectangle := box_01101.half false false

private def box_0110100 : RayRectangle := box_011010.half true false

private def pw98 := cornerPower qLo qHi (2283821/4194304:ℚ) (3815692067987,3815692068015) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (861907/4194304:ℚ) (814356499960,814356499977) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (2959059/4194304:ℚ) (5752653653061,5752653653085) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw98,pw99,pw100,pw98]⟩

private def pw101 := cornerPower qLo qHi (39944247/67108864:ℚ) (4394073289987,4394073290014) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (18776009/67108864:ℚ) (1328115449613,1328115449634) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (43941833/67108864:ℚ) (5111197622272,5111197622298) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (31555639/67108864:ℚ) (3024148958336,3024148958364) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw13,pw38,![pw101,pw102,pw103,pw104]⟩

private def gap10Cap : ℚ := pw38.cert.values.hi

private theorem gap10 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentGapBound_rational_uniform pw38 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110100 : CornerCheck form profiles criticalQ box_0110100 :=
  cornerCheck_leaf box_0110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt9 pt13 pt26 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_0110101 : RayRectangle := box_011010.half true true

private def box_01101010 : RayRectangle := box_0110101.half false false

private def box_011010100 : RayRectangle := box_01101010.half true false

private def pw105 := cornerPower qLo qHi (9059185/16777216:ℚ) (3765435993869,3765435993896) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (5620879/16777216:ℚ) (1767162506419,1767162506443) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (9815183/16777216:ℚ) (4275497546633,4275497546660) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw38,pw38,![pw105,pw106,pw107,pw105]⟩

private def pw108 := cornerPower qLo qHi (75876591/134217728:ℚ) (4049500938704,4049500938732) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (49952529/134217728:ℚ) (2087618029694,2087618029719) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (75118353/134217728:ℚ) (3985550245025,3985550245052) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (67487983/134217728:ℚ) (3363229110059,3363229110086) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw38,pw55,![pw108,pw109,pw110,pw111]⟩

private def gap11Cap : ℚ := pw55.cert.values.hi

private theorem gap11 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentGapBound_rational_uniform pw55 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_011010100 : CornerCheck form profiles criticalQ box_011010100 :=
  cornerCheck_leaf box_011010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt13 pt17 pt28 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_011010101 : RayRectangle := box_01101010.half true true

private def box_0110101010 : RayRectangle := box_011010101.half false false

private def pw112 := cornerPower qLo qHi (18042271/33554432:ℚ) (3740400282357,3740400282385) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (13415009/33554432:ℚ) (2338476647730,2338476647755) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (17609313/33554432:ℚ) (3599139222717,3599139222745) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw55,pw55,![pw112,pw113,pw114,pw112]⟩

private def pw115 := cornerPower qLo qHi (75572195/134217728:ℚ) (4023782685838,4023782685866) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (58645533/134217728:ℚ) (2692075252193,2692075252220) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (67034141/134217728:ℚ) (3327452611059,3327452611087) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (67183587/134217728:ℚ) (3339217887153,3339217887181) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw55,pw15,![pw115,pw116,pw117,pw118]⟩

private def gap12Cap : ℚ := pw72.cert.values.hi

private theorem gap12 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentGapBound_rational_uniform pw72 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110101010 : CornerCheck form profiles criticalQ box_0110101010 :=
  cornerCheck_leaf box_0110101010 qloPos qBounds.1 qBounds.2 qOne.le
    pt17 pt20 pt30 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private def box_0110101011 : RayRectangle := box_011010101.half false true

private def pw119 := cornerPower qLo qHi (39639851/67108864:ℚ) (4341119030028,4341119030055) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (27469013/67108864:ℚ) (2427362666256,2427362666282) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (35857621/67108864:ℚ) (3703187654935,3703187654962) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (31251243/67108864:ℚ) (2978043170206,2978043170234) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw38,pw15,![pw119,pw120,pw121,pw122]⟩

private def gap13Cap : ℚ := cornerSeparatedError qHi (1/16:ℚ) (1/8:ℚ) pw73.cert.values.hi

private theorem gap13 : MomentGapBound criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentGapBound_rational_separated pw73 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110101011 : CornerCheck form profiles criticalQ box_0110101011 :=
  cornerCheck_leaf box_0110101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt30 pt31 pt29 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private theorem check_011010101 : CornerCheck form profiles criticalQ box_011010101 :=
  cornerCheck_split box_011010101 false check_0110101010 check_0110101011

private theorem check_01101010 : CornerCheck form profiles criticalQ box_01101010 :=
  cornerCheck_split box_01101010 true check_011010100 check_011010101

private def box_01101011 : RayRectangle := box_0110101.half false true

private def pw123 := cornerPower qLo qHi (21673679/33554432:ℚ) (5002035496585,5002035496611) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (11880753/33554432:ℚ) (1928994628012,1928994628036) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (20269361/33554432:ℚ) (4498172664956,4498172664983) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (13285071/33554432:ℚ) (2302678258446,2302678258472) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw13,pw15,![pw123,pw124,pw125,pw126]⟩

private def gap14Cap : ℚ := cornerSeparatedError qHi (1/8:ℚ) (1/4:ℚ) pw56.cert.values.hi

private theorem gap14 : MomentGapBound criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentGapBound_rational_separated pw56 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_01101011 : CornerCheck form profiles criticalQ box_01101011 :=
  cornerCheck_leaf box_01101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt28 pt32 pt27 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private theorem check_0110101 : CornerCheck form profiles criticalQ box_0110101 :=
  cornerCheck_split box_0110101 false check_01101010 check_01101011

private theorem check_011010 : CornerCheck form profiles criticalQ box_011010 :=
  cornerCheck_split box_011010 true check_0110100 check_0110101

private def box_011011 : RayRectangle := box_01101.half false true

private def box_0110110 : RayRectangle := box_011011.half true false

private def pw127 := cornerPower qLo qHi (47359261/67108864:ℚ) (5755411080195,5755411080220) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (11360995/67108864:ℚ) (598987485205,598987485220) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (53304035/67108864:ℚ) (6941804278663,6941804278683) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (22193437/67108864:ℚ) (1731162493181,1731162493204) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw3,pw38,![pw127,pw128,pw129,pw130]⟩

private def gap15Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (1/2:ℚ) pw39.cert.values.hi

private theorem gap15 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentGapBound_rational_separated pw39 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110110 : CornerCheck form profiles criticalQ box_0110110 :=
  cornerCheck_leaf box_0110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt26 pt27 pt25 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_0110111 : RayRectangle := box_011011.half true true

private def box_01101110 : RayRectangle := box_0110111.half false false

private def pw131 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (21825877/33554432:ℚ) (5057822403053,5057822403080) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (7534251/33554432:ℚ) (937171950635,937171950653) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (24311467/33554432:ℚ) (6000706246300,6000706246323) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (13437269/33554432:ℚ) (2344629789122,2344629789148) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw131,pw38,![pw132,pw133,pw134,pw135]⟩

private def pw136 := cornerPower qLo qHi (47054865/67108864:ℚ) (5696890120203,5696890120228) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (20053999/67108864:ℚ) (1474219384721,1474219384743) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (45219823/67108864:ℚ) (5348802325323,5348802325349) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (21889041/67108864:ℚ) (1693680543938,1693680543961) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw131,pw15,![pw136,pw137,pw138,pw139]⟩

private def gap16Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (3/8:ℚ) pw39.cert.values.hi

private theorem gap16 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentGapBound_rational_separated pw39 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_01101110 : CornerCheck form profiles criticalQ box_01101110 :=
  cornerCheck_leaf box_01101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt27 pt33 pt35 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_01101111 : RayRectangle := box_0110111.half false true

private def pw140 := cornerPower qLo qHi (12690593/16777216:ℚ) (6424544598046,6424544598068) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (4086623/16777216:ℚ) (1066239620782,1066239620801) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (12475231/16777216:ℚ) (6252602426039,6252602426062) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (4301985/16777216:ℚ) (1156661612531,1156661612550) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw140,pw141,pw142,pw143]⟩

private def pw144 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def gap17Cap : ℚ := cornerSeparatedError qHi (3/8:ℚ) (1/2:ℚ) pw144.cert.values.hi

private theorem gap17 : MomentGapBound criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentGapBound_rational_separated pw144 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_01101111 : CornerCheck form profiles criticalQ box_01101111 :=
  cornerCheck_leaf box_01101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt35 pt36 pt34 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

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

private def pw145 := cornerPower qLo qHi (29393089/33554432:ℚ) (8106945757420,8106945757435) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (4227265/33554432:ℚ) (374994092097,374994092108) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (37715775/33554432:ℚ) (12035760309974,12035760309992) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw145,pw146,pw147,pw146]⟩

private theorem check_01110 : CornerCheck form profiles criticalQ box_01110 :=
  cornerCheck_leaf box_01110 qloPos qBounds.1 qBounds.2 qOne.le
    pt22 pt25 pt24 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_01111 : RayRectangle := box_0111.half true true

private def box_011110 : RayRectangle := box_01111.half false false

private def pw148 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (12842791/16777216:ℚ) (6547092697249,6547092697270) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (259879/16777216:ℚ) (13530042724,13530042728) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (16517337/16777216:ℚ) (9755604071088,9755604071093) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (4454183/16777216:ℚ) (1222187764296,1222187764317) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw148,pw13,![pw149,pw150,pw151,pw152]⟩

private def pw153 := cornerPower qLo qHi (29088693/33554432:ℚ) (7974282510792,7974282510807) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (4465739/33554432:ℚ) (409072424886,409072424898) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (29631563/33554432:ℚ) (8211441901543,8211441901556) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (3922869/33554432:ℚ) (333106730999,333106731009) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw148,pw15,![pw153,pw154,pw155,pw156]⟩

private def gap18Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (3/4:ℚ) pw14.cert.values.hi

private theorem gap18 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_011110 : CornerCheck form profiles criticalQ box_011110 :=
  cornerCheck_leaf box_011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt25 pt37 pt39 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_011111 : RayRectangle := box_01111.half false true

private def pw157 := cornerPower qLo qHi (4099525/4194304:ℚ) (9644219429169,9644219429174) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (94779/4194304:ℚ) (24616963784,24616963788) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (4289083/4194304:ℚ) (10360514942046,10360514942051) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw157,pw158,pw159,pw158]⟩

private def pw160 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap19Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (1:ℚ) pw160.cert.values.hi

private theorem gap19 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentGapBound_rational_separated pw160 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_011111 : CornerCheck form profiles criticalQ box_011111 :=
  cornerCheck_leaf box_011111 qloPos qBounds.1 qBounds.2 qOne.le
    pt39 pt40 pt38 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private theorem check_01111 : CornerCheck form profiles criticalQ box_01111 :=
  cornerCheck_split box_01111 false check_011110 check_011111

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

private def pw161 := cornerPower qLo qHi (4971183/16777216:ℚ) (1454546063303,1454546063325) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (20194641/16777216:ℚ) (13415758226433,13415758226462) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (13359791/16777216:ℚ) (6969716963548,6969716963568) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw161,pw162,pw161,pw163]⟩

private def pw164 := cornerPower qLo qHi (4339345/8388608:ℚ) (3517868233343,3517868233371) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (8243567/8388608:ℚ) (9727345459498,9727345459503) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (145041/8388608:ℚ) (16105732590,16105732594) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw164,pw165,pw166,pw164]⟩

private theorem check_1000 : CornerCheck form profiles criticalQ box_1000 :=
  cornerCheck_leaf box_1000 qloPos qBounds.1 qBounds.2 qOne.le
    pt6 pt42 pt7 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap8Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private def box_1001 : RayRectangle := box_100.half false true

private def box_10010 : RayRectangle := box_1001.half true false

private def box_100100 : RayRectangle := box_10010.half false false

private def pw167 := cornerPower qLo qHi (13954269/33554432:ℚ) (2489209498061,2489209498088) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (27988771/33554432:ℚ) (7501683622022,7501683622040) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (2822947/33554432:ℚ) (197738189580,197738189588) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (22342877/33554432:ℚ) (5249023409985,5249023410011) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw167,pw168,pw169,pw170]⟩

private def pw171 := cornerPower qLo qHi (1103861/2097152:ℚ) (3616149306877,3616149306905) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (1517579/2097152:ℚ) (5988894818092,5988894818115) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (469003/2097152:ℚ) (931224395386,931224395404) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw171,pw172,pw173,pw171]⟩

private theorem check_100100 : CornerCheck form profiles criticalQ box_100100 :=
  cornerCheck_leaf box_100100 qloPos qBounds.1 qBounds.2 qOne.le
    pt7 pt44 pt11 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_100101 : RayRectangle := box_10010.half false true

private def box_1001010 : RayRectangle := box_100101.half true false

private def box_10010100 : RayRectangle := box_1001010.half false false

private def pw174 := cornerPower qLo qHi (31920441/67108864:ℚ) (3079747839927,3079747839954) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (43577031/67108864:ℚ) (5044106714206,5044106714232) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (18411207/67108864:ℚ) (1287449863163,1287449863183) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (40309049/67108864:ℚ) (4457847682325,4457847682352) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw13,pw38,![pw174,pw175,pw176,pw177]⟩

private def pw178 := cornerPower qLo qHi (8906987/16777216:ℚ) (3665663744093,3665663744121) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (9967381/16777216:ℚ) (4381052162146,4381052162174) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (5773077/16777216:ℚ) (1843601227749,1843601227773) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw38,pw38,![pw178,pw179,pw180,pw178]⟩

private theorem check_10010100 : CornerCheck form profiles criticalQ box_10010100 :=
  cornerCheck_leaf box_10010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt11 pt46 pt15 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_10010101 : RayRectangle := box_1001010.half false true

private def box_100101010 : RayRectangle := box_10010101.half true false

private def box_1001010100 : RayRectangle := box_100101010.half false false

private def pw181 := cornerPower qLo qHi (67852785/134217728:ℚ) (3392088807099,3392088807127) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (74753551/134217728:ℚ) (3954916456538,3954916456566) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (49587727/134217728:ℚ) (2063505644038,2063505644063) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (76241393/134217728:ℚ) (4080402453350,4080402453378) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw38,pw55,![pw181,pw182,pw183,pw184]⟩

private def pw185 := cornerPower qLo qHi (17890073/33554432:ℚ) (3690514048822,3690514048849) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (17761511/33554432:ℚ) (3648567940486,3648567940514) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (13567207/33554432:ℚ) (2380666353375,2380666353401) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw55,pw55,![pw185,pw186,pw187,pw185]⟩

private theorem check_1001010100 : CornerCheck form profiles criticalQ box_1001010100 :=
  cornerCheck_leaf box_1001010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt15 pt48 pt19 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_1001010101 : RayRectangle := box_100101010.half false true

private def box_10010101010 : RayRectangle := box_1001010101.half true false

private def box_100101010100 : RayRectangle := box_10010101010.half false false

private def pw188 := cornerPower qLo qHi (139717473/268435456:ℚ) (3552399673391,3552399673419) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (137106591/268435456:ℚ) (3447761306928,3447761306955) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (111940767/268435456:ℚ) (2500054393528,2500054393554) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (148106081/268435456:ℚ) (3896336962485,3896336962513) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw55,pw72,![pw188,pw189,pw190,pw191]⟩

private def pw192 := cornerPower qLo qHi (140021869/268435456:ℚ) (3564674223967,3564674223994) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (128413587/268435456:ℚ) (3107772360630,3107772360658) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (120024979/268435456:ℚ) (2792205950311,2792205950338) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (148410477/268435456:ℚ) (3909036925701,3909036925729) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw72,pw15,![pw192,pw193,pw194,pw195]⟩

private def pw196 := cornerPower qLo qHi (35856245/67108864:ℚ) (3702962424643,3702962424671) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (33349771/67108864:ℚ) (3301166609668,3301166609695) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (29155467/67108864:ℚ) (2667771687065,2667771687091) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw72,pw72,![pw196,pw197,pw198,pw196]⟩

private def pw199 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def pw200 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap20Cap : ℚ := cornerSeparatedError qHi (-1/16:ℚ) (-1/32:ℚ) pw200.cert.values.hi

private theorem gap20 : MomentGapBound criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentGapBound_rational_separated pw200 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap21Cap : ℚ := pw199.cert.values.hi

private theorem gap21 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentGapBound_rational_uniform pw199 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_100101010100 : CornerCheck form profiles criticalQ box_100101010100 :=
  cornerCheck_leaf box_100101010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt19 pt50 pt51 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private def box_100101010101 : RayRectangle := box_10010101010.half false true

private def pw201 := cornerPower qLo qHi (147132487/268435456:ℚ) (3855819342172,3855819342200) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (129691577/268435456:ℚ) (3156936139267,3156936139295) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (121302969/268435456:ℚ) (2839474326049,2839474326076) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (138743879/268435456:ℚ) (3513245227323,3513245227351) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw15,pw72,![pw201,pw202,pw203,pw204]⟩

private def gap22Cap : ℚ := pw199.cert.values.hi

private theorem gap22 : MomentGapBound criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentGapBound_rational_uniform pw199 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_100101010101 : CornerCheck form profiles criticalQ box_100101010101 :=
  cornerCheck_leaf box_100101010101 qloPos qBounds.1 qBounds.2 qOne.le
    pt51 pt52 pt20 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_10010101010 : CornerCheck form profiles criticalQ box_10010101010 :=
  cornerCheck_split box_10010101010 false check_100101010100 check_100101010101

private def box_10010101011 : RayRectangle := box_1001010101.half true true

private def box_100101010110 : RayRectangle := box_10010101011.half false false

private def pw205 := cornerPower qLo qHi (146828091/268435456:ℚ) (3843183532168,3843183532196) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (138384581/268435456:ℚ) (3498836048332,3498836048360) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (113218757/268435456:ℚ) (2545443654924,2545443654951) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (138439483/268435456:ℚ) (3501036406780,3501036406808) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw72,pw55,![pw205,pw206,pw207,pw208]⟩

private def gap23Cap : ℚ := cornerSeparatedError qHi (1/32:ℚ) (1/16:ℚ) pw200.cert.values.hi

private theorem gap23 : MomentGapBound criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentGapBound_rational_separated pw200 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_100101010110 : CornerCheck form profiles criticalQ box_100101010110 :=
  cornerCheck_leaf box_100101010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt50 pt49 pt52 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private def box_100101010111 : RayRectangle := box_10010101011.half false true

private def pw209 := cornerPower qLo qHi (75267799/134217728:ℚ) (3998124958097,3998124958125) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (67338537/134217728:ℚ) (3351432646421,3351432646449) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (58949929/134217728:ℚ) (2714255608775,2714255608802) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (66879191/134217728:ℚ) (3315270218369,3315270218397) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw15,pw55,![pw209,pw210,pw211,pw212]⟩

private theorem check_100101010111 : CornerCheck form profiles criticalQ box_100101010111 :=
  cornerCheck_leaf box_100101010111 qloPos qBounds.1 qBounds.2 qOne.le
    pt52 pt54 pt53 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_10010101011 : CornerCheck form profiles criticalQ box_10010101011 :=
  cornerCheck_split box_10010101011 false check_100101010110 check_100101010111

private theorem check_1001010101 : CornerCheck form profiles criticalQ box_1001010101 :=
  cornerCheck_split box_1001010101 true check_10010101010 check_10010101011

private theorem check_100101010 : CornerCheck form profiles criticalQ box_100101010 :=
  cornerCheck_split box_100101010 false check_1001010100 check_1001010101

private def box_100101011 : RayRectangle := box_10010101.half true true

private def box_1001010110 : RayRectangle := box_100101011.half false false

private def pw213 := cornerPower qLo qHi (74963403/134217728:ℚ) (3972527856951,3972527856978) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (76031541/134217728:ℚ) (4062615794285,4062615794313) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (50865717/134217728:ℚ) (2148429132253,2148429132278) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (66574795/134217728:ℚ) (3291386223603,3291386223630) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw55,pw38,![pw213,pw214,pw215,pw216]⟩

private theorem check_1001010110 : CornerCheck form profiles criticalQ box_1001010110 :=
  cornerCheck_leaf box_1001010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt48 pt47 pt49 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_1001010111 : RayRectangle := box_100101011.half false true

private def box_10010101110 : RayRectangle := box_1001010111.half false false

private def pw217 := cornerPower qLo qHi (153634313/268435456:ℚ) (4129350177281,4129350177308) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (148355575/268435456:ℚ) (3906745185548,3906745185576) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (106412535/268435456:ℚ) (2307211630845,2307211630871) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (128468489/268435456:ℚ) (3109878560979,3109878561007) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw72,pw38,![pw217,pw218,pw219,pw220]⟩

private theorem check_10010101110 : CornerCheck form profiles criticalQ box_10010101110 :=
  cornerCheck_leaf box_10010101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt49 pt56 pt54 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_10010101111 : RayRectangle := box_1001010111.half false true

private def pw221 := cornerPower qLo qHi (39335455/67108864:ℚ) (4288402106180,4288402106207) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (36162017/67108864:ℚ) (3753136779931,3753136779959) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (27773409/67108864:ℚ) (2470133993167,2470133993193) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (30946847/67108864:ℚ) (2932199335039,2932199335066) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw15,pw38,![pw221,pw222,pw223,pw224]⟩

private theorem check_10010101111 : CornerCheck form profiles criticalQ box_10010101111 :=
  cornerCheck_leaf box_10010101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt54 pt57 pt55 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_1001010111 : CornerCheck form profiles criticalQ box_1001010111 :=
  cornerCheck_split box_1001010111 false check_10010101110 check_10010101111

private theorem check_100101011 : CornerCheck form profiles criticalQ box_100101011 :=
  cornerCheck_split box_100101011 false check_1001010110 check_1001010111

private theorem check_10010101 : CornerCheck form profiles criticalQ box_10010101 :=
  cornerCheck_split box_10010101 true check_100101010 check_100101011

private theorem check_1001010 : CornerCheck form profiles criticalQ box_1001010 :=
  cornerCheck_split box_1001010 false check_10010100 check_10010101

private def box_1001011 : RayRectangle := box_100101.half true true

private def box_10010110 : RayRectangle := box_1001011.half false false

private def pw225 := cornerPower qLo qHi (39031059/67108864:ℚ) (4235923278999,4235923279027) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (44855021/67108864:ℚ) (5280572101071,5280572101097) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (19689197/67108864:ℚ) (1431941368193,1431941368215) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (30642451/67108864:ℚ) (2886618519180,2886618519207) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw38,pw13,![pw225,pw226,pw227,pw228]⟩

private theorem check_10010110 : CornerCheck form profiles criticalQ box_10010110 :=
  cornerCheck_leaf box_10010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt46 pt45 pt47 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_10010111 : RayRectangle := box_1001011.half false true

private def box_100101110 : RayRectangle := box_10010111.half false false

private def pw229 := cornerPower qLo qHi (81769625/134217728:ℚ) (4559190464846,4559190464873) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (86002535/134217728:ℚ) (4938885064302,4938885064328) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (44059495/134217728:ℚ) (1710968870265,1710968870288) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (56603801/134217728:ℚ) (2545046169547,2545046169573) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw55,pw13,![pw229,pw230,pw231,pw232]⟩

private theorem check_100101110 : CornerCheck form profiles criticalQ box_100101110 :=
  cornerCheck_leaf box_100101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt47 pt59 pt56 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_100101111 : RayRectangle := box_10010111.half false true

private def pw233 := cornerPower qLo qHi (21369283/33554432:ℚ) (4891148423943,4891148423969) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (20573757/33554432:ℚ) (4605708563473,4605708563500) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (12185149/33554432:ℚ) (2007912606308,2007912606333) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (12980675/33554432:ℚ) (2219617150159,2219617150185) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw15,pw13,![pw233,pw234,pw235,pw236]⟩

private theorem check_100101111 : CornerCheck form profiles criticalQ box_100101111 :=
  cornerCheck_leaf box_100101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt56 pt60 pt58 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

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

private def pw237 := cornerPower qLo qHi (21064887/33554432:ℚ) (4781181504528,4781181504555) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (29266761/33554432:ℚ) (8051790863841,8051790863855) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (4100937/33554432:ℚ) (357388326829,357388326840) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (12676279/33554432:ℚ) (2137687712668,2137687712693) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw237,pw238,pw239,pw240]⟩

private theorem check_100110 : CornerCheck form profiles criticalQ box_100110 :=
  cornerCheck_leaf box_100110 qloPos qBounds.1 qBounds.2 qOne.le
    pt44 pt43 pt45 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_100111 : RayRectangle := box_10011.half false true

private def box_1001110 : RayRectangle := box_100111.half false false

private def pw241 := cornerPower qLo qHi (45837281/67108864:ℚ) (5465022586698,5465022586723) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (54826015/67108864:ℚ) (7258569835256,7258569835275) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (12882975/67108864:ℚ) (731065647060,731065647076) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (20671457/67108864:ℚ) (1546807364831,1546807364854) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw38,pw3,![pw241,pw242,pw243,pw244]⟩

private theorem check_1001110 : CornerCheck form profiles criticalQ box_1001110 :=
  cornerCheck_leaf box_1001110 qloPos qBounds.1 qBounds.2 qOne.le
    pt45 pt62 pt59 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_1001111 : RayRectangle := box_100111.half false true

private def box_10011110 : RayRectangle := box_1001111.half true false

private def box_100111100 : RayRectangle := box_10011110.half false false

private def pw245 := cornerPower qLo qHi (21217085/33554432:ℚ) (4836049604216,4836049604242) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (24920259/33554432:ℚ) (6240610264209,6240610264232) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (8143043/33554432:ℚ) (1060001418813,1060001418832) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (12828477/33554432:ℚ) (2178510281265,2178510281290) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw38,pw131,![pw245,pw246,pw247,pw248]⟩

private def pw249 := cornerPower qLo qHi (88575847/134217728:ℚ) (5175149217925,5175149217951) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (95973529/134217728:ℚ) (5876745299636,5876745299660) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (37253273/134217728:ℚ) (1311408030830,1311408030851) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (46632807/134217728:ℚ) (1872038049618,1872038049642) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw55,pw131,![pw249,pw250,pw251,pw252]⟩

private theorem check_100111100 : CornerCheck form profiles criticalQ box_100111100 :=
  cornerCheck_leaf box_100111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt59 pt64 pt60 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_100111101 : RayRectangle := box_10011110.half false true

private def pw253 := cornerPower qLo qHi (46141677/67108864:ℚ) (5522655820665,5522655820690) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (46133011/67108864:ℚ) (5521011947061,5521011947086) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (20967187/67108864:ℚ) (1582027367053,1582027367076) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (20975853/67108864:ℚ) (1583063854373,1583063854396) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw15,pw131,![pw253,pw254,pw255,pw256]⟩

private theorem check_100111101 : CornerCheck form profiles criticalQ box_100111101 :=
  cornerCheck_leaf box_100111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt60 pt65 pt61 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_10011110 : CornerCheck form profiles criticalQ box_10011110 :=
  cornerCheck_split box_10011110 false check_100111100 check_100111101

private def box_10011111 : RayRectangle := box_1001111.half true true

private def box_100111110 : RayRectangle := box_10011111.half false false

private def pw257 := cornerPower qLo qHi (95382069/134217728:ℚ) (5819446491480,5819446491504) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (105944523/134217728:ℚ) (6873447600751,6873447600772) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (30447051/134217728:ℚ) (952499358818,952499358836) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (36661813/134217728:ℚ) (1278561319590,1278561319611) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw55,pw3,![pw257,pw258,pw259,pw260]⟩

private theorem check_100111110 : CornerCheck form profiles criticalQ box_100111110 :=
  cornerCheck_leaf box_100111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt64 pt63 pt65 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_100111111 : RayRectangle := box_10011111.half false true

private def box_1001111110 : RayRectangle := box_100111111.half false false

private def pw261 := cornerPower qLo qHi (180859201/268435456:ℚ) (5347860708662,5347860708688) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (188239551/268435456:ℚ) (5697853965702,5697853965727) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (79187647/268435456:ℚ) (1444377497611,1444377497633) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (88584513/268435456:ℚ) (1725317247083,1725317247107) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw72,pw131,![pw261,pw262,pw263,pw264]⟩

private def pw265 := cornerPower qLo qHi (194471645/268435456:ℚ) (5999723800415,5999723800439) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (208181539/268435456:ℚ) (6683806105198,6683806105219) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (65575203/268435456:ℚ) (1071134680932,1071134680951) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (68642525/268435456:ℚ) (1151625581310,1151625581330) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw72,pw3,![pw265,pw266,pw267,pw268]⟩

private theorem check_1001111110 : CornerCheck form profiles criticalQ box_1001111110 :=
  cornerCheck_leaf box_1001111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt65 pt67 pt68 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_1001111111 : RayRectangle := box_100111111.half false true

private def pw269 := cornerPower qLo qHi (12386197/16777216:ℚ) (6182022905595,6182022905618) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (12779627/16777216:ℚ) (6496130037615,6496130037637) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (4391019/16777216:ℚ) (1194831934792,1194831934812) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (3997589/16777216:ℚ) (1029656530202,1029656530221) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw269,pw270,pw271,pw272]⟩

private theorem check_1001111111 : CornerCheck form profiles criticalQ box_1001111111 :=
  cornerCheck_leaf box_1001111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt68 pt69 pt66 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_100111111 : CornerCheck form profiles criticalQ box_100111111 :=
  cornerCheck_split box_100111111 false check_1001111110 check_1001111111

private theorem check_10011111 : CornerCheck form profiles criticalQ box_10011111 :=
  cornerCheck_split box_10011111 false check_100111110 check_100111111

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

private def pw273 := cornerPower qLo qHi (4187147/8388608:ℚ) (3324322768891,3324322768919) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (12590069/8388608:ℚ) (19032220046953,19032220047038) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw273,pw274,pw273,pw273]⟩

private def pw275 := cornerPower qLo qHi (12081801/16777216:ℚ) (5942962936694,5942962936718) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (21472631/16777216:ℚ) (14786081134555,14786081134597) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (3693193/16777216:ℚ) (908188063979,908188063996) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw275,pw276,pw277,pw277]⟩

private theorem check_1010 : CornerCheck form profiles criticalQ box_1010 :=
  cornerCheck_leaf box_1010 qloPos qBounds.1 qBounds.2 qOne.le
    pt42 pt71 pt43 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_1011 : RayRectangle := box_101.half false true

private def box_10110 : RayRectangle := box_1011.half false false

private def pw278 := cornerPower qLo qHi (27871109/33554432:ℚ) (7451761216806,7451761216824) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (39237755/33554432:ℚ) (12814597008775,12814597008800) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (2705285/33554432:ℚ) (184835366285,184835366293) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw278,pw279,pw280,pw280]⟩

private theorem check_10110 : CornerCheck form profiles criticalQ box_10110 :=
  cornerCheck_leaf box_10110 qloPos qBounds.1 qBounds.2 qOne.le
    pt43 pt72 pt62 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_10111 : RayRectangle := box_1011.half false true

private def box_101110 : RayRectangle := box_10111.half true false

private def box_1011100 : RayRectangle := box_101110.half false false

private def pw281 := cornerPower qLo qHi (12233999/16777216:ℚ) (6062057989098,6062057989122) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (17126129/16777216:ℚ) (10331621303007,10331621303012) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (348913/16777216:ℚ) (21581852649,21581852653) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (3845391/16777216:ℚ) (968219126224,968219126242) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw13,pw148,![pw281,pw282,pw283,pw284]⟩

private def pw285 := cornerPower qLo qHi (52643503/67108864:ℚ) (6805958698720,6805958698741) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (64797009/67108864:ℚ) (9459519143132,9459519143138) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (6076753/67108864:ℚ) (222183833264,222183833273) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (10700463/67108864:ℚ) (544736972316,544736972329) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw38,pw148,![pw285,pw286,pw287,pw288]⟩

private theorem check_1011100 : CornerCheck form profiles criticalQ box_1011100 :=
  cornerCheck_leaf box_1011100 qloPos qBounds.1 qBounds.2 qOne.le
    pt62 pt74 pt63 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_1011101 : RayRectangle := box_101110.half false true

private def box_10111010 : RayRectangle := box_1011101.half true false

private def box_101110100 : RayRectangle := box_10111010.half false false

private def pw289 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (6155049/8388608:ℚ) (6121931994435,6121931994458) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (7476439/8388608:ℚ) (8332198961682,8332198961695) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (1184983/8388608:ℚ) (449590464617,449590464630) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (1960745/8388608:ℚ) (998763469622,998763469640) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw38,pw289,![pw290,pw291,pw292,pw293]⟩

private def pw294 := cornerPower qLo qHi (102188291/134217728:ℚ) (6491223706682,6491223706704) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (115915517/134217728:ℚ) (7926621518671,7926621518686) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (23640829/134217728:ℚ) (637830081418,637830081433) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (26690819/134217728:ℚ) (773092128107,773092128124) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw55,pw289,![pw294,pw295,pw296,pw297]⟩

private def gap24Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (5/8:ℚ) pw14.cert.values.hi

private theorem gap24 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_101110100 : CornerCheck form profiles criticalQ box_101110100 :=
  cornerCheck_leaf box_101110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt63 pt76 pt67 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_101110101 : RayRectangle := box_10111010.half false true

private def box_1011101010 : RayRectangle := box_101110101.half false false

private def pw298 := cornerPower qLo qHi (208084089/268435456:ℚ) (6678847917136,6678847917157) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (228123527/268435456:ℚ) (7726646002454,7726646002471) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (51962759/268435456:ℚ) (740777316795,740777316811) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (48700537/268435456:ℚ) (668432541555,668432541570) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw72,pw289,![pw298,pw299,pw300,pw301]⟩

private theorem check_1011101010 : CornerCheck form profiles criticalQ box_1011101010 :=
  cornerCheck_leaf box_1011101010 qloPos qBounds.1 qBounds.2 qOne.le
    pt67 pt77 pt69 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_1011101011 : RayRectangle := box_101110101.half false true

private def pw302 := cornerPower qLo qHi (52947899/67108864:ℚ) (6868437937557,6868437937577) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (56104005/67108864:ℚ) (7528562688041,7528562688059) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (14160965/67108864:ℚ) (849300505839,849300505856) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (11004859/67108864:ℚ) (569501310435,569501310449) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw15,pw289,![pw302,pw303,pw304,pw305]⟩

private theorem check_1011101011 : CornerCheck form profiles criticalQ box_1011101011 :=
  cornerCheck_leaf box_1011101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt69 pt78 pt70 pt79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private theorem check_101110101 : CornerCheck form profiles criticalQ box_101110101 :=
  cornerCheck_split box_101110101 false check_1011101010 check_1011101011

private theorem check_10111010 : CornerCheck form profiles criticalQ box_10111010 :=
  cornerCheck_split box_10111010 false check_101110100 check_101110101

private def box_10111011 : RayRectangle := box_1011101.half true true

private def box_101110110 : RayRectangle := box_10111011.half false false

private def pw306 := cornerPower qLo qHi (108994513/134217728:ℚ) (7189705021455,7189705021474) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (125886511/134217728:ℚ) (9034193878547,9034193878556) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (16834607/134217728:ℚ) (372380449791,372380449802) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (16719825/134217728:ℚ) (368364309144,368364309155) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw55,pw148,![pw306,pw307,pw308,pw309]⟩

private def pw310 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def gap25Cap : ℚ := cornerSeparatedError qHi (5/8:ℚ) (3/4:ℚ) pw310.cert.values.hi

private theorem gap25 : MomentGapBound criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentGapBound_rational_separated pw310 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_101110110 : CornerCheck form profiles criticalQ box_101110110 :=
  cornerCheck_leaf box_101110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt76 pt75 pt77 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap25Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private def box_101110111 : RayRectangle := box_10111011.half false true

private def pw311 := cornerPower qLo qHi (28175505/33554432:ℚ) (7581164593686,7581164593703) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (30544751/33554432:ℚ) (8616134029016,8616134029028) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (5378927/33554432:ℚ) (549374935595,549374935609) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (3009681/33554432:ℚ) (218867174679,218867174688) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw15,pw148,![pw311,pw312,pw313,pw314]⟩

private theorem check_101110111 : CornerCheck form profiles criticalQ box_101110111 :=
  cornerCheck_leaf box_101110111 qloPos qBounds.1 qBounds.2 qOne.le
    pt77 pt80 pt79 pt81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap25Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private theorem check_10111011 : CornerCheck form profiles criticalQ box_10111011 :=
  cornerCheck_split box_10111011 false check_101110110 check_101110111

private theorem check_1011101 : CornerCheck form profiles criticalQ box_1011101 :=
  cornerCheck_split box_1011101 true check_10111010 check_10111011

private theorem check_101110 : CornerCheck form profiles criticalQ box_101110 :=
  cornerCheck_split box_101110 false check_1011100 check_1011101

private def box_101111 : RayRectangle := box_10111.half true true

private def box_1011110 : RayRectangle := box_101111.half false false

private def pw315 := cornerPower qLo qHi (59449725/67108864:ℚ) (8252458795085,8252458795098) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (74768003/67108864:ℚ) (11868385155007,11868385155024) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (729469/67108864:ℚ) (7717797173,7717797177) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw38,pw0,![pw315,pw316,pw317,pw317]⟩

private theorem check_1011110 : CornerCheck form profiles criticalQ box_1011110 :=
  cornerCheck_leaf box_1011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt74 pt73 pt75 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private def box_1011111 : RayRectangle := box_101111.half false true

private def box_10111110 : RayRectangle := box_1011111.half false false

private def pw318 := cornerPower qLo qHi (122606957/134217728:ℚ) (8664016373780,8664016373792) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (145828499/134217728:ℚ) (11405391498299,11405391498312) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (3222163/134217728:ℚ) (27095418875,27095418879) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw55,pw0,![pw318,pw319,pw320,pw320]⟩

private theorem check_10111110 : CornerCheck form profiles criticalQ box_10111110 :=
  cornerCheck_leaf box_10111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt75 pt82 pt80 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private def box_10111111 : RayRectangle := box_1011111.half false true

private def pw321 := cornerPower qLo qHi (3947327/4194304:ℚ) (9082919420184,9082919420193) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (4441281/4194304:ℚ) (10949233023920,10949233023930) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (246977/4194304:ℚ) (112328703264,112328703270) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw321,pw322,pw323,pw323]⟩

private theorem check_10111111 : CornerCheck form profiles criticalQ box_10111111 :=
  cornerCheck_leaf box_10111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt80 pt83 pt81 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_1011111 : CornerCheck form profiles criticalQ box_1011111 :=
  cornerCheck_split box_1011111 false check_10111110 check_10111111

private theorem check_101111 : CornerCheck form profiles criticalQ box_101111 :=
  cornerCheck_split box_101111 false check_1011110 check_1011111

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

private def box_110000000000 : RayRectangle := box_11000000000.half false false

private def pw324 := cornerPower qLo qHi (147436883/268435456:ℚ) (3868470453342,3868470453370) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (120998573/268435456:ℚ) (2828189224523,2828189224550) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (129387181/268435456:ℚ) (3145200314227,3145200314254) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (139048275/268435456:ℚ) (3525469726412,3525469726440) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw72,pw15,![pw324,pw325,pw326,pw327]⟩

private def pw328 := cornerPower qLo qHi (75419997/134217728:ℚ) (4010946249999,4010946250027) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (62992035/134217728:ℚ) (3015097720806,3015097720833) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (67031389/134217728:ℚ) (3327236101021,3327236101048) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw72,pw72,![pw328,pw329,pw329,pw330]⟩

private theorem check_110000000000 : CornerCheck form profiles criticalQ box_110000000000 :=
  cornerCheck_leaf box_110000000000 qloPos qBounds.1 qBounds.2 qOne.le
    pt20 pt53 pt85 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private def box_110000000001 : RayRectangle := box_11000000000.half false true

private def pw331 := cornerPower qLo qHi (154547501/268435456:ℚ) (4168319819357,4168319819384) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (122276563/268435456:ℚ) (2875680328671,2875680328698) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (130665171/268435456:ℚ) (3194580717529,3194580717556) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (129381677/268435456:ℚ) (3144988258955,3144988258983) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw55,pw72,![pw331,pw332,pw333,pw334]⟩

private theorem check_110000000001 : CornerCheck form profiles criticalQ box_110000000001 :=
  cornerCheck_leaf box_110000000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt85 pt86 pt31 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_11000000000 : CornerCheck form profiles criticalQ box_11000000000 :=
  cornerCheck_split box_11000000000 false check_110000000000 check_110000000001

private def box_11000000001 : RayRectangle := box_1100000000.half true true

private def box_110000000010 : RayRectangle := box_11000000001.half false false

private def pw335 := cornerPower qLo qHi (154243105/268435456:ℚ) (4155314930205,4155314930232) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (130969567/268435456:ℚ) (3206384132415,3206384132443) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (122580959/268435456:ℚ) (2887034914681,2887034914708) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (129077281/268435456:ℚ) (3133268865418,3133268865446) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw72,pw55,![pw335,pw336,pw337,pw338]⟩

private theorem check_110000000010 : CornerCheck form profiles criticalQ box_110000000010 :=
  cornerCheck_leaf box_110000000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt53 pt55 pt86 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private def box_110000000011 : RayRectangle := box_11000000001.half false true

private def pw339 := cornerPower qLo qHi (39487653/67108864:ℚ) (4314730853750,4314730853777) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (31815515/67108864:ℚ) (3063717953131,3063717953159) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (31099045/67108864:ℚ) (2955088442202,2955088442229) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw55,pw55,![pw339,pw340,pw340,pw341]⟩

private theorem check_110000000011 : CornerCheck form profiles criticalQ box_110000000011 :=
  cornerCheck_leaf box_110000000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt86 pt88 pt87 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_11000000001 : CornerCheck form profiles criticalQ box_11000000001 :=
  cornerCheck_split box_11000000001 false check_110000000010 check_110000000011

private theorem check_1100000000 : CornerCheck form profiles criticalQ box_1100000000 :=
  cornerCheck_split box_1100000000 true check_11000000000 check_11000000001

private def box_1100000001 : RayRectangle := box_110000000.half false true

private def pw342 := cornerPower qLo qHi (82682813/134217728:ℚ) (4640153913451,4640153913478) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (59923523/134217728:ℚ) (2785648078615,2785648078642) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (68312131/134217728:ℚ) (3428557208597,3428557208624) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (57516989/134217728:ℚ) (2610429820945,2610429820972) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw38,pw55,![pw342,pw343,pw344,pw345]⟩

private theorem check_1100000001 : CornerCheck form profiles criticalQ box_1100000001 :=
  cornerCheck_leaf box_1100000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt31 pt89 pt32 pt90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_110000000 : CornerCheck form profiles criticalQ box_110000000 :=
  cornerCheck_split box_110000000 false check_1100000000 check_1100000001

private def box_110000001 : RayRectangle := box_11000000.half true true

private def box_1100000010 : RayRectangle := box_110000001.half false false

private def box_11000000100 : RayRectangle := box_1100000010.half false false

private def pw346 := cornerPower qLo qHi (161049327/268435456:ℚ) (4449661683658,4449661683685) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (140940561/268435456:ℚ) (3601814468192,3601814468220) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (115774737/268435456:ℚ) (2637122875799,2637122875826) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (119106287/268435456:ℚ) (2758408000627,2758408000653) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw72,pw38,![pw346,pw347,pw348,pw349]⟩

private theorem check_11000000100 : CornerCheck form profiles criticalQ box_11000000100 :=
  cornerCheck_leaf box_11000000100 qloPos qBounds.1 qBounds.2 qOne.le
    pt55 pt58 pt88 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_11000000101 : RayRectangle := box_1100000010.half false true

private def pw350 := cornerPower qLo qHi (82378417/134217728:ℚ) (4613107670136,4613107670163) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (68616527/134217728:ℚ) (3452803023897,3452803023925) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (60227919/134217728:ℚ) (2808109185629,2808109185656) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (57212593/134217728:ℚ) (2588567284015,2588567284041) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw55,pw38,![pw350,pw351,pw352,pw353]⟩

private theorem check_11000000101 : CornerCheck form profiles criticalQ box_11000000101 :=
  cornerCheck_leaf box_11000000101 qloPos qBounds.1 qBounds.2 qOne.le
    pt88 pt91 pt89 pt92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_1100000010 : CornerCheck form profiles criticalQ box_1100000010 :=
  cornerCheck_split box_1100000010 false check_11000000100 check_11000000101

private def box_1100000011 : RayRectangle := box_110000001.half false true

private def pw354 := cornerPower qLo qHi (21521481/33554432:ℚ) (4946477280263,4946477280290) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (16227255/33554432:ℚ) (3161816594391,3161816594418) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (13132873/33554432:ℚ) (2261006931041,2261006931067) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw38,pw38,![pw354,pw355,pw355,pw356]⟩

private theorem check_1100000011 : CornerCheck form profiles criticalQ box_1100000011 :=
  cornerCheck_leaf box_1100000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt89 pt92 pt90 pt93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_110000001 : CornerCheck form profiles criticalQ box_110000001 :=
  cornerCheck_split box_110000001 false check_1100000010 check_1100000011

private theorem check_11000000 : CornerCheck form profiles criticalQ box_11000000 :=
  cornerCheck_split box_11000000 true check_110000000 check_110000001

private def box_11000001 : RayRectangle := box_1100000.half false true

private def box_110000010 : RayRectangle := box_11000001.half true false

private def box_1100000100 : RayRectangle := box_110000010.half false false

private def pw357 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (82987209/134217728:ℚ) (4667258464625,4667258464652) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (51230519/134217728:ℚ) (2172901793685,2172901793710) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (76396343/134217728:ℚ) (4093554118921,4093554118948) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (57821385/134217728:ℚ) (2632360144691,2632360144717) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw357,pw15,![pw358,pw359,pw360,pw361]⟩

private def pw362 := cornerPower qLo qHi (5399395/8388608:ℚ) (4974227760447,4974227760473) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (3513501/8388608:ℚ) (2517466557774,2517466557800) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (4562077/8388608:ℚ) (3808326425942,3808326425970) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (3302243/8388608:ℚ) (2281807485895,2281807485921) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw357,pw55,![pw362,pw363,pw364,pw365]⟩

private def gap26Cap : ℚ := cornerSeparatedError qHi (1/8:ℚ) (3/16:ℚ) pw56.cert.values.hi

private theorem gap26 : MomentGapBound criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentGapBound_rational_separated pw56 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1100000100 : CornerCheck form profiles criticalQ box_1100000100 :=
  cornerCheck_leaf box_1100000100 qloPos qBounds.1 qBounds.2 qOne.le
    pt32 pt90 pt94 pt95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap26Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_1100000101 : RayRectangle := box_110000010.half false true

private def pw366 := cornerPower qLo qHi (90097827/134217728:ℚ) (5316796260447,5316796260473) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (52508509/134217728:ℚ) (2259439269566,2259439269592) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (77674333/134217728:ℚ) (4202620087595,4202620087623) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (48154787/134217728:ℚ) (1969797505241,1969797505266) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw13,pw55,![pw366,pw367,pw368,pw369]⟩

private def pw370 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def gap27Cap : ℚ := cornerSeparatedError qHi (3/16:ℚ) (1/4:ℚ) pw370.cert.values.hi

private theorem gap27 : MomentGapBound criticalQ ((3/16:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentGapBound_rational_separated pw370 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1100000101 : CornerCheck form profiles criticalQ box_1100000101 :=
  cornerCheck_leaf box_1100000101 qloPos qBounds.1 qBounds.2 qOne.le
    pt94 pt95 pt33 pt96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_110000010 : CornerCheck form profiles criticalQ box_110000010 :=
  cornerCheck_split box_110000010 false check_1100000100 check_1100000101

private def box_110000011 : RayRectangle := box_11000001.half true true

private def box_1100000110 : RayRectangle := box_110000011.half false false

private def pw371 := cornerPower qLo qHi (89793431/134217728:ℚ) (5288354002328,5288354002354) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (61201513/134217728:ℚ) (2880395648862,2880395648889) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (69590121/134217728:ℚ) (3530774370389,3530774370416) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (47850391/134217728:ℚ) (1950098891534,1950098891559) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw357,pw38,![pw371,pw372,pw373,pw374]⟩

private theorem check_1100000110 : CornerCheck form profiles criticalQ box_1100000110 :=
  cornerCheck_leaf box_1100000110 qloPos qBounds.1 qBounds.2 qOne.le
    pt90 pt93 pt95 pt97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap26Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_1100000111 : RayRectangle := box_110000011.half false true

private def pw375 := cornerPower qLo qHi (46750469/67108864:ℚ) (5638590191914,5638590191939) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (28747003/67108864:ℚ) (2608776752539,2608776752566) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (37135611/67108864:ℚ) (3914547571130,3914547571158) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (21584645/67108864:ℚ) (1656502268295,1656502268319) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw13,pw38,![pw375,pw376,pw377,pw378]⟩

private theorem check_1100000111 : CornerCheck form profiles criticalQ box_1100000111 :=
  cornerCheck_leaf box_1100000111 qloPos qBounds.1 qBounds.2 qOne.le
    pt95 pt97 pt96 pt98 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_110000011 : CornerCheck form profiles criticalQ box_110000011 :=
  cornerCheck_split box_110000011 false check_1100000110 check_1100000111

private theorem check_11000001 : CornerCheck form profiles criticalQ box_11000001 :=
  cornerCheck_split box_11000001 true check_110000010 check_110000011

private theorem check_1100000 : CornerCheck form profiles criticalQ box_1100000 :=
  cornerCheck_split box_1100000 false check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half true true

private def box_11000010 : RayRectangle := box_1100001.half false false

private def box_110000100 : RayRectangle := box_11000010.half false false

private def box_1100001000 : RayRectangle := box_110000100.half true false

private def pw379 := cornerPower qLo qHi (82074021/134217728:ℚ) (4586119824003,4586119824030) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (77309531/134217728:ℚ) (4171379339008,4171379339036) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (52143707/134217728:ℚ) (2234610056901,2234610056927) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (56908197/134217728:ℚ) (2566772683354,2566772683381) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw15,pw357,![pw379,pw380,pw381,pw382]⟩

private def pw383 := cornerPower qLo qHi (10722691/16777216:ℚ) (4918784139975,4918784140002) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (9200253/16777216:ℚ) (3858792139252,3858792139280) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (7103101/16777216:ℚ) (2560813947524,2560813947551) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (6528387/16777216:ℚ) (2240276762471,2240276762497) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw55,pw357,![pw383,pw384,pw385,pw386]⟩

private theorem check_1100001000 : CornerCheck form profiles criticalQ box_1100001000 :=
  cornerCheck_leaf box_1100001000 qloPos qBounds.1 qBounds.2 qOne.le
    pt58 pt99 pt92 pt100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private def box_1100001001 : RayRectangle := box_110000100.half true true

private def pw387 := cornerPower qLo qHi (89184639/134217728:ℚ) (5231638601004,5231638601030) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (78587521/134217728:ℚ) (4281199753186,4281199753214) (by decide +kernel)

private def pw389 := cornerPower qLo qHi (53421697/134217728:ℚ) (2322035532388,2322035532414) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (47241599/134217728:ℚ) (1910921357234,1910921357258) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw55,pw13,![pw387,pw388,pw389,pw390]⟩

private theorem check_1100001001 : CornerCheck form profiles criticalQ box_1100001001 :=
  cornerCheck_leaf box_1100001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt99 pt61 pt100 pt101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private theorem check_110000100 : CornerCheck form profiles criticalQ box_110000100 :=
  cornerCheck_split box_110000100 true check_1100001000 check_1100001001

private def box_110000101 : RayRectangle := box_11000010.half false true

private def box_1100001010 : RayRectangle := box_110000101.half true false

private def pw391 := cornerPower qLo qHi (89489035/134217728:ℚ) (5259968089359,5259968089384) (by decide +kernel)

private def pw392 := cornerPower qLo qHi (69894517/134217728:ℚ) (3555283914359,3555283914386) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (61505909/134217728:ℚ) (2903135038217,2903135038245) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (47545995/134217728:ℚ) (1930473444181,1930473444206) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw38,pw357,![pw391,pw392,pw393,pw394]⟩

private theorem check_1100001010 : CornerCheck form profiles criticalQ box_1100001010 :=
  cornerCheck_leaf box_1100001010 qloPos qBounds.1 qBounds.2 qOne.le
    pt92 pt100 pt93 pt102 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private def box_1100001011 : RayRectangle := box_110000101.half true true

private def pw395 := cornerPower qLo qHi (46446073/67108864:ℚ) (5580511891503,5580511891528) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (37440007/67108864:ℚ) (3965526147729,3965526147757) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (29051399/67108864:ℚ) (2652694823751,2652694823778) (by decide +kernel)

private def pw398 := cornerPower qLo qHi (21280249/67108864:ℚ) (1619629436473,1619629436496) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw38,pw13,![pw395,pw396,pw397,pw398]⟩

private theorem check_1100001011 : CornerCheck form profiles criticalQ box_1100001011 :=
  cornerCheck_leaf box_1100001011 qloPos qBounds.1 qBounds.2 qOne.le
    pt100 pt101 pt102 pt103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private theorem check_110000101 : CornerCheck form profiles criticalQ box_110000101 :=
  cornerCheck_split box_110000101 true check_1100001010 check_1100001011

private theorem check_11000010 : CornerCheck form profiles criticalQ box_11000010 :=
  cornerCheck_split box_11000010 false check_110000100 check_110000101

private def box_11000011 : RayRectangle := box_1100001.half false true

private def box_110000110 : RayRectangle := box_11000011.half true false

private def box_1100001100 : RayRectangle := box_110000110.half false false

private def pw399 := cornerPower qLo qHi (46598271/67108864:ℚ) (5609523300749,5609523300773) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (33093505/67108864:ℚ) (3261051650080,3261051650107) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (21432447/67108864:ℚ) (1638027559888,1638027559911) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw357,pw357,![pw399,pw400,pw400,pw401]⟩

private theorem check_1100001100 : CornerCheck form profiles criticalQ box_1100001100 :=
  cornerCheck_leaf box_1100001100 qloPos qBounds.1 qBounds.2 qOne.le
    pt93 pt102 pt97 pt104 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap26Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private def box_1100001101 : RayRectangle := box_110000110.half false true

private def pw402 := cornerPower qLo qHi (96904049/134217728:ℚ) (5967309860604,5967309860627) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (62479503/134217728:ℚ) (2976307717859,2976307717886) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (70868111/134217728:ℚ) (3634095569821,3634095569848) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (38183793/134217728:ℚ) (1363704045155,1363704045176) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw13,pw357,![pw402,pw403,pw404,pw405]⟩

private theorem check_1100001101 : CornerCheck form profiles criticalQ box_1100001101 :=
  cornerCheck_leaf box_1100001101 qloPos qBounds.1 qBounds.2 qOne.le
    pt97 pt104 pt98 pt105 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private theorem check_110000110 : CornerCheck form profiles criticalQ box_110000110 :=
  cornerCheck_split box_110000110 false check_1100001100 check_1100001101

private def box_110000111 : RayRectangle := box_11000011.half true true

private def pw406 := cornerPower qLo qHi (12538395/16777216:ℚ) (6302853233790,6302853233812) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (8433125/16777216:ℚ) (3361413960345,3361413960373) (by decide +kernel)

private def pw408 := cornerPower qLo qHi (4149787/16777216:ℚ) (1092477793124,1092477793143) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw406,pw407,pw407,pw408]⟩

private theorem check_110000111 : CornerCheck form profiles criticalQ box_110000111 :=
  cornerCheck_leaf box_110000111 qloPos qBounds.1 qBounds.2 qOne.le
    pt102 pt103 pt105 pt106 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private theorem check_11000011 : CornerCheck form profiles criticalQ box_11000011 :=
  cornerCheck_split box_11000011 true check_110000110 check_110000111

private theorem check_1100001 : CornerCheck form profiles criticalQ box_1100001 :=
  cornerCheck_split box_1100001 false check_11000010 check_11000011

private theorem check_110000 : CornerCheck form profiles criticalQ box_110000 :=
  cornerCheck_split box_110000 true check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half false true

private def box_1100010 : RayRectangle := box_110001.half true false

private def box_11000100 : RayRectangle := box_1100010.half false false

private def box_110001000 : RayRectangle := box_11000100.half true false

private def pw409 := cornerPower qLo qHi (97512841/134217728:ℚ) (6026837845744,6026837845767) (by decide +kernel)

private def pw410 := cornerPower qLo qHi (45093495/134217728:ℚ) (1775046053840,1775046053863) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (87036535/134217728:ℚ) (5033330110341,5033330110368) (by decide +kernel)

private def pw412 := cornerPower qLo qHi (38792585/134217728:ℚ) (1398325481471,1398325481493) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw131,pw55,![pw409,pw410,pw411,pw412]⟩

private theorem check_110001000 : CornerCheck form profiles criticalQ box_110001000 :=
  cornerCheck_leaf box_110001000 qloPos qBounds.1 qBounds.2 qOne.le
    pt33 pt96 pt36 pt107 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_110001001 : RayRectangle := box_11000100.half true true

private def pw413 := cornerPower qLo qHi (6307247/8388608:ℚ) (6363591556951,6363591556974) (by decide +kernel)

private def pw414 := cornerPower qLo qHi (3129937/8388608:ℚ) (2096000989388,2096000989413) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (5227089/8388608:ℚ) (4724992731156,4724992731183) (by decide +kernel)

private def pw416 := cornerPower qLo qHi (2112943/8388608:ℚ) (1124400671439,1124400671459) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw131,pw38,![pw413,pw414,pw415,pw416]⟩

private theorem check_110001001 : CornerCheck form profiles criticalQ box_110001001 :=
  cornerCheck_leaf box_110001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt96 pt98 pt107 pt108 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_11000100 : CornerCheck form profiles criticalQ box_11000100 :=
  cornerCheck_split box_11000100 true check_110001000 check_110001001

private def box_11000101 : RayRectangle := box_1100010.half false true

private def pw417 := cornerPower qLo qHi (54165483/67108864:ℚ) (7120454591650,7120454591669) (by decide +kernel)

private def pw418 := cornerPower qLo qHi (21331989/67108864:ℚ) (1625875307289,1625875307312) (by decide +kernel)

private def pw419 := cornerPower qLo qHi (46497813/67108864:ℚ) (5590368146019,5590368146044) (by decide +kernel)

private def pw420 := cornerPower qLo qHi (12222443/67108864:ℚ) (672553870861,672553870876) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw3,pw38,![pw417,pw418,pw419,pw420]⟩

private theorem check_11000101 : CornerCheck form profiles criticalQ box_11000101 :=
  cornerCheck_leaf box_11000101 qloPos qBounds.1 qBounds.2 qOne.le
    pt36 pt108 pt37 pt109 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private theorem check_1100010 : CornerCheck form profiles criticalQ box_1100010 :=
  cornerCheck_split box_1100010 false check_11000100 check_11000101

private def box_1100011 : RayRectangle := box_110001.half true true

private def box_11000110 : RayRectangle := box_1100011.half false false

private def pw421 := cornerPower qLo qHi (53861087/67108864:ℚ) (7057136465601,7057136465620) (by decide +kernel)

private def pw422 := cornerPower qLo qHi (30024993/67108864:ℚ) (2794971585419,2794971585446) (by decide +kernel)

private def pw423 := cornerPower qLo qHi (38413601/67108864:ℚ) (4130206092298,4130206092325) (by decide +kernel)

private def pw424 := cornerPower qLo qHi (11918047/67108864:ℚ) (646200215232,646200215247) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw131,pw13,![pw421,pw422,pw423,pw424]⟩

private theorem check_11000110 : CornerCheck form profiles criticalQ box_11000110 :=
  cornerCheck_leaf box_11000110 qloPos qBounds.1 qBounds.2 qOne.le
    pt98 pt106 pt108 pt110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_11000111 : RayRectangle := box_1100011.half false true

private def pw425 := cornerPower qLo qHi (28784297/33554432:ℚ) (7842428864032,7842428864048) (by decide +kernel)

private def pw426 := cornerPower qLo qHi (13158743/33554432:ℚ) (2268070230961,2268070230987) (by decide +kernel)

private def pw427 := cornerPower qLo qHi (21547351/33554432:ℚ) (4955904679980,4955904680006) (by decide +kernel)

private def pw428 := cornerPower qLo qHi (3618473/33554432:ℚ) (293079438096,293079438106) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw425,pw426,pw427,pw428]⟩

private theorem check_11000111 : CornerCheck form profiles criticalQ box_11000111 :=
  cornerCheck_leaf box_11000111 qloPos qBounds.1 qBounds.2 qOne.le
    pt108 pt110 pt109 pt111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_1100011 : CornerCheck form profiles criticalQ box_1100011 :=
  cornerCheck_split box_1100011 false check_11000110 check_11000111

private theorem check_110001 : CornerCheck form profiles criticalQ box_110001 :=
  cornerCheck_split box_110001 true check_1100010 check_1100011

private theorem check_11000 : CornerCheck form profiles criticalQ box_11000 :=
  cornerCheck_split box_11000 false check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half true true

private def box_110010 : RayRectangle := box_11001.half false false

private def box_1100100 : RayRectangle := box_110010.half false false

private def box_11001000 : RayRectangle := box_1100100.half true false

private def box_110010000 : RayRectangle := box_11001000.half false false

private def pw429 := cornerPower qLo qHi (95990861/134217728:ℚ) (5878427493382,5878427493406) (by decide +kernel)

private def pw430 := cornerPower qLo qHi (88558515/134217728:ℚ) (5173544309053,5173544309079) (by decide +kernel)

private def pw431 := cornerPower qLo qHi (46615475/134217728:ℚ) (1870935384668,1870935384692) (by decide +kernel)

private def pw432 := cornerPower qLo qHi (37270605/134217728:ℚ) (1312375194925,1312375194946) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw55,pw131,![pw429,pw430,pw431,pw432]⟩

private theorem check_110010000 : CornerCheck form profiles criticalQ box_110010000 :=
  cornerCheck_leaf box_110010000 qloPos qBounds.1 qBounds.2 qOne.le
    pt61 pt66 pt101 pt112 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_110010001 : RayRectangle := box_11001000.half false true

private def pw433 := cornerPower qLo qHi (1557787/2097152:ℚ) (6242330168480,6242330168502) (by decide +kernel)

private def pw434 := cornerPower qLo qHi (1325797/2097152:ℚ) (4834484343201,4834484343227) (by decide +kernel)

private def pw435 := cornerPower qLo qHi (801509/2097152:ℚ) (2177344145039,2177344145065) (by decide +kernel)

private def pw436 := cornerPower qLo qHi (509211/2097152:ℚ) (1060895537104,1060895537123) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw38,pw131,![pw433,pw434,pw435,pw436]⟩

private theorem check_110010001 : CornerCheck form profiles criticalQ box_110010001 :=
  cornerCheck_leaf box_110010001 qloPos qBounds.1 qBounds.2 qOne.le
    pt101 pt112 pt103 pt113 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_11001000 : CornerCheck form profiles criticalQ box_11001000 :=
  cornerCheck_split box_11001000 false check_110010000 check_110010001

private def box_11001001 : RayRectangle := box_1100100.half true true

private def box_110010010 : RayRectangle := box_11001001.half false false

private def box_1100100100 : RayRectangle := box_110010010.half false false

private def pw437 := cornerPower qLo qHi (188274215/268435456:ℚ) (5699517077687,5699517077712) (by decide +kernel)

private def pw438 := cornerPower qLo qHi (180824537/268435456:ℚ) (5346236234531,5346236234557) (by decide +kernel)

private def pw439 := cornerPower qLo qHi (88549849/268435456:ℚ) (1724247307836,1724247307859) (by decide +kernel)

private def pw440 := cornerPower qLo qHi (79222311/268435456:ℚ) (1445379748707,1445379748729) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw72,pw131,![pw437,pw438,pw439,pw440]⟩

private def pw441 := cornerPower qLo qHi (201886659/268435456:ℚ) (6366328020781,6366328020803) (by decide +kernel)

private def pw442 := cornerPower qLo qHi (200766525/268435456:ℚ) (6310434112115,6310434112137) (by decide +kernel)

private def pw443 := cornerPower qLo qHi (74937405/268435456:ℚ) (1323448153613,1323448153634) (by decide +kernel)

private def pw444 := cornerPower qLo qHi (59280323/268435456:ℚ) (912802096713,912802096731) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw72,pw3,![pw441,pw442,pw443,pw444]⟩

private theorem check_1100100100 : CornerCheck form profiles criticalQ box_1100100100 :=
  cornerCheck_leaf box_1100100100 qloPos qBounds.1 qBounds.2 qOne.le
    pt66 pt70 pt114 pt115 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_1100100101 : RayRectangle := box_110010010.half false true

private def pw445 := cornerPower qLo qHi (102797083/134217728:ℚ) (6552623772249,6552623772271) (by decide +kernel)

private def pw446 := cornerPower qLo qHi (98529509/134217728:ℚ) (6126733425310,6126733425333) (by decide +kernel)

private def pw447 := cornerPower qLo qHi (39809253/134217728:ℚ) (1456853271609,1456853271631) (by decide +kernel)

private def pw448 := cornerPower qLo qHi (27299611/134217728:ℚ) (801226415610,801226415627) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw55,pw3,![pw445,pw446,pw447,pw448]⟩

private theorem check_1100100101 : CornerCheck form profiles criticalQ box_1100100101 :=
  cornerCheck_leaf box_1100100101 qloPos qBounds.1 qBounds.2 qOne.le
    pt114 pt115 pt112 pt116 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_110010010 : CornerCheck form profiles criticalQ box_110010010 :=
  cornerCheck_split box_110010010 false check_1100100100 check_1100100101

private def box_110010011 : RayRectangle := box_11001001.half false true

private def pw449 := cornerPower qLo qHi (53252295/67108864:ℚ) (6931127644415,6931127644435) (by decide +kernel)

private def pw450 := cornerPower qLo qHi (47411001/67108864:ℚ) (5765380171577,5765380171602) (by decide +kernel)

private def pw451 := cornerPower qLo qHi (22245177/67108864:ℚ) (1737563593305,1737563593329) (by decide +kernel)

private def pw452 := cornerPower qLo qHi (11309255/67108864:ℚ) (594669635124,594669635138) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw38,pw3,![pw449,pw450,pw451,pw452]⟩

private theorem check_110010011 : CornerCheck form profiles criticalQ box_110010011 :=
  cornerCheck_leaf box_110010011 qloPos qBounds.1 qBounds.2 qOne.le
    pt112 pt116 pt113 pt117 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_11001001 : CornerCheck form profiles criticalQ box_11001001 :=
  cornerCheck_split box_11001001 false check_110010010 check_110010011

private theorem check_1100100 : CornerCheck form profiles criticalQ box_1100100 :=
  cornerCheck_split box_1100100 true check_11001000 check_11001001

private def box_1100101 : RayRectangle := box_110010.half false true

private def box_11001010 : RayRectangle := box_1100101.half true false

private def pw453 := cornerPower qLo qHi (53556691/67108864:ℚ) (6994027319138,6994027319158) (by decide +kernel)

private def pw454 := cornerPower qLo qHi (38717997/67108864:ℚ) (4182199576830,4182199576858) (by decide +kernel)

private def pw455 := cornerPower qLo qHi (30329389/67108864:ℚ) (2840015537236,2840015537263) (by decide +kernel)

private def pw456 := cornerPower qLo qHi (11613651/67108864:ℚ) (620237396610,620237396625) (by decide +kernel)

private def pt118 : CornerPoint qLo qHi := ⟨pw13,pw131,![pw453,pw454,pw455,pw456]⟩

private theorem check_11001010 : CornerCheck form profiles criticalQ box_11001010 :=
  cornerCheck_leaf box_11001010 qloPos qBounds.1 qBounds.2 qOne.le
    pt103 pt113 pt106 pt118 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_11001011 : RayRectangle := box_1100101.half true true

private def box_110010110 : RayRectangle := box_11001011.half false false

private def pw457 := cornerPower qLo qHi (103405875/134217728:ℚ) (6614236916148,6614236916170) (by decide +kernel)

private def pw458 := cornerPower qLo qHi (81143501/134217728:ℚ) (4503982681613,4503982681641) (by decide +kernel)

private def pw459 := cornerPower qLo qHi (55977677/134217728:ℚ) (2500570765553,2500570765579) (by decide +kernel)

private def pw460 := cornerPower qLo qHi (27908403/134217728:ℚ) (829730137915,829730137932) (by decide +kernel)

private def pt119 : CornerPoint qLo qHi := ⟨pw357,pw131,![pw457,pw458,pw459,pw460]⟩

private def pw461 := cornerPower qLo qHi (110212097/134217728:ℚ) (7317419122897,7317419122915) (by decide +kernel)

private def pw462 := cornerPower qLo qHi (91114495/134217728:ℚ) (5412199385171,5412199385197) (by decide +kernel)

private def pw463 := cornerPower qLo qHi (49171455/134217728:ℚ) (2036117741121,2036117741145) (by decide +kernel)

private def pw464 := cornerPower qLo qHi (17937409/134217728:ℚ) (411778107659,411778107670) (by decide +kernel)

private def pt120 : CornerPoint qLo qHi := ⟨pw357,pw3,![pw461,pw462,pw463,pw464]⟩

private theorem check_110010110 : CornerCheck form profiles criticalQ box_110010110 :=
  cornerCheck_leaf box_110010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt113 pt117 pt119 pt120 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap26Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_110010111 : RayRectangle := box_11001011.half false true

private def pw465 := cornerPower qLo qHi (28479901/33554432:ℚ) (7711388359679,7711388359696) (by decide +kernel)

private def pw466 := cornerPower qLo qHi (21851747/33554432:ℚ) (5067327527362,5067327527388) (by decide +kernel)

private def pw467 := cornerPower qLo qHi (13463139/33554432:ℚ) (2351788306829,2351788306855) (by decide +kernel)

private def pw468 := cornerPower qLo qHi (3314077/33554432:ℚ) (254975725216,254975725225) (by decide +kernel)

private def pt121 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw465,pw466,pw467,pw468]⟩

private theorem check_110010111 : CornerCheck form profiles criticalQ box_110010111 :=
  cornerCheck_leaf box_110010111 qloPos qBounds.1 qBounds.2 qOne.le
    pt119 pt120 pt118 pt121 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_11001011 : CornerCheck form profiles criticalQ box_11001011 :=
  cornerCheck_split box_11001011 false check_110010110 check_110010111

private theorem check_1100101 : CornerCheck form profiles criticalQ box_1100101 :=
  cornerCheck_split box_1100101 true check_11001010 check_11001011

private theorem check_110010 : CornerCheck form profiles criticalQ box_110010 :=
  cornerCheck_split box_110010 false check_1100100 check_1100101

private def box_110011 : RayRectangle := box_11001.half false true

private def box_1100110 : RayRectangle := box_110011.half true false

private def box_11001100 : RayRectangle := box_1100110.half false false

private def pw469 := cornerPower qLo qHi (28632099/33554432:ℚ) (7776806745575,7776806745592) (by decide +kernel)

private def pw470 := cornerPower qLo qHi (17505245/33554432:ℚ) (3565484928769,3565484928797) (by decide +kernel)

private def pw471 := cornerPower qLo qHi (3466275/33554432:ℚ) (273782869157,273782869167) (by decide +kernel)

private def pt122 : CornerPoint qLo qHi := ⟨pw131,pw131,![pw469,pw470,pw470,pw471]⟩

private theorem check_11001100 : CornerCheck form profiles criticalQ box_11001100 :=
  cornerCheck_leaf box_11001100 qloPos qBounds.1 qBounds.2 qOne.le
    pt106 pt118 pt110 pt122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_11001101 : RayRectangle := box_1100110.half false true

private def pw472 := cornerPower qLo qHi (60971705/67108864:ℚ) (8589815960458,8589815960469) (by decide +kernel)

private def pw473 := cornerPower qLo qHi (31302983/67108864:ℚ) (2985861595868,2985861595895) (by decide +kernel)

private def pw474 := cornerPower qLo qHi (39691591/67108864:ℚ) (4350103259418,4350103259445) (by decide +kernel)

private def pw475 := cornerPower qLo qHi (2251449/67108864:ℚ) (46053391122,46053391127) (by decide +kernel)

private def pt123 : CornerPoint qLo qHi := ⟨pw3,pw131,![pw472,pw473,pw474,pw475]⟩

private theorem check_11001101 : CornerCheck form profiles criticalQ box_11001101 :=
  cornerCheck_leaf box_11001101 qloPos qBounds.1 qBounds.2 qOne.le
    pt110 pt122 pt111 pt123 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_1100110 : CornerCheck form profiles criticalQ box_1100110 :=
  cornerCheck_split box_1100110 false check_11001100 check_11001101

private def box_1100111 : RayRectangle := box_110011.half true true

private def box_11001110 : RayRectangle := box_1100111.half false false

private def pw476 := cornerPower qLo qHi (60667309/67108864:ℚ) (8521945874726,8521945874738) (by decide +kernel)

private def pw477 := cornerPower qLo qHi (39995987/67108864:ℚ) (4403097785776,4403097785804) (by decide +kernel)

private def pw478 := cornerPower qLo qHi (31607379/67108864:ℚ) (3032011804726,3032011804753) (by decide +kernel)

private def pw479 := cornerPower qLo qHi (1947053/67108864:ℚ) (36582661712,36582661717) (by decide +kernel)

private def pt124 : CornerPoint qLo qHi := ⟨pw131,pw3,![pw476,pw477,pw478,pw479]⟩

private theorem check_11001110 : CornerCheck form profiles criticalQ box_11001110 :=
  cornerCheck_leaf box_11001110 qloPos qBounds.1 qBounds.2 qOne.le
    pt118 pt121 pt122 pt124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_11001111 : RayRectangle := box_1100111.half false true

private def pw480 := cornerPower qLo qHi (2011713/2097152:ℚ) (9362016823513,9362016823520) (by decide +kernel)

private def pw481 := cornerPower qLo qHi (1134015/2097152:ℚ) (3773960963874,3773960963902) (by decide +kernel)

private def pw482 := cornerPower qLo qHi (85439/2097152:ℚ) (62653267540,62653267545) (by decide +kernel)

private def pt125 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw480,pw481,pw481,pw482]⟩

private theorem check_11001111 : CornerCheck form profiles criticalQ box_11001111 :=
  cornerCheck_leaf box_11001111 qloPos qBounds.1 qBounds.2 qOne.le
    pt122 pt124 pt123 pt125 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_1100111 : CornerCheck form profiles criticalQ box_1100111 :=
  cornerCheck_split box_1100111 false check_11001110 check_11001111

private theorem check_110011 : CornerCheck form profiles criticalQ box_110011 :=
  cornerCheck_split box_110011 true check_1100110 check_1100111

private theorem check_11001 : CornerCheck form profiles criticalQ box_11001 :=
  cornerCheck_split box_11001 false check_110010 check_110011

private theorem check_1100 : CornerCheck form profiles criticalQ box_1100 :=
  cornerCheck_split box_1100 true check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half false true

private def box_11010 : RayRectangle := box_1101.half true false

private def box_110100 : RayRectangle := box_11010.half true false

private def box_1101000 : RayRectangle := box_110100.half false false

private def pw483 := cornerPower qLo qHi (61580497/67108864:ℚ) (8726151211238,8726151211249) (by decide +kernel)

private def pw484 := cornerPower qLo qHi (13916975/67108864:ℚ) (826224525098,826224525115) (by decide +kernel)

private def pw485 := cornerPower qLo qHi (55860015/67108864:ℚ) (7476735680780,7476735680797) (by decide +kernel)

private def pw486 := cornerPower qLo qHi (2860241/67108864:ℚ) (67298197416,67298197421) (by decide +kernel)

private def pt126 : CornerPoint qLo qHi := ⟨pw148,pw38,![pw483,pw484,pw485,pw486]⟩

private theorem check_1101000 : CornerCheck form profiles criticalQ box_1101000 :=
  cornerCheck_leaf box_1101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt37 pt109 pt40 pt126 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_1101001 : RayRectangle := box_110100.half false true

private def pw487 := cornerPower qLo qHi (68995511/67108864:ℚ) (10449233917159,10449233917165) (by decide +kernel)

private def pw488 := cornerPower qLo qHi (6501961/67108864:ℚ) (247324536542,247324536551) (by decide +kernel)

private def pw489 := cornerPower qLo qHi (65222217/67108864:ℚ) (9558094080870,9558094080876) (by decide +kernel)

private def pt127 : CornerPoint qLo qHi := ⟨pw0,pw38,![pw487,pw488,pw489,pw488]⟩

private theorem check_1101001 : CornerCheck form profiles criticalQ box_1101001 :=
  cornerCheck_leaf box_1101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt40 pt126 pt41 pt127 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private theorem check_110100 : CornerCheck form profiles criticalQ box_110100 :=
  cornerCheck_split box_110100 false check_1101000 check_1101001

private def box_110101 : RayRectangle := box_11010.half true true

private def box_1101010 : RayRectangle := box_110101.half false false

private def pw490 := cornerPower qLo qHi (8122951/8388608:ℚ) (9502731494534,9502731494541) (by decide +kernel)

private def pw491 := cornerPower qLo qHi (2362809/8388608:ℚ) (1342321355221,1342321355242) (by decide +kernel)

private def pw492 := cornerPower qLo qHi (6557113/8388608:ℚ) (6767762324929,6767762324950) (by decide +kernel)

private def pw493 := cornerPower qLo qHi (265657/8388608:ℚ) (42029762572,42029762577) (by decide +kernel)

private def pt128 : CornerPoint qLo qHi := ⟨pw148,pw13,![pw490,pw491,pw492,pw493]⟩

private theorem check_1101010 : CornerCheck form profiles criticalQ box_1101010 :=
  cornerCheck_leaf box_1101010 qloPos qBounds.1 qBounds.2 qOne.le
    pt109 pt111 pt126 pt128 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_1101011 : RayRectangle := box_110101.half false true

private def pw494 := cornerPower qLo qHi (36199311/33554432:ℚ) (11277820260572,11277820260584) (by decide +kernel)

private def pw495 := cornerPower qLo qHi (5743729/33554432:ℚ) (609589620159,609589620174) (by decide +kernel)

private def pw496 := cornerPower qLo qHi (30909553/33554432:ℚ) (8779802109460,8779802109470) (by decide +kernel)

private def pt129 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw494,pw495,pw496,pw495]⟩

private theorem check_1101011 : CornerCheck form profiles criticalQ box_1101011 :=
  cornerCheck_leaf box_1101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt126 pt128 pt127 pt129 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_110101 : CornerCheck form profiles criticalQ box_110101 :=
  cornerCheck_split box_110101 false check_1101010 check_1101011

private theorem check_11010 : CornerCheck form profiles criticalQ box_11010 :=
  cornerCheck_split box_11010 true check_110100 check_110101

private def box_11011 : RayRectangle := box_1101.half true true

private def box_110110 : RayRectangle := box_11011.half false false

private def box_1101100 : RayRectangle := box_110110.half true false

private def pw497 := cornerPower qLo qHi (68386719/67108864:ℚ) (10303477423093,10303477423098) (by decide +kernel)

private def pw498 := cornerPower qLo qHi (23887969/67108864:ℚ) (1945291886151,1945291886176) (by decide +kernel)

private def pw499 := cornerPower qLo qHi (49053793/67108864:ℚ) (6085202629215,6085202629238) (by decide +kernel)

private def pw500 := cornerPower qLo qHi (7110753/67108864:ℚ) (285020862923,285020862932) (by decide +kernel)

private def pt130 : CornerPoint qLo qHi := ⟨pw148,pw131,![pw497,pw498,pw499,pw500]⟩

private theorem check_1101100 : CornerCheck form profiles criticalQ box_1101100 :=
  cornerCheck_leaf box_1101100 qloPos qBounds.1 qBounds.2 qOne.le
    pt111 pt123 pt128 pt130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_1101101 : RayRectangle := box_110110.half true true

private def pw501 := cornerPower qLo qHi (35894915/33554432:ℚ) (11127882123811,11127882123822) (by decide +kernel)

private def pw502 := cornerPower qLo qHi (14436733/33554432:ℚ) (2626989896093,2626989896120) (by decide +kernel)

private def pw503 := cornerPower qLo qHi (22825341/33554432:ℚ) (5429803043510,5429803043535) (by decide +kernel)

private def pw504 := cornerPower qLo qHi (6048125/33554432:ℚ) (661581310747,661581310762) (by decide +kernel)

private def pt131 : CornerPoint qLo qHi := ⟨pw148,pw3,![pw501,pw502,pw503,pw504]⟩

private theorem check_1101101 : CornerCheck form profiles criticalQ box_1101101 :=
  cornerCheck_leaf box_1101101 qloPos qBounds.1 qBounds.2 qOne.le
    pt123 pt125 pt130 pt131 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_110110 : CornerCheck form profiles criticalQ box_110110 :=
  cornerCheck_split box_110110 true check_1101100 check_1101101

private def box_110111 : RayRectangle := box_11011.half false true

private def pw505 := cornerPower qLo qHi (19801211/16777216:ℚ) (13003872190113,13003872190139) (by decide +kernel)

private def pw506 := cornerPower qLo qHi (5364613/16777216:ℚ) (1641178784542,1641178784565) (by decide +kernel)

private def pw507 := cornerPower qLo qHi (13753221/16777216:ℚ) (7297821055070,7297821055089) (by decide +kernel)

private def pt132 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw505,pw506,pw507,pw506]⟩

private theorem check_110111 : CornerCheck form profiles criticalQ box_110111 :=
  cornerCheck_leaf box_110111 qloPos qBounds.1 qBounds.2 qOne.le
    pt128 pt131 pt129 pt132 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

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

private def box_11100000 : RayRectangle := box_1110000.half true false

private def box_111000000 : RayRectangle := box_11100000.half false false

private def box_1110000000 : RayRectangle := box_111000000.half false false

private def pw508 := cornerPower qLo qHi (215499103/268435456:ℚ) (7059979410651,7059979410671) (by decide +kernel)

private def pw509 := cornerPower qLo qHi (220708513/268435456:ℚ) (7332384488371,7332384488390) (by decide +kernel)

private def pw510 := cornerPower qLo qHi (61324961/268435456:ℚ) (963203222631,963203222649) (by decide +kernel)

private def pw511 := cornerPower qLo qHi (39338335/268435456:ℚ) (476544418382,476544418395) (by decide +kernel)

private def pt133 : CornerPoint qLo qHi := ⟨pw72,pw289,![pw508,pw509,pw510,pw511]⟩

private theorem check_1110000000 : CornerCheck form profiles criticalQ box_1110000000 :=
  cornerCheck_leaf box_1110000000 qloPos qBounds.1 qBounds.2 qOne.le
    pt70 pt79 pt115 pt133 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_1110000001 : RayRectangle := box_111000000.half false true

private def pw512 := cornerPower qLo qHi (109603305/134217728:ℚ) (7253458330473,7253458330492) (by decide +kernel)

private def pw513 := cornerPower qLo qHi (108500503/134217728:ℚ) (7138124621869,7138124621889) (by decide +kernel)

private def pw514 := cornerPower qLo qHi (33003031/134217728:ℚ) (1082310815972,1082310815991) (by decide +kernel)

private def pw515 := cornerPower qLo qHi (17328617/134217728:ℚ) (389848134485,389848134496) (by decide +kernel)

private def pt134 : CornerPoint qLo qHi := ⟨pw55,pw289,![pw512,pw513,pw514,pw515]⟩

private theorem check_1110000001 : CornerCheck form profiles criticalQ box_1110000001 :=
  cornerCheck_leaf box_1110000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt115 pt133 pt116 pt134 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private theorem check_111000000 : CornerCheck form profiles criticalQ box_111000000 :=
  cornerCheck_split box_111000000 false check_1110000000 check_1110000001

private def box_111000001 : RayRectangle := box_11100000.half false true

private def pw516 := cornerPower qLo qHi (28327703/33554432:ℚ) (7646174157516,7646174157533) (by decide +kernel)

private def pw517 := cornerPower qLo qHi (26198249/33554432:ℚ) (6755414365502,6755414365523) (by decide +kernel)

private def pw518 := cornerPower qLo qHi (9421033/33554432:ℚ) (1335528839173,1335528839194) (by decide +kernel)

private def pw519 := cornerPower qLo qHi (3161879/33554432:ℚ) (236667217018,236667217027) (by decide +kernel)

private def pt135 : CornerPoint qLo qHi := ⟨pw38,pw289,![pw516,pw517,pw518,pw519]⟩

private theorem check_111000001 : CornerCheck form profiles criticalQ box_111000001 :=
  cornerCheck_leaf box_111000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt116 pt134 pt117 pt135 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private theorem check_11100000 : CornerCheck form profiles criticalQ box_11100000 :=
  cornerCheck_split box_11100000 false check_111000000 check_111000001

private def box_11100001 : RayRectangle := box_1110000.half true true

private def box_111000010 : RayRectangle := box_11100001.half false false

private def pw520 := cornerPower qLo qHi (116409527/134217728:ℚ) (7980231044957,7980231044972) (by decide +kernel)

private def pw521 := cornerPower qLo qHi (118471497/134217728:ℚ) (8205430316989,8205430317003) (by decide +kernel)

private def pw522 := cornerPower qLo qHi (26196809/134217728:ℚ) (750536206108,750536206124) (by decide +kernel)

private def pw523 := cornerPower qLo qHi (7357623/134217728:ℚ) (100287686219,100287686225) (by decide +kernel)

private def pt136 : CornerPoint qLo qHi := ⟨pw55,pw148,![pw520,pw521,pw522,pw523]⟩

private theorem check_111000010 : CornerCheck form profiles criticalQ box_111000010 :=
  cornerCheck_leaf box_111000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt79 pt81 pt134 pt136 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap25Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private def box_111000011 : RayRectangle := box_11100001.half false true

private def pw524 := cornerPower qLo qHi (60058517/67108864:ℚ) (8386802846384,8386802846397) (by decide +kernel)

private def pw525 := cornerPower qLo qHi (57381995/67108864:ℚ) (7802177447879,7802177447895) (by decide +kernel)

private def pw526 := cornerPower qLo qHi (15438955/67108864:ℚ) (973951168492,973951168511) (by decide +kernel)

private def pw527 := cornerPower qLo qHi (1338261/67108864:ℚ) (20192255782,20192255786) (by decide +kernel)

private def pt137 : CornerPoint qLo qHi := ⟨pw38,pw148,![pw524,pw525,pw526,pw527]⟩

private theorem check_111000011 : CornerCheck form profiles criticalQ box_111000011 :=
  cornerCheck_leaf box_111000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt134 pt136 pt135 pt137 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap25Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private theorem check_11100001 : CornerCheck form profiles criticalQ box_11100001 :=
  cornerCheck_split box_11100001 false check_111000010 check_111000011

private theorem check_1110000 : CornerCheck form profiles criticalQ box_1110000 :=
  cornerCheck_split box_1110000 true check_11100000 check_11100001

private def box_1110001 : RayRectangle := box_111000.half false true

private def box_11100010 : RayRectangle := box_1110001.half true false

private def box_111000100 : RayRectangle := box_11100010.half false false

private def pw528 := cornerPower qLo qHi (117018319/134217728:ℚ) (8046479869997,8046479870012) (by decide +kernel)

private def pw529 := cornerPower qLo qHi (101085489/134217728:ℚ) (6380544271731,6380544271753) (by decide +kernel)

private def pw530 := cornerPower qLo qHi (42365233/134217728:ℚ) (1607867771040,1607867771063) (by decide +kernel)

private def pw531 := cornerPower qLo qHi (7966415/134217728:ℚ) (113754626532,113754626539) (by decide +kernel)

private def pt138 : CornerPoint qLo qHi := ⟨pw357,pw289,![pw528,pw529,pw530,pw531]⟩

private theorem check_111000100 : CornerCheck form profiles criticalQ box_111000100 :=
  cornerCheck_leaf box_111000100 qloPos qBounds.1 qBounds.2 qOne.le
    pt117 pt135 pt120 pt138 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap26Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_111000101 : RayRectangle := box_11100010.half false true

private def pw532 := cornerPower qLo qHi (60362913/67108864:ℚ) (8454274698137,8454274698149) (by decide +kernel)

private def pw533 := cornerPower qLo qHi (48688991/67108864:ℚ) (6013632466343,6013632466367) (by decide +kernel)

private def pw534 := cornerPower qLo qHi (23523167/67108864:ℚ) (1898417731189,1898417731213) (by decide +kernel)

private def pw535 := cornerPower qLo qHi (1642657/67108864:ℚ) (27941911794,27941911798) (by decide +kernel)

private def pt139 : CornerPoint qLo qHi := ⟨pw13,pw289,![pw532,pw533,pw534,pw535]⟩

private theorem check_111000101 : CornerCheck form profiles criticalQ box_111000101 :=
  cornerCheck_leaf box_111000101 qloPos qBounds.1 qBounds.2 qOne.le
    pt120 pt138 pt121 pt139 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private theorem check_11100010 : CornerCheck form profiles criticalQ box_11100010 :=
  cornerCheck_split box_11100010 false check_111000100 check_111000101

private def box_11100011 : RayRectangle := box_1110001.half true true

private def pw536 := cornerPower qLo qHi (7970753/8388608:ℚ) (9222078442879,9222078442887) (by decide +kernel)

private def pw537 := cornerPower qLo qHi (6709311/8388608:ℚ) (7018424858082,7018424858101) (by decide +kernel)

private def pw538 := cornerPower qLo qHi (2515007/8388608:ℚ) (1481923397292,1481923397314) (by decide +kernel)

private def pw539 := cornerPower qLo qHi (417855/8388608:ℚ) (86164017087,86164017093) (by decide +kernel)

private def pt140 : CornerPoint qLo qHi := ⟨pw13,pw148,![pw536,pw537,pw538,pw539]⟩

private theorem check_11100011 : CornerCheck form profiles criticalQ box_11100011 :=
  cornerCheck_leaf box_11100011 qloPos qBounds.1 qBounds.2 qOne.le
    pt135 pt137 pt139 pt140 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap25Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private theorem check_1110001 : CornerCheck form profiles criticalQ box_1110001 :=
  cornerCheck_split box_1110001 true check_11100010 check_11100011

private theorem check_111000 : CornerCheck form profiles criticalQ box_111000 :=
  cornerCheck_split box_111000 false check_1110000 check_1110001

private def box_111001 : RayRectangle := box_11100.half true true

private def box_1110010 : RayRectangle := box_111001.half false false

private def box_11100100 : RayRectangle := box_1110010.half false false

private def pw540 := cornerPower qLo qHi (130021971/134217728:ℚ) (9509077653186,9509077653192) (by decide +kernel)

private def pw541 := cornerPower qLo qHi (138413485/134217728:ℚ) (10499983191445,10499983191451) (by decide +kernel)

private def pw542 := cornerPower qLo qHi (12584365/134217728:ℚ) (234796978740,234796978749) (by decide +kernel)

private def pt141 : CornerPoint qLo qHi := ⟨pw55,pw0,![pw540,pw541,pw542,pw542]⟩

private theorem check_11100100 : CornerCheck form profiles criticalQ box_11100100 :=
  cornerCheck_leaf box_11100100 qloPos qBounds.1 qBounds.2 qOne.le
    pt81 pt84 pt136 pt141 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private def box_11100101 : RayRectangle := box_1110010.half false true

private def pw543 := cornerPower qLo qHi (66864739/67108864:ℚ) (9942404466679,9942404466682) (by decide +kernel)

private def pw544 := cornerPower qLo qHi (67352989/67108864:ℚ) (10057718224129,10057718224132) (by decide +kernel)

private def pw545 := cornerPower qLo qHi (8632733/67108864:ℚ) (387598730874,387598730886) (by decide +kernel)

private def pt142 : CornerPoint qLo qHi := ⟨pw38,pw0,![pw543,pw544,pw545,pw545]⟩

private theorem check_11100101 : CornerCheck form profiles criticalQ box_11100101 :=
  cornerCheck_leaf box_11100101 qloPos qBounds.1 qBounds.2 qOne.le
    pt136 pt141 pt137 pt142 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_1110010 : CornerCheck form profiles criticalQ box_1110010 :=
  cornerCheck_split box_1110010 false check_11100100 check_11100101

private def box_1110011 : RayRectangle := box_111001.half false true

private def pw546 := cornerPower qLo qHi (35286123/33554432:ℚ) (10830234319513,10830234319522) (by decide +kernel)

private def pw547 := cornerPower qLo qHi (31822741/33554432:ℚ) (9194462707842,9194462707850) (by decide +kernel)

private def pw548 := cornerPower qLo qHi (6656917/33554432:ℚ) (770194999110,770194999126) (by decide +kernel)

private def pt143 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw546,pw547,pw548,pw548]⟩

private theorem check_1110011 : CornerCheck form profiles criticalQ box_1110011 :=
  cornerCheck_leaf box_1110011 qloPos qBounds.1 qBounds.2 qOne.le
    pt137 pt142 pt140 pt143 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_111001 : CornerCheck form profiles criticalQ box_111001 :=
  cornerCheck_split box_111001 false check_1110010 check_1110011

private theorem check_11100 : CornerCheck form profiles criticalQ box_11100 :=
  cornerCheck_split box_11100 true check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half false true

private def box_111010 : RayRectangle := box_11101.half true false

private def box_1110100 : RayRectangle := box_111010.half false false

private def box_11101000 : RayRectangle := box_1110100.half true false

private def pw549 := cornerPower qLo qHi (16017605/16777216:ℚ) (9291950406142,9291950406150) (by decide +kernel)

private def pw550 := cornerPower qLo qHi (11245371/16777216:ℚ) (5304188312172,5304188312197) (by decide +kernel)

private def pw551 := cornerPower qLo qHi (7051067/16777216:ℚ) (2531144887735,2531144887762) (by decide +kernel)

private def pw552 := cornerPower qLo qHi (759611/16777216:ℚ) (74063885559,74063885565) (by decide +kernel)

private def pt144 : CornerPoint qLo qHi := ⟨pw131,pw289,![pw549,pw550,pw551,pw552]⟩

private theorem check_11101000 : CornerCheck form profiles criticalQ box_11101000 :=
  cornerCheck_leaf box_11101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt121 pt139 pt124 pt144 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_11101001 : RayRectangle := box_1110100.half true true

private def pw553 := cornerPower qLo qHi (67473531/67108864:ℚ) (10086263036526,10086263036530) (by decide +kernel)

private def pw554 := cornerPower qLo qHi (49966981/67108864:ℚ) (6265726182125,6265726182148) (by decide +kernel)

private def pw555 := cornerPower qLo qHi (24801157/67108864:ℚ) (2064467818436,2064467818461) (by decide +kernel)

private def pw556 := cornerPower qLo qHi (8023941/67108864:ℚ) (345177925618,345177925629) (by decide +kernel)

private def pt145 : CornerPoint qLo qHi := ⟨pw131,pw148,![pw553,pw554,pw555,pw556]⟩

private theorem check_11101001 : CornerCheck form profiles criticalQ box_11101001 :=
  cornerCheck_leaf box_11101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt139 pt140 pt144 pt145 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap25Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private theorem check_1110100 : CornerCheck form profiles criticalQ box_1110100 :=
  cornerCheck_split box_1110100 true check_11101000 check_11101001

private def box_1110101 : RayRectangle := box_111010.half false true

private def box_11101010 : RayRectangle := box_1110101.half true false

private def pw557 := cornerPower qLo qHi (67777927/67108864:ℚ) (10158477983036,10158477983040) (by decide +kernel)

private def pw558 := cornerPower qLo qHi (41273977/67108864:ℚ) (4628164200287,4628164200314) (by decide +kernel)

private def pw559 := cornerPower qLo qHi (32885369/67108864:ℚ) (3228604184304,3228604184332) (by decide +kernel)

private def pw560 := cornerPower qLo qHi (7719545/67108864:ℚ) (324654888868,324654888879) (by decide +kernel)

private def pt146 : CornerPoint qLo qHi := ⟨pw3,pw289,![pw557,pw558,pw559,pw560]⟩

private theorem check_11101010 : CornerCheck form profiles criticalQ box_11101010 :=
  cornerCheck_leaf box_11101010 qloPos qBounds.1 qBounds.2 qOne.le
    pt124 pt144 pt125 pt146 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_11101011 : RayRectangle := box_1110101.half true true

private def pw561 := cornerPower qLo qHi (35590519/33554432:ℚ) (10978685934399,10978685934409) (by decide +kernel)

private def pw562 := cornerPower qLo qHi (23129737/33554432:ℚ) (5545018913781,5545018913806) (by decide +kernel)

private def pw563 := cornerPower qLo qHi (14741129/33554432:ℚ) (2715320202400,2715320202427) (by decide +kernel)

private def pw564 := cornerPower qLo qHi (6352521/33554432:ℚ) (715126892096,715126892112) (by decide +kernel)

private def pt147 : CornerPoint qLo qHi := ⟨pw3,pw148,![pw561,pw562,pw563,pw564]⟩

private theorem check_11101011 : CornerCheck form profiles criticalQ box_11101011 :=
  cornerCheck_leaf box_11101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt144 pt145 pt146 pt147 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap25Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private theorem check_1110101 : CornerCheck form profiles criticalQ box_1110101 :=
  cornerCheck_split box_1110101 true check_11101010 check_11101011

private theorem check_111010 : CornerCheck form profiles criticalQ box_111010 :=
  cornerCheck_split box_111010 false check_1110100 check_1110101

private def box_111011 : RayRectangle := box_11101.half true true

private def box_1110110 : RayRectangle := box_111011.half false false

private def box_11101100 : RayRectangle := box_1110110.half true false

private def pw565 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw566 := cornerPower qLo qHi (67169135/67108864:ℚ) (10014238411908,10014238411911) (by decide +kernel)

private def pw567 := cornerPower qLo qHi (58659985/67108864:ℚ) (8079380410758,8079380410773) (by decide +kernel)

private def pw568 := cornerPower qLo qHi (16716945/67108864:ℚ) (1104791240384,1104791240403) (by decide +kernel)

private def pw569 := cornerPower qLo qHi (8328337/67108864:ℚ) (366161561443,366161561454) (by decide +kernel)

private def pt148 : CornerPoint qLo qHi := ⟨pw13,pw565,![pw566,pw567,pw568,pw569]⟩

private def pw570 := cornerPower qLo qHi (35438321/33554432:ℚ) (10904366889699,10904366889709) (by decide +kernel)

private def pw571 := cornerPower qLo qHi (27476239/33554432:ℚ) (7285124428460,7285124428478) (by decide +kernel)

private def pw572 := cornerPower qLo qHi (10699023/33554432:ℚ) (1633862363067,1633862363090) (by decide +kernel)

private def pw573 := cornerPower qLo qHi (6504719/33554432:ℚ) (742472507012,742472507028) (by decide +kernel)

private def pt149 : CornerPoint qLo qHi := ⟨pw131,pw565,![pw570,pw571,pw572,pw573]⟩

private def gap28Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (7/8:ℚ) pw160.cert.values.hi

private theorem gap28 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentGapBound_rational_separated pw160 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11101100 : CornerCheck form profiles criticalQ box_11101100 :=
  cornerCheck_leaf box_11101100 qloPos qBounds.1 qBounds.2 qOne.le
    pt140 pt148 pt145 pt149 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap28Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private def box_11101101 : RayRectangle := box_1110110.half true true

private def pw574 := cornerPower qLo qHi (74279753/67108864:ℚ) (11745780753175,11745780753190) (by decide +kernel)

private def pw575 := cornerPower qLo qHi (59937975/67108864:ℚ) (8360138918646,8360138918660) (by decide +kernel)

private def pw576 := cornerPower qLo qHi (17994935/67108864:ℚ) (1241619463073,1241619463093) (by decide +kernel)

private def pt150 : CornerPoint qLo qHi := ⟨pw131,pw0,![pw574,pw575,pw576,pw576]⟩

private def pw577 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def gap29Cap : ℚ := cornerSeparatedError qHi (7/8:ℚ) (1:ℚ) pw577.cert.values.hi

private theorem gap29 : MomentGapBound criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentGapBound_rational_separated pw577 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11101101 : CornerCheck form profiles criticalQ box_11101101 :=
  cornerCheck_leaf box_11101101 qloPos qBounds.1 qBounds.2 qOne.le
    pt148 pt143 pt149 pt150 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap29Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private theorem check_1110110 : CornerCheck form profiles criticalQ box_1110110 :=
  cornerCheck_split box_1110110 true check_11101100 check_11101101

private def box_1110111 : RayRectangle := box_111011.half false true

private def box_11101110 : RayRectangle := box_1110111.half true false

private def pw578 := cornerPower qLo qHi (74584149/67108864:ℚ) (11822162449967,11822162449984) (by decide +kernel)

private def pw579 := cornerPower qLo qHi (51244971/67108864:ℚ) (6521620225430,6521620225452) (by decide +kernel)

private def pw580 := cornerPower qLo qHi (26079147/67108864:ℚ) (2235600935280,2235600935305) (by decide +kernel)

private def pw581 := cornerPower qLo qHi (17690539/67108864:ℚ) (1208495898338,1208495898358) (by decide +kernel)

private def pt151 : CornerPoint qLo qHi := ⟨pw3,pw565,![pw578,pw579,pw580,pw581]⟩

private theorem check_11101110 : CornerCheck form profiles criticalQ box_11101110 :=
  cornerCheck_leaf box_11101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt145 pt149 pt147 pt151 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap28Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private def box_11101111 : RayRectangle := box_1110111.half true true

private def pw582 := cornerPower qLo qHi (19496815/16777216:ℚ) (12688460632639,12688460632663) (by decide +kernel)

private def pw583 := cornerPower qLo qHi (14057617/16777216:ℚ) (7555477218935,7555477218952) (by decide +kernel)

private def pw584 := cornerPower qLo qHi (5669009/16777216:ℚ) (1791205698519,1791205698543) (by decide +kernel)

private def pt152 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw582,pw583,pw584,pw584]⟩

private theorem check_11101111 : CornerCheck form profiles criticalQ box_11101111 :=
  cornerCheck_leaf box_11101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt149 pt150 pt151 pt152 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap29Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private theorem check_1110111 : CornerCheck form profiles criticalQ box_1110111 :=
  cornerCheck_split box_1110111 true check_11101110 check_11101111

private theorem check_111011 : CornerCheck form profiles criticalQ box_111011 :=
  cornerCheck_split box_111011 false check_1110110 check_1110111

private theorem check_11101 : CornerCheck form profiles criticalQ box_11101 :=
  cornerCheck_split box_11101 true check_111010 check_111011

private theorem check_1110 : CornerCheck form profiles criticalQ box_1110 :=
  cornerCheck_split box_1110 false check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def box_111100 : RayRectangle := box_11110.half false false

private def box_1111000 : RayRectangle := box_111100.half true false

private def pw585 := cornerPower qLo qHi (75192941/67108864:ℚ) (11975473244793,11975473244811) (by decide +kernel)

private def pw586 := cornerPower qLo qHi (33858963/67108864:ℚ) (3381409431567,3381409431595) (by decide +kernel)

private def pw587 := cornerPower qLo qHi (42247571/67108864:ℚ) (4802387282189,4802387282216) (by decide +kernel)

private def pw588 := cornerPower qLo qHi (17081747/67108864:ℚ) (1143246379123,1143246379142) (by decide +kernel)

private def pt153 : CornerPoint qLo qHi := ⟨pw148,pw289,![pw585,pw586,pw587,pw588]⟩

private theorem check_1111000 : CornerCheck form profiles criticalQ box_1111000 :=
  cornerCheck_leaf box_1111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt125 pt146 pt131 pt153 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_1111001 : RayRectangle := box_111100.half true true

private def pw589 := cornerPower qLo qHi (19649013/16777216:ℚ) (12845809125233,12845809125257) (by decide +kernel)

private def pw590 := cornerPower qLo qHi (9711115/16777216:ℚ) (4203871070651,4203871070678) (by decide +kernel)

private def pw591 := cornerPower qLo qHi (5516811/16777216:ℚ) (1715586917929,1715586917952) (by decide +kernel)

private def pt154 : CornerPoint qLo qHi := ⟨pw148,pw148,![pw589,pw590,pw590,pw591]⟩

private theorem check_1111001 : CornerCheck form profiles criticalQ box_1111001 :=
  cornerCheck_leaf box_1111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt146 pt147 pt153 pt154 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap25Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private theorem check_111100 : CornerCheck form profiles criticalQ box_111100 :=
  cornerCheck_split box_111100 true check_1111000 check_1111001

private def box_111101 : RayRectangle := box_11110.half false true

private def pw592 := cornerPower qLo qHi (43005533/33554432:ℚ) (14818984734390,14818984734432) (by decide +kernel)

private def pw593 := cornerPower qLo qHi (15714723/33554432:ℚ) (3005003229462,3005003229489) (by decide +kernel)

private def pw594 := cornerPower qLo qHi (24103331/33554432:ℚ) (5919485445866,5919485445890) (by decide +kernel)

private def pt155 : CornerPoint qLo qHi := ⟨pw0,pw148,![pw592,pw593,pw594,pw593]⟩

private theorem check_111101 : CornerCheck form profiles criticalQ box_111101 :=
  cornerCheck_leaf box_111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt131 pt154 pt132 pt155 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private theorem check_11110 : CornerCheck form profiles criticalQ box_11110 :=
  cornerCheck_split box_11110 false check_111100 check_111101

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half false false

private def box_1111100 : RayRectangle := box_111110.half true false

private def pw595 := cornerPower qLo qHi (81999163/67108864:ℚ) (13738475540069,13738475540101) (by decide +kernel)

private def pw596 := cornerPower qLo qHi (43829957/67108864:ℚ) (5090587679291,5090587679317) (by decide +kernel)

private def pw597 := cornerPower qLo qHi (35441349/67108864:ℚ) (3635281220095,3635281220122) (by decide +kernel)

private def pw598 := cornerPower qLo qHi (27052741/67108864:ℚ) (2369319043176,2369319043202) (by decide +kernel)

private def pt156 : CornerPoint qLo qHi := ⟨pw148,pw565,![pw595,pw596,pw597,pw598]⟩

private theorem check_1111100 : CornerCheck form profiles criticalQ box_1111100 :=
  cornerCheck_leaf box_1111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt147 pt151 pt154 pt156 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap28Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private def box_1111101 : RayRectangle := box_111110.half true true

private def pw599 := cornerPower qLo qHi (42701137/33554432:ℚ) (14653082912530,14653082912571) (by decide +kernel)

private def pw600 := cornerPower qLo qHi (24407727/33554432:ℚ) (6038407728589,6038407728612) (by decide +kernel)

private def pw601 := cornerPower qLo qHi (16019119/33554432:ℚ) (3097780830830,3097780830857) (by decide +kernel)

private def pt157 : CornerPoint qLo qHi := ⟨pw148,pw0,![pw599,pw600,pw601,pw601]⟩

private theorem check_1111101 : CornerCheck form profiles criticalQ box_1111101 :=
  cornerCheck_leaf box_1111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt151 pt152 pt156 pt157 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap29Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private theorem check_111110 : CornerCheck form profiles criticalQ box_111110 :=
  cornerCheck_split box_111110 true check_1111100 check_1111101

private def box_111111 : RayRectangle := box_11111.half false true

private def pw602 := cornerPower qLo qHi (11602161/8388608:ℚ) (16720157475151,16720157475212) (by decide +kernel)

private def pw603 := cornerPower qLo qHi (5175055/8388608:ℚ) (4650660120890,4650660120917) (by decide +kernel)

private def pt158 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw602,pw603,pw603,pw603]⟩

private theorem check_111111 : CornerCheck form profiles criticalQ box_111111 :=
  cornerCheck_leaf box_111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt154 pt157 pt155 pt158 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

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

def weights : Fin 8 → Fin 4 → ℚ := ![![(29/100:ℚ), (29/100:ℚ), (21/100:ℚ), (21/100:ℚ)], ![(29/100:ℚ), (29/100:ℚ), (29/100:ℚ), (13/100:ℚ)], ![(91/300:ℚ), (91/300:ℚ), (59/300:ℚ), (59/300:ℚ)], ![(91/300:ℚ), (91/300:ℚ), (91/300:ℚ), (9/100:ℚ)], ![(19/60:ℚ), (29/100:ℚ), (59/300:ℚ), (59/300:ℚ)], ![(33/100:ℚ), (29/100:ℚ), (29/100:ℚ), (9/100:ℚ)], ![(107/300:ℚ), (107/300:ℚ), (59/300:ℚ), (9/100:ℚ)], ![(127/300:ℚ), (29/100:ℚ), (59/300:ℚ), (9/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(32536271/100000000:ℚ), (337671561/1000000000:ℚ), (336965729/1000000000:ℚ)], ![(41481021/125000000:ℚ), (331876021/1000000000:ℚ), (336275811/1000000000:ℚ)], ![(315586223/1000000000:ℚ), (170685257/500000000:ℚ), (343043263/1000000000:ℚ)], ![(40969631/125000000:ℚ), (6660419/20000000:ℚ), (169611001/500000000:ℚ)], ![(7878929/25000000:ℚ), (170014273/500000000:ℚ), (172407147/500000000:ℚ)], ![(320813657/1000000000:ℚ), (333402889/1000000000:ℚ), (172891727/500000000:ℚ)], ![(135975303/500000000:ℚ), (361786457/1000000000:ℚ), (366262937/1000000000:ℚ)], ![(137516813/500000000:ℚ), (173703799/500000000:ℚ), (47194847/125000000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) (j : Fin 8) :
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

end HlawkaCompactBox11Chart2
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![x, y, 1]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(29/100:ℚ), (29/100:ℚ), (21/100:ℚ), (21/100:ℚ)], ![(29/100:ℚ), (29/100:ℚ), (29/100:ℚ), (13/100:ℚ)], ![(91/300:ℚ), (91/300:ℚ), (59/300:ℚ), (59/300:ℚ)], ![(91/300:ℚ), (91/300:ℚ), (91/300:ℚ), (9/100:ℚ)], ![(19/60:ℚ), (29/100:ℚ), (59/300:ℚ), (59/300:ℚ)], ![(33/100:ℚ), (29/100:ℚ), (29/100:ℚ), (9/100:ℚ)], ![(107/300:ℚ), (107/300:ℚ), (59/300:ℚ), (9/100:ℚ)], ![(127/300:ℚ), (29/100:ℚ), (59/300:ℚ), (9/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(32536271/100000000:ℚ), (337671561/1000000000:ℚ), (336965729/1000000000:ℚ)], ![(41481021/125000000:ℚ), (331876021/1000000000:ℚ), (336275811/1000000000:ℚ)], ![(315586223/1000000000:ℚ), (170685257/500000000:ℚ), (343043263/1000000000:ℚ)], ![(40969631/125000000:ℚ), (6660419/20000000:ℚ), (169611001/500000000:ℚ)], ![(7878929/25000000:ℚ), (170014273/500000000:ℚ), (172407147/500000000:ℚ)], ![(320813657/1000000000:ℚ), (333402889/1000000000:ℚ), (172891727/500000000:ℚ)], ![(135975303/500000000:ℚ), (361786457/1000000000:ℚ), (366262937/1000000000:ℚ)], ![(137516813/500000000:ℚ), (173703799/500000000:ℚ), (47194847/125000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  refine ⟨cornerShift 2 HlawkaCompactBox11Chart2.center x y,?_⟩
  intro j
  have H := HlawkaCompactBox11Chart2.verified x y hx hy j
  fin_cases j <;> exact H


#print axioms solution

