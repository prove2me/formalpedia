-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_sorted_compact_interior_band_100_1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T14:19:01.038328+00:00
-- url     : https://prove2.me/submissions/ad8e1910-719b-4eef-af16-8f048c0f48c2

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

namespace HlawkaCompactBox1000Chart1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

def center : Fin 3 → ℚ := ![(-583277/2097152:ℚ), (-22603/1048576:ℚ), (139359/524288:ℚ)]

private def form : CornerChart := cornerChartOf 1 center

private def profiles : List CornerProfile := [
  cornerProfileOf 1 ![(91/300:ℚ), (91/300:ℚ), (59/300:ℚ), (59/300:ℚ)] ![(159888783/500000000:ℚ), (170066439/500000000:ℚ), (85022389/250000000:ℚ)],
  cornerProfileOf 1 ![(19/60:ℚ), (29/100:ℚ), (59/300:ℚ), (59/300:ℚ)] ![(63955579/200000000:ℚ), (34001577/100000000:ℚ), (68041267/200000000:ℚ)],
  cornerProfileOf 1 ![(103/300:ℚ), (103/300:ℚ), (47/300:ℚ), (47/300:ℚ)] ![(279709439/1000000000:ℚ), (71859861/200000000:ℚ), (45123907/125000000:ℚ)],
  cornerProfileOf 1 ![(103/300:ℚ), (103/300:ℚ), (59/300:ℚ), (7/60:ℚ)] ![(27958681/100000000:ℚ), (178765681/500000000:ℚ), (90720457/250000000:ℚ)],
  cornerProfileOf 1 ![(37/100:ℚ), (103/300:ℚ), (59/300:ℚ), (9/100:ℚ)] ![(53029093/200000000:ℚ), (181787819/500000000:ℚ), (371278897/1000000000:ℚ)],
  cornerProfileOf 1 ![(119/300:ℚ), (29/100:ℚ), (47/300:ℚ), (47/300:ℚ)] ![(281639877/1000000000:ℚ), (362405633/1000000000:ℚ), (35595449/100000000:ℚ)],
  cornerProfileOf 1 ![(119/300:ℚ), (29/100:ℚ), (59/300:ℚ), (7/60:ℚ)] ![(140509787/500000000:ℚ), (356335207/1000000000:ℚ), (362645219/1000000000:ℚ)],
  cornerProfileOf 1 ![(119/300:ℚ), (19/60:ℚ), (59/300:ℚ), (9/100:ℚ)] ![(132833701/500000000:ℚ), (356991957/1000000000:ℚ), (377340641/1000000000:ℚ)],
  cornerProfileOf 1 ![(119/300:ℚ), (103/300:ℚ), (13/100:ℚ), (13/100:ℚ)] ![(249761347/1000000000:ℚ), (187460069/500000000:ℚ), (75063703/200000000:ℚ)],
  cornerProfileOf 1 ![(119/300:ℚ), (103/300:ℚ), (17/100:ℚ), (9/100:ℚ)] ![(249761347/1000000000:ℚ), (46224297/125000000:ℚ), (380444277/1000000000:ℚ)]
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

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (2077787/4194304:ℚ) (3284680368467,3284680368494) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (6310821/4194304:ℚ) (19107923292423,19107923292509) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw2,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (1307929/4194304:ℚ) (1577207875394,1577207875417) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (3405081/4194304:ℚ) (7186367956094,7186367956113) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (4983527/4194304:ℚ) (13142473076632,13142473076659) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (301321/2097152:ℚ) (461859403513,461859403525) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (2398473/2097152:ℚ) (12371179822415,12371179822435) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (1795831/2097152:ℚ) (7820416460445,7820416460461) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (343125/1048576:ℚ) (1702391035021,1702391035044) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (181163/1048576:ℚ) (618611366248,618611366263) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (867413/1048576:ℚ) (7403555224106,7403555224124) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (705451/1048576:ℚ) (5335505292087,5335505292112) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw11,pw12,pw13,pw14]⟩

private def gap0Cap : ℚ := pw3.cert.values.hi

private theorem gap0 : MomentGapBound criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentGapBound_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap1Cap : ℚ := cornerSeparatedError qHi (-1:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap1 : MomentGapBound criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentGapBound_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_000 : CornerCheck form profiles criticalQ box_000 :=
  cornerCheck_leaf box_000 qloPos qBounds.1 qBounds.2 qOne.le
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half false false

private def box_00100 : RayRectangle := box_0010.half true false

private def pw17 := cornerPower qLo qHi (115375/524288:ℚ) (907723129038,907723129055) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (508591/524288:ℚ) (9529640525396,9529640525402) (by decide +kernel)

private def pw19 := cornerPower qLo qHi (539985/524288:ℚ) (10478670594656,10478670594662) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw17,pw18,pw19,pw17]⟩

private def pw20 := cornerPower qLo qHi (64571/8388608:ℚ) (4466221166,4466221169) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (4129733/8388608:ℚ) (3252365743389,3252365743417) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (8453179/8388608:ℚ) (10122276281556,10122276281560) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw20,pw21,pw22,pw21]⟩

private def pw23 := cornerPower qLo qHi (834429/8388608:ℚ) (257864332769,257864332778) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (5457027/8388608:ℚ) (5058641854862,5058641854888) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (7125885/8388608:ℚ) (7721535591906,7721535591923) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (3359875/8388608:ℚ) (2345246814345,2345246814371) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw23,pw24,pw25,pw26]⟩

private def pw27 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw28 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap2Cap : ℚ := cornerSeparatedError qHi (-1/2:ℚ) (-1/4:ℚ) pw28.cert.values.hi

private theorem gap2 : MomentGapBound criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentGapBound_rational_separated pw28 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_00100 : CornerCheck form profiles criticalQ box_00100 :=
  cornerCheck_leaf box_00100 qloPos qBounds.1 qBounds.2 qOne.le
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_00101 : RayRectangle := box_0010.half true true

private def pw29 := cornerPower qLo qHi (538071/4194304:ℚ) (385920845292,385920845303) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (4732375/4194304:ℚ) (12108282375287,12108282375306) (by decide +kernel)

private def pw31 := cornerPower qLo qHi (3656233/4194304:ℚ) (8044424162340,8044424162354) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw29,pw30,pw31,pw29]⟩

private def pw32 := cornerPower qLo qHi (1604287/8388608:ℚ) (726692235261,726692235276) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (6784321/8388608:ℚ) (7143196389580,7143196389599) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (5798591/8388608:ℚ) (5569595409553,5569595409578) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (2590017/8388608:ℚ) (1552584662003,1552584662025) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw32,pw33,pw34,pw35]⟩

private def gap3Cap : ℚ := pw27.cert.values.hi

private theorem gap3 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentGapBound_rational_uniform pw27 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_00101 : CornerCheck form profiles criticalQ box_00101 :=
  cornerCheck_leaf box_00101 qloPos qBounds.1 qBounds.2 qOne.le
    pt4 pt7 pt6 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private theorem check_0010 : CornerCheck form profiles criticalQ box_0010 :=
  cornerCheck_split box_0010 true check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half false true

private def box_00110 : RayRectangle := box_0011.half true false

private def pw36 := cornerPower qLo qHi (1757429/4194304:ℚ) (2519007802210,2519007802236) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (1388299/4194304:ℚ) (1733555018800,1733555018823) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (2806005/4194304:ℚ) (5288235360263,5288235360289) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (2436875/4194304:ℚ) (4228862844191,4228862844219) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw36,pw37,pw38,pw39]⟩

private def gap4Cap : ℚ := pw15.cert.values.hi

private theorem gap4 : MomentGapBound criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentGapBound_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_00110 : CornerCheck form profiles criticalQ box_00110 :=
  cornerCheck_leaf box_00110 qloPos qBounds.1 qBounds.2 qOne.le
    pt5 pt6 pt3 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_00111 : RayRectangle := box_0011.half true true

private def box_001110 : RayRectangle := box_00111.half false false

private def pw40 := cornerPower qLo qHi (4349287/16777216:ℚ) (1176883805141,1176883805161) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (8233625/16777216:ℚ) (3236252686116,3236252686144) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (12737895/16777216:ℚ) (6462540073408,6462540073430) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw40,pw41,pw42,pw41]⟩

private def pw43 := cornerPower qLo qHi (5889003/16777216:ℚ) (1902620751968,1902620751992) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (10888213/16777216:ℚ) (5039671511590,5039671511617) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (10083307/16777216:ℚ) (4462086611696,4462086611724) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (6693909/16777216:ℚ) (2330968572289,2330968572315) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw43,pw44,pw45,pw46]⟩

private theorem check_001110 : CornerCheck form profiles criticalQ box_001110 :=
  cornerCheck_leaf box_001110 qloPos qBounds.1 qBounds.2 qOne.le
    pt6 pt8 pt10 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_001111 : RayRectangle := box_00111.half false true

private def box_0011110 : RayRectangle := box_001111.half true false

private def pw47 := cornerPower qLo qHi (5119145/16777216:ℚ) (1523758793832,1523758793854) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (9560919/16777216:ℚ) (4101285953758,4101285953785) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (11410601/16777216:ℚ) (5428242563587,5428242563612) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (7463767/16777216:ℚ) (2769942169721,2769942169748) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw15,pw27,![pw47,pw48,pw49,pw50]⟩

private def pw51 := cornerPower qLo qHi (3899787/8388608:ℚ) (2970050190106,2970050190133) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (3440245/8388608:ℚ) (2434782542595,2434782542621) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (4948363/8388608:ℚ) (4331932313817,4331932313844) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (4488821/8388608:ℚ) (3711858113733,3711858113761) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw7,pw27,![pw51,pw52,pw53,pw54]⟩

private def pw55 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw56 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap5Cap : ℚ := cornerSeparatedError qHi (-1/4:ℚ) (-1/8:ℚ) pw56.cert.values.hi

private theorem gap5 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentGapBound_rational_separated pw56 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0011110 : CornerCheck form profiles criticalQ box_0011110 :=
  cornerCheck_leaf box_0011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt10 pt12 pt9 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_0011111 : RayRectangle := box_001111.half true true

private def box_00111110 : RayRectangle := box_0011111.half false false

private def pw57 := cornerPower qLo qHi (12918719/33554432:ℚ) (2202849351155,2202849351180) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (16441409/33554432:ℚ) (3228207238073,3228207238101) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (21307327/33554432:ℚ) (4868691272296,4868691272323) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw27,pw27,![pw57,pw58,pw59,pw58]⟩

private def pw60 := cornerPower qLo qHi (14458435/33554432:ℚ) (2633251694677,2633251694704) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (19095997/33554432:ℚ) (4092504892630,4092504892657) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (18652739/33554432:ℚ) (3942965949201,3942965949228) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (14901693/33554432:ℚ) (2762346065003,2762346065030) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw27,pw7,![pw60,pw61,pw62,pw63]⟩

private def gap6Cap : ℚ := pw55.cert.values.hi

private theorem gap6 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentGapBound_rational_uniform pw55 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_00111110 : CornerCheck form profiles criticalQ box_00111110 :=
  cornerCheck_leaf box_00111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt12 pt11 pt14 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_00111111 : RayRectangle := box_0011111.half false true

private def box_001111110 : RayRectangle := box_00111111.half true false

private def pw64 := cornerPower qLo qHi (13688577/33554432:ℚ) (2414509588462,2414509588489) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (17768703/33554432:ℚ) (3650909809644,3650909809672) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (19980033/33554432:ℚ) (4396831716219,4396831716246) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (15671551/33554432:ℚ) (2991929179571,2991929179598) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw27,pw55,![pw64,pw65,pw66,pw67]⟩

private def pw68 := cornerPower qLo qHi (8184503/16777216:ℚ) (3205704371060,3205704371087) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (7544137/16777216:ℚ) (2817365189128,2817365189155) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (9233079/16777216:ℚ) (3880636599746,3880636599774) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (8592713/16777216:ℚ) (3462791936397,3462791936425) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw7,pw55,![pw68,pw69,pw70,pw71]⟩

private def pw72 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw73 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap7Cap : ℚ := cornerSeparatedError qHi (-1/8:ℚ) (-1/16:ℚ) pw73.cert.values.hi

private theorem gap7 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentGapBound_rational_separated pw73 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_001111110 : CornerCheck form profiles criticalQ box_001111110 :=
  cornerCheck_leaf box_001111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt14 pt16 pt13 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private def box_001111111 : RayRectangle := box_00111111.half true true

private def pw74 := cornerPower qLo qHi (1071179/2097152:ℚ) (3447933527933,3447933527961) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (1025973/2097152:ℚ) (3220169183513,3220169183540) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw74,pw75,pw74,pw75]⟩

private def gap8Cap : ℚ := pw72.cert.values.hi

private theorem gap8 : MomentGapBound criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentGapBound_rational_uniform pw72 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_001111111 : CornerCheck form profiles criticalQ box_001111111 :=
  cornerCheck_leaf box_001111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt16 pt15 pt17 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap8Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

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

private def pw76 := cornerPower qLo qHi (3885713/8388608:ℚ) (2953079458985,2953079459012) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (8080017/8388608:ℚ) (9423246971251,9423246971258) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (8697199/8388608:ℚ) (10589300681811,10589300681818) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw76,pw76,pw77,pw78]⟩

private def pw79 := cornerPower qLo qHi (5425429/8388608:ℚ) (5012295060979,5012295061005) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (1231125/8388608:ℚ) (477652074174,477652074186) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (7157483/8388608:ℚ) (7775873885710,7775873885726) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw79,pw80,pw79,pw81]⟩

private def gap9Cap : ℚ := pw15.cert.values.hi

private theorem gap9 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentGapBound_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0100 : CornerCheck form profiles criticalQ box_0100 :=
  cornerCheck_leaf box_0100 qloPos qBounds.1 qBounds.2 qOne.le
    pt2 pt3 pt19 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_0101 : RayRectangle := box_010.half false true

private def pw82 := cornerPower qLo qHi (3283071/4194304:ℚ) (6782538632225,6782538632245) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (5105537/4194304:ℚ) (13656094475513,13656094475544) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw82,pw82,pw82,pw83]⟩

private def pw84 := cornerPower qLo qHi (4052929/4194304:ℚ) (9471057381944,9471057381950) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (1955777/4194304:ℚ) (2984266621369,2984266621397) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (4335679/4194304:ℚ) (10539476697741,10539476697748) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw84,pw85,pw85,pw86]⟩

private def gap10Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (1:ℚ) pw16.cert.values.hi

private theorem gap10 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentGapBound_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0101 : CornerCheck form profiles criticalQ box_0101 :=
  cornerCheck_leaf box_0101 qloPos qBounds.1 qBounds.2 qOne.le
    pt19 pt20 pt21 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private theorem check_010 : CornerCheck form profiles criticalQ box_010 :=
  cornerCheck_split box_010 false check_0100 check_0101

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def pw87 := cornerPower qLo qHi (6195287/8388608:ℚ) (6185485750554,6185485750577) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (96169/8388608:ℚ) (8397208077,8397208080) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (4098135/8388608:ℚ) (3213012369577,3213012369605) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (6387625/8388608:ℚ) (6492603986851,6492603986873) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw87,pw88,pw89,pw90]⟩

private theorem check_01100 : CornerCheck form profiles criticalQ box_01100 :=
  cornerCheck_leaf box_01100 qloPos qBounds.1 qBounds.2 qOne.le
    pt3 pt9 pt20 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_01101 : RayRectangle := box_0110.half true true

private def box_011010 : RayRectangle := box_01101.half false false

private def box_0110100 : RayRectangle := box_011010.half true false

private def pw91 := cornerPower qLo qHi (9710145/16777216:ℚ) (4203205554915,4203205554942) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (2872767/16777216:ℚ) (609893274668,609893274683) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (11261375/16777216:ℚ) (5316157739762,5316157739787) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw91,pw92,pw91,pw93]⟩

private def pw94 := cornerPower qLo qHi (10480003/16777216:ℚ) (4743506044045,4743506044072) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (4200061/16777216:ℚ) (1113529282549,1113529282568) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (8382851/16777216:ℚ) (3329708259346,3329708259373) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (10491517/16777216:ℚ) (4751768759173,4751768759200) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw15,pw27,![pw94,pw95,pw96,pw97]⟩

private def gap11Cap : ℚ := pw27.cert.values.hi

private theorem gap11 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentGapBound_rational_uniform pw27 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110100 : CornerCheck form profiles criticalQ box_0110100 :=
  cornerCheck_leaf box_0110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt9 pt13 pt24 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_0110101 : RayRectangle := box_011010.half true true

private def box_01101010 : RayRectangle := box_0110101.half false false

private def box_011010100 : RayRectangle := box_01101010.half true false

private def pw98 := cornerPower qLo qHi (18279577/33554432:ℚ) (3818674561264,3818674561292) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (11080551/33554432:ℚ) (1727166543766,1727166543789) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (19469159/33554432:ℚ) (4219981877671,4219981877698) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw27,pw27,![pw98,pw99,pw98,pw100]⟩

private def pw101 := cornerPower qLo qHi (19049435/33554432:ℚ) (4076700145535,4076700145563) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (12407845/33554432:ℚ) (2066385536952,2066385536977) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (16952283/33554432:ℚ) (3388630600877,3388630600905) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (18699301/33554432:ℚ) (3958577566196,3958577566224) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw27,pw55,![pw101,pw102,pw103,pw104]⟩

private def gap12Cap : ℚ := pw55.cert.values.hi

private theorem gap12 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentGapBound_rational_uniform pw55 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_011010100 : CornerCheck form profiles criticalQ box_011010100 :=
  cornerCheck_leaf box_011010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt13 pt17 pt26 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private def box_011010101 : RayRectangle := box_01101010.half true true

private def pw105 := cornerPower qLo qHi (19819293/33554432:ℚ) (4340899458945,4340899458972) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (13735139/33554432:ℚ) (2427539843107,2427539843134) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (15624989/33554432:ℚ) (2977852110956,2977852110984) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (17929443/33554432:ℚ) (3703394720673,3703394720701) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw27,pw7,![pw105,pw106,pw107,pw108]⟩

private theorem check_011010101 : CornerCheck form profiles criticalQ box_011010101 :=
  cornerCheck_leaf box_011010101 qloPos qBounds.1 qBounds.2 qOne.le
    pt17 pt18 pt27 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap8Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private theorem check_01101010 : CornerCheck form profiles criticalQ box_01101010 :=
  cornerCheck_split box_01101010 true check_011010100 check_011010101

private def box_01101011 : RayRectangle := box_0110101.half false true

private def pw109 := cornerPower qLo qHi (11249861/16777216:ℚ) (5307545388303,5307545388328) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (5527355/16777216:ℚ) (1720786777912,1720786777935) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (7055557/16777216:ℚ) (2533699990479,2533699990505) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (9721659/16777216:ℚ) (4211107803731,4211107803759) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw109,pw110,pw111,pw112]⟩

private def gap13Cap : ℚ := cornerSeparatedError qHi (1/8:ℚ) (1/4:ℚ) pw56.cert.values.hi

private theorem gap13 : MomentGapBound criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentGapBound_rational_separated pw56 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_01101011 : CornerCheck form profiles criticalQ box_01101011 :=
  cornerCheck_leaf box_01101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt26 pt28 pt25 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private theorem check_0110101 : CornerCheck form profiles criticalQ box_0110101 :=
  cornerCheck_split box_0110101 false check_01101010 check_01101011

private theorem check_011010 : CornerCheck form profiles criticalQ box_011010 :=
  cornerCheck_split box_011010 true check_0110100 check_0110101

private def box_011011 : RayRectangle := box_01101.half false true

private def pw113 := cornerPower qLo qHi (6965145/8388608:ℚ) (7447299902652,7447299902670) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (1423463/8388608:ℚ) (601220936176,601220936191) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (2770841/8388608:ℚ) (1727861558207,1727861558230) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (5617767/8388608:ℚ) (5296836140031,5296836140057) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw113,pw114,pw115,pw116]⟩

private def gap14Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (1/2:ℚ) pw28.cert.values.hi

private theorem gap14 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentGapBound_rational_separated pw28 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_011011 : CornerCheck form profiles criticalQ box_011011 :=
  cornerCheck_leaf box_011011 qloPos qBounds.1 qBounds.2 qOne.le
    pt24 pt29 pt23 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private theorem check_01101 : CornerCheck form profiles criticalQ box_01101 :=
  cornerCheck_split box_01101 false check_011010 check_011011

private theorem check_0110 : CornerCheck form profiles criticalQ box_0110 :=
  cornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def box_01110 : RayRectangle := box_0111.half true false

private def pw117 := cornerPower qLo qHi (2218929/2097152:ℚ) (10935860806897,10935860806907) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (646065/2097152:ℚ) (1547118463779,1547118463802) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (1975375/2097152:ℚ) (9095406427611,9095406427620) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw117,pw118,pw118,pw119]⟩

private theorem check_01110 : CornerCheck form profiles criticalQ box_01110 :=
  cornerCheck_leaf box_01110 qloPos qBounds.1 qBounds.2 qOne.le
    pt20 pt23 pt22 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_01111 : RayRectangle := box_0111.half true true

private def box_011110 : RayRectangle := box_01111.half true false

private def pw120 := cornerPower qLo qHi (822527/1048576:ℚ) (6805594986750,6805594986770) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (94977/1048576:ℚ) (222286704823,222286704831) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (429311/1048576:ℚ) (2428327882713,2428327882739) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (750337/1048576:ℚ) (5883502229633,5883502229657) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw3,pw27,![pw120,pw121,pw122,pw123]⟩

private def pw124 := cornerPower qLo qHi (9260645/8388608:ℚ) (11697047586836,11697047586851) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (1920613/8388608:ℚ) (966557514582,966557514601) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (7516571/8388608:ℚ) (8403198484008,8403198484021) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw0,pw27,![pw124,pw125,pw125,pw126]⟩

private theorem check_011110 : CornerCheck form profiles criticalQ box_011110 :=
  cornerCheck_leaf box_011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt23 pt32 pt31 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_011111 : RayRectangle := box_01111.half true true

private def box_0111110 : RayRectangle := box_011111.half false false

private def pw127 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (15840861/16777216:ℚ) (9129968339445,9129968339454) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (1160797/16777216:ℚ) (145044465453,145044465460) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (5355101/16777216:ℚ) (1636568974906,1636568974929) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (13519267/16777216:ℚ) (7102041674195,7102041674214) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw127,pw27,![pw128,pw129,pw130,pw131]⟩

private def pw132 := cornerPower qLo qHi (16610719/16777216:ℚ) (9843165588774,9843165588778) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (166497/16777216:ℚ) (6680719716,6680719720) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (4027807/16777216:ℚ) (1042019905708,1042019905727) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (12749409/16777216:ℚ) (6471801237727,6471801237749) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw127,pw7,![pw132,pw133,pw134,pw135]⟩

private def gap15Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (3/4:ℚ) pw16.cert.values.hi

private theorem gap15 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentGapBound_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0111110 : CornerCheck form profiles criticalQ box_0111110 :=
  cornerCheck_leaf box_0111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt32 pt30 pt34 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_0111111 : RayRectangle := box_011111.half false true

private def box_01111110 : RayRectangle := box_0111111.half true false

private def pw136 := cornerPower qLo qHi (8112895/8388608:ℚ) (9484092538910,9484092538916) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (248575/8388608:ℚ) (37827607216,37827607221) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (2345727/8388608:ℚ) (1326972874944,1326972874965) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (6567169/8388608:ℚ) (6784220110681,6784220110701) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw127,pw55,![pw136,pw137,pw138,pw139]⟩

private def pw140 := cornerPower qLo qHi (18906219/16777216:ℚ) (12084688040228,12084688040246) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (3177579/16777216:ℚ) (715597456254,715597456269) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (14648213/16777216:ℚ) (8064730137066,8064730137081) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw0,pw55,![pw140,pw141,pw141,pw142]⟩

private def pw143 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap16Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (1:ℚ) pw143.cert.values.hi

private theorem gap16 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentGapBound_rational_separated pw143 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_01111110 : CornerCheck form profiles criticalQ box_01111110 :=
  cornerCheck_leaf box_01111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt34 pt36 pt33 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private def box_01111111 : RayRectangle := box_0111111.half true true

private def pw144 := cornerPower qLo qHi (4822787/4194304:ℚ) (12476973038541,12476973038562) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (628483/4194304:ℚ) (493639856116,493639856129) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (3565821/4194304:ℚ) (7731425282113,7731425282129) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw144,pw145,pw145,pw146]⟩

private theorem check_01111111 : CornerCheck form profiles criticalQ box_01111111 :=
  cornerCheck_leaf box_01111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt36 pt35 pt37 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap8Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private theorem check_0111111 : CornerCheck form profiles criticalQ box_0111111 :=
  cornerCheck_split box_0111111 true check_01111110 check_01111111

private theorem check_011111 : CornerCheck form profiles criticalQ box_011111 :=
  cornerCheck_split box_011111 false check_0111110 check_0111111

private theorem check_01111 : CornerCheck form profiles criticalQ box_01111 :=
  cornerCheck_split box_01111 true check_011110 check_011111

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

private def box_10000 : RayRectangle := box_1000.half true false

private def pw147 := cornerPower qLo qHi (76571/2097152:ℚ) (52663830885,52663830890) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (2698011/2097152:ℚ) (14907910652379,14907910652422) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (1496293/2097152:ℚ) (5856302118704,5856302118728) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw147,pw148,pw149,pw147]⟩

private def pw150 := cornerPower qLo qHi (2374145/8388608:ℚ) (1352542870850,1352542870871) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (8111615/8388608:ℚ) (9481721007685,9481721007692) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (4471297/8388608:ℚ) (3688916980032,3688916980060) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (1820159/8388608:ℚ) (887666184572,887666184590) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw150,pw151,pw152,pw153]⟩

private theorem check_10000 : CornerCheck form profiles criticalQ box_10000 :=
  cornerCheck_leaf box_10000 qloPos qBounds.1 qBounds.2 qOne.le
    pt7 pt39 pt8 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_10001 : RayRectangle := box_1000.half true true

private def pw154 := cornerPower qLo qHi (231787/4194304:ℚ) (101577470147,101577470153) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (6059669/4194304:ℚ) (17916763832683,17916763832756) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (2328939/4194304:ℚ) (3935856377730,3935856377758) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw154,pw155,pw156,pw154]⟩

private def pw157 := cornerPower qLo qHi (3144003/8388608:ℚ) (2110950108663,2110950108688) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (9438909/8388608:ℚ) (12055927801486,12055927801504) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (1050301/8388608:ℚ) (371336539771,371336539782) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw157,pw158,pw157,pw159]⟩

private theorem check_10001 : CornerCheck form profiles criticalQ box_10001 :=
  cornerCheck_leaf box_10001 qloPos qBounds.1 qBounds.2 qOne.le
    pt39 pt41 pt40 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_1000 : CornerCheck form profiles criticalQ box_1000 :=
  cornerCheck_split box_1000 true check_10000 check_10001

private def box_1001 : RayRectangle := box_100.half false true

private def box_10010 : RayRectangle := box_1001.half true false

private def box_100100 : RayRectangle := box_10010.half false false

private def pw160 := cornerPower qLo qHi (7428719/16777216:ℚ) (2749354955044,2749354955070) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (13542801/16777216:ℚ) (7121646627883,7121646627902) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (5154193/16777216:ℚ) (1540326752148,1540326752170) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw160,pw161,pw160,pw162]⟩

private theorem check_100100 : CornerCheck form profiles criticalQ box_100100 :=
  cornerCheck_leaf box_100100 qloPos qBounds.1 qBounds.2 qOne.le
    pt8 pt40 pt11 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_100101 : RayRectangle := box_10010.half false true

private def box_1001010 : RayRectangle := box_100101.half true false

private def box_10010100 : RayRectangle := box_1001010.half false false

private def pw163 := cornerPower qLo qHi (6658861/16777216:ℚ) (2311654547476,2311654547502) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (12215507/16777216:ℚ) (6047541471632,6047541471655) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (8756013/16777216:ℚ) (3567674264409,3567674264437) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (5924051/16777216:ℚ) (1920599000378,1920599000402) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw15,pw27,![pw163,pw164,pw165,pw166]⟩

private def pw167 := cornerPower qLo qHi (15998151/33554432:ℚ) (3091356591188,3091356591216) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (21750585/33554432:ℚ) (5030196207627,5030196207653) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (13361977/33554432:ℚ) (2323841525451,2323841525476) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw27,pw27,![pw167,pw168,pw167,pw169]⟩

private theorem check_10010100 : CornerCheck form profiles criticalQ box_10010100 :=
  cornerCheck_leaf box_10010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt11 pt44 pt15 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_10010101 : RayRectangle := box_1001010.half false true

private def box_100101010 : RayRectangle := box_10010101.half true false

private def box_1001010100 : RayRectangle := box_100101010.half false false

private def pw170 := cornerPower qLo qHi (15228293/33554432:ℚ) (2858916546529,2858916546557) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (20423291/33554432:ℚ) (4552435301008,4552435301035) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (17325445/33554432:ℚ) (3507615315368,3507615315395) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (14131835/33554432:ℚ) (2539599420263,2539599420289) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw27,pw55,![pw170,pw171,pw172,pw173]⟩

private def pw174 := cornerPower qLo qHi (31597299/67108864:ℚ) (3030479372012,3030479372040) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (35511565/67108864:ℚ) (3646703015078,3646703015105) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (35791603/67108864:ℚ) (3692387210779,3692387210807) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (31317261/67108864:ℚ) (2988020474596,2988020474624) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw55,pw7,![pw174,pw175,pw176,pw177]⟩

private def pw178 := cornerPower qLo qHi (33137015/67108864:ℚ) (3267849787321,3267849787348) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (38166153/67108864:ℚ) (4088116967384,4088116967412) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (29777545/67108864:ℚ) (2758550900342,2758550900369) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw55,pw55,![pw178,pw179,pw178,pw180]⟩

private def gap17Cap : ℚ := pw72.cert.values.hi

private theorem gap17 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentGapBound_rational_uniform pw72 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001010100 : CornerCheck form profiles criticalQ box_1001010100 :=
  cornerCheck_leaf box_1001010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt15 pt46 pt47 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_1001010101 : RayRectangle := box_100101010.half false true

private def pw181 := cornerPower qLo qHi (8954361/16777216:ℚ) (3696613372246,3696613372273) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (8871431/16777216:ℚ) (3642498010814,3642498010841) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (7905785/16777216:ℚ) (3034408476136,3034408476164) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (7822855/16777216:ℚ) (2984113655796,2984113655823) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw7,pw55,![pw181,pw182,pw183,pw184]⟩

private theorem check_1001010101 : CornerCheck form profiles criticalQ box_1001010101 :=
  cornerCheck_leaf box_1001010101 qloPos qBounds.1 qBounds.2 qOne.le
    pt47 pt48 pt18 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_100101010 : CornerCheck form profiles criticalQ box_100101010 :=
  cornerCheck_split box_100101010 false check_1001010100 check_1001010101

private def box_100101011 : RayRectangle := box_10010101.half true true

private def box_1001010110 : RayRectangle := box_100101011.half false false

private def pw185 := cornerPower qLo qHi (34676731/67108864:ℚ) (3511762186878,3511762186906) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (40820741/67108864:ℚ) (4547871402320,4547871402347) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (30482427/67108864:ℚ) (2862762077497,2862762077524) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (28237829/67108864:ℚ) (2535920259136,2535920259163) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw55,pw27,![pw185,pw186,pw187,pw188]⟩

private def gap18Cap : ℚ := cornerSeparatedError qHi (1/16:ℚ) (1/8:ℚ) pw73.cert.values.hi

private theorem gap18 : MomentGapBound criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentGapBound_rational_separated pw73 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001010110 : CornerCheck form profiles criticalQ box_1001010110 :=
  cornerCheck_leaf box_1001010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt46 pt45 pt48 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_1001010111 : RayRectangle := box_100101011.half false true

private def pw189 := cornerPower qLo qHi (4669645/8388608:ℚ) (3951627279998,3951627280026) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (4767539/8388608:ℚ) (4083730779669,4083730779696) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (3621069/8388608:ℚ) (2640714915657,2640714915684) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (3718963/8388608:ℚ) (2754757661737,2754757661764) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw7,pw27,![pw189,pw190,pw191,pw192]⟩

private theorem check_1001010111 : CornerCheck form profiles criticalQ box_1001010111 :=
  cornerCheck_leaf box_1001010111 qloPos qBounds.1 qBounds.2 qOne.le
    pt48 pt50 pt49 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private theorem check_100101011 : CornerCheck form profiles criticalQ box_100101011 :=
  cornerCheck_split box_100101011 false check_1001010110 check_1001010111

private theorem check_10010101 : CornerCheck form profiles criticalQ box_10010101 :=
  cornerCheck_split box_10010101 true check_100101010 check_100101011

private theorem check_1001010 : CornerCheck form profiles criticalQ box_1001010 :=
  cornerCheck_split box_1001010 false check_10010100 check_10010101

private def box_1001011 : RayRectangle := box_100101.half true true

private def box_10010110 : RayRectangle := box_1001011.half false false

private def pw193 := cornerPower qLo qHi (17537867/33554432:ℚ) (3576021918953,3576021918981) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (24405173/33554432:ℚ) (6037406296070,6037406296094) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (13343563/33554432:ℚ) (2318767790213,2318767790239) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (11822261/33554432:ℚ) (1913964029678,1913964029702) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw27,pw15,![pw193,pw194,pw195,pw196]⟩

private theorem check_10010110 : CornerCheck form profiles criticalQ box_10010110 :=
  cornerCheck_leaf box_10010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt44 pt43 pt45 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_10010111 : RayRectangle := box_1001011.half false true

private def box_100101110 : RayRectangle := box_10010111.half false false

private def pw197 := cornerPower qLo qHi (37756163/67108864:ℚ) (4018731506069,4018731506096) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (46129917/67108864:ℚ) (5520425082793,5520425082818) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (25173251/67108864:ℚ) (2113774467132,2113774467157) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (25158397/67108864:ℚ) (2111797921763,2111797921788) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw55,pw15,![pw197,pw198,pw199,pw200]⟩

private theorem check_100101110 : CornerCheck form profiles criticalQ box_100101110 :=
  cornerCheck_leaf box_100101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt45 pt52 pt50 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_100101111 : RayRectangle := box_10010111.half false true

private def pw201 := cornerPower qLo qHi (2527287/4194304:ℚ) (4480224578576,4480224578603) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (2715593/4194304:ℚ) (5020727486435,5020727486461) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (1478711/4194304:ℚ) (1915870128567,1915870128592) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (1667017/4194304:ℚ) (2316722536678,2316722536703) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw201,pw202,pw203,pw204]⟩

private theorem check_100101111 : CornerCheck form profiles criticalQ box_100101111 :=
  cornerCheck_leaf box_100101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt50 pt53 pt51 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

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

private def pw205 := cornerPower qLo qHi (8968435/16777216:ℚ) (3705826466794,3705826466822) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (16197389/16777216:ℚ) (9457794697117,9457794697124) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (4774131/16777216:ℚ) (1364227967911,1364227967933) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (3614477/16777216:ℚ) (877699857087,877699857104) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw205,pw206,pw207,pw208]⟩

private theorem check_100110 : CornerCheck form profiles criticalQ box_100110 :=
  cornerCheck_leaf box_100110 qloPos qBounds.1 qBounds.2 qOne.le
    pt40 pt42 pt43 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_100111 : RayRectangle := box_10011.half false true

private def box_1001110 : RayRectangle := box_100111.half false false

private def pw209 := cornerPower qLo qHi (20617299/33554432:ℚ) (4621167473885,4621167473912) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (29714349/33554432:ℚ) (8247833015991,8247833016005) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (8034387/33554432:ℚ) (1037671300169,1037671300188) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (8742829/33554432:ℚ) (1186387930834,1186387930854) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw27,pw3,![pw209,pw210,pw211,pw212]⟩

private theorem check_1001110 : CornerCheck form profiles criticalQ box_1001110 :=
  cornerCheck_leaf box_1001110 qloPos qBounds.1 qBounds.2 qOne.le
    pt43 pt55 pt52 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_1001111 : RayRectangle := box_100111.half false true

private def box_10011110 : RayRectangle := box_1001111.half true false

private def box_100111100 : RayRectangle := box_10011110.half false false

private def pw213 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (19077583/33554432:ℚ) (4086251848700,4086251848728) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (27059761/33554432:ℚ) (7110880760734,7110880760753) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (10688975/33554432:ℚ) (1631430995384,1631430995407) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (10282545/33554432:ℚ) (1534211253908,1534211253930) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw27,pw213,![pw214,pw215,pw216,pw217]⟩

private def pw218 := cornerPower qLo qHi (40835595/67108864:ℚ) (4550494629598,4550494629625) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (51439093/67108864:ℚ) (6560819557047,6560819557069) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (19864075/67108864:ℚ) (1452151854722,1452151854744) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (22078965/67108864:ℚ) (1717031411935,1717031411959) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw55,pw213,![pw218,pw219,pw220,pw221]⟩

private def gap19Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (3/8:ℚ) pw28.cert.values.hi

private theorem gap19 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentGapBound_rational_separated pw28 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_100111100 : CornerCheck form profiles criticalQ box_100111100 :=
  cornerCheck_leaf box_100111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt52 pt57 pt53 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private def box_100111101 : RayRectangle := box_10011110.half false true

private def pw222 := cornerPower qLo qHi (5439503/8388608:ℚ) (5032918844789,5032918844816) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (6094833/8388608:ℚ) (6027277396066,6027277396090) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (2293775/8388608:ℚ) (1280694862016,1280694862037) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (2949105/8388608:ℚ) (1907337537076,1907337537101) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw7,pw213,![pw222,pw223,pw224,pw225]⟩

private theorem check_100111101 : CornerCheck form profiles criticalQ box_100111101 :=
  cornerCheck_leaf box_100111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt53 pt58 pt54 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_10011110 : CornerCheck form profiles criticalQ box_10011110 :=
  cornerCheck_split box_10011110 false check_100111100 check_100111101

private def box_10011111 : RayRectangle := box_1001111.half true true

private def box_100111110 : RayRectangle := box_10011111.half false false

private def pw226 := cornerPower qLo qHi (43915027/67108864:ℚ) (5106256586400,5106256586426) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (56748269/67108864:ℚ) (7666047578631,7666047578648) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (14554899/67108864:ℚ) (887050500851,887050500869) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (18999533/67108864:ℚ) (1353262252474,1353262252495) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw55,pw3,![pw226,pw227,pw228,pw229]⟩

private def pw230 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def gap20Cap : ℚ := cornerSeparatedError qHi (3/8:ℚ) (1/2:ℚ) pw230.cert.values.hi

private theorem gap20 : MomentGapBound criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentGapBound_rational_separated pw230 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_100111110 : CornerCheck form profiles criticalQ box_100111110 :=
  cornerCheck_leaf box_100111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt57 pt56 pt58 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_100111111 : RayRectangle := box_10011111.half false true

private def pw231 := cornerPower qLo qHi (364027/524288:ℚ) (5608986212227,5608986212252) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (422405/524288:ℚ) (7100120905892,7100120905911) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (101883/524288:ℚ) (745331701209,745331701225) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (160261/524288:ℚ) (1528104739254,1528104739276) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw231,pw232,pw233,pw234]⟩

private theorem check_100111111 : CornerCheck form profiles criticalQ box_100111111 :=
  cornerCheck_leaf box_100111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt58 pt60 pt59 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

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

private def pw235 := cornerPower qLo qHi (1001645/4194304:ℚ) (1033329410135,1033329410154) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (7386963/4194304:ℚ) (24524113800842,24524113800993) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw235,pw236,pw235,pw235]⟩

private def pw237 := cornerPower qLo qHi (4683719/8388608:ℚ) (3970520725209,3970520725237) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (12093497/8388608:ℚ) (17856252324910,17856252324983) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (489415/8388608:ℚ) (110697105430,110697105437) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw237,pw238,pw239,pw239]⟩

private theorem check_1010 : CornerCheck form profiles criticalQ box_1010 :=
  cornerCheck_leaf box_1010 qloPos qBounds.1 qBounds.2 qOne.le
    pt41 pt62 pt42 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_1011 : RayRectangle := box_101.half false true

private def box_10110 : RayRectangle := box_1011.half false false

private def pw240 := cornerPower qLo qHi (12047867/16777216:ℚ) (5916528604870,5916528604894) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (21506565/16777216:ℚ) (14823134061482,14823134061525) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (535045/16777216:ℚ) (42498511322,42498511327) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw240,pw241,pw242,pw242]⟩

private theorem check_10110 : CornerCheck form profiles criticalQ box_10110 :=
  cornerCheck_leaf box_10110 qloPos qBounds.1 qBounds.2 qOne.le
    pt42 pt63 pt55 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_10111 : RayRectangle := box_1011.half false true

private def box_101110 : RayRectangle := box_10111.half true false

private def box_1011100 : RayRectangle := box_101110.half false false

private def pw243 := cornerPower qLo qHi (10508151/16777216:ℚ) (4763715075174,4763715075201) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (18851977/16777216:ℚ) (12029781924867,12029781924885) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (2119543/16777216:ℚ) (376657478249,376657478261) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (2074761/16777216:ℚ) (364122407176,364122407187) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw15,pw127,![pw243,pw244,pw245,pw246]⟩

private def pw247 := cornerPower qLo qHi (23696731/33554432:ℚ) (5762000101925,5762000101950) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (35023525/33554432:ℚ) (10702767542050,10702767542058) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (2725211/33554432:ℚ) (186997809982,186997809990) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (5663397/33554432:ℚ) (596132022715,596132022730) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw27,pw127,![pw247,pw248,pw249,pw250]⟩

private theorem check_1011100 : CornerCheck form profiles criticalQ box_1011100 :=
  cornerCheck_leaf box_1011100 qloPos qBounds.1 qBounds.2 qOne.le
    pt55 pt65 pt56 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_1011101 : RayRectangle := box_101110.half false true

private def box_10111010 : RayRectangle := box_1011101.half true false

private def box_101110100 : RayRectangle := box_10111010.half false false

private def pw251 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (22157015/33554432:ℚ) (5179985148587,5179985148613) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (32368937/33554432:ℚ) (9445839910358,9445839910364) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (5379799/33554432:ℚ) (549516101319,549516101332) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (7203113/33554432:ℚ) (872732283053,872732283070) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw27,pw251,![pw252,pw253,pw254,pw255]⟩

private def pw256 := cornerPower qLo qHi (46994459/67108864:ℚ) (5685303166878,5685303166902) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (62057445/67108864:ℚ) (8833513364795,8833513364805) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (9245723/67108864:ℚ) (432118093214,432118093226) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (15920101/67108864:ℚ) (1022495562918,1022495562937) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw55,pw251,![pw256,pw257,pw258,pw259]⟩

private def gap21Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (5/8:ℚ) pw16.cert.values.hi

private theorem gap21 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentGapBound_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_101110100 : CornerCheck form profiles criticalQ box_101110100 :=
  cornerCheck_leaf box_101110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt56 pt67 pt60 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private def box_101110101 : RayRectangle := box_10111010.half false true

private def pw260 := cornerPower qLo qHi (6209361/8388608:ℚ) (6207772015746,6207772015769) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (7422127/8388608:ℚ) (8236467439874,8236467439887) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (966481/8388608:ℚ) (325475358687,325475358698) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (2179247/8388608:ℚ) (1180834935764,1180834935784) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw7,pw251,![pw260,pw261,pw262,pw263]⟩

private theorem check_101110101 : CornerCheck form profiles criticalQ box_101110101 :=
  cornerCheck_leaf box_101110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt60 pt68 pt61 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_10111010 : CornerCheck form profiles criticalQ box_10111010 :=
  cornerCheck_split box_10111010 false check_101110100 check_101110101

private def box_10111011 : RayRectangle := box_1011101.half true true

private def pw264 := cornerPower qLo qHi (3297145/4194304:ℚ) (6828680206038,6828680206059) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (4042887/4194304:ℚ) (9433890705078,9433890705085) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (151417/4194304:ℚ) (51726720347,51726720352) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (897159/4194304:ℚ) (867775122753,867775122770) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw7,pw127,![pw264,pw265,pw266,pw267]⟩

private def pw268 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def gap22Cap : ℚ := cornerSeparatedError qHi (5/8:ℚ) (3/4:ℚ) pw268.cert.values.hi

private theorem gap22 : MomentGapBound criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentGapBound_rational_separated pw268 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10111011 : CornerCheck form profiles criticalQ box_10111011 :=
  cornerCheck_leaf box_10111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt67 pt66 pt69 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private theorem check_1011101 : CornerCheck form profiles criticalQ box_1011101 :=
  cornerCheck_split box_1011101 true check_10111010 check_10111011

private theorem check_101110 : CornerCheck form profiles criticalQ box_101110 :=
  cornerCheck_split box_101110 false check_1011100 check_1011101

private def box_101111 : RayRectangle := box_10111.half true true

private def box_1011110 : RayRectangle := box_101111.half false false

private def pw269 := cornerPower qLo qHi (26776163/33554432:ℚ) (6993123864244,6993123864264) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (40332701/33554432:ℚ) (13385982615290,13385982615319) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (2583965/33554432:ℚ) (171870950744,171870950752) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw27,pw0,![pw269,pw270,pw271,pw271]⟩

private theorem check_1011110 : CornerCheck form profiles criticalQ box_1011110 :=
  cornerCheck_leaf box_1011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt65 pt64 pt66 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_1011111 : RayRectangle := box_101111.half false true

private def box_10111110 : RayRectangle := box_1011111.half false false

private def pw272 := cornerPower qLo qHi (50073891/67108864:ℚ) (6286987845478,6286987845501) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (67366621/67108864:ℚ) (10060944837038,10060944837042) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (3936547/67108864:ℚ) (111649823081,111649823088) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (12840669/67108864:ℚ) (727264246344,727264246360) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw55,pw127,![pw272,pw273,pw274,pw275]⟩

private def pw276 := cornerPower qLo qHi (56232755/67108864:ℚ) (7555964276759,7555964276777) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (77984973/67108864:ℚ) (12687870884329,12687870884352) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (6681805/67108864:ℚ) (258254630516,258254630525) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw55,pw0,![pw276,pw277,pw278,pw278]⟩

private theorem check_10111110 : CornerCheck form profiles criticalQ box_10111110 :=
  cornerCheck_leaf box_10111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt66 pt71 pt72 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_10111111 : RayRectangle := box_1011111.half false true

private def pw279 := cornerPower qLo qHi (1841037/2097152:ℚ) (8134723665280,8134723665294) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (2353267/2097152:ℚ) (12003657004308,12003657004326) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (256115/2097152:ℚ) (356960644295,356960644306) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw279,pw280,pw281,pw281]⟩

private theorem check_10111111 : CornerCheck form profiles criticalQ box_10111111 :=
  cornerCheck_leaf box_10111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt72 pt73 pt70 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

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

private def pw282 := cornerPower qLo qHi (36958157/67108864:ℚ) (3884941009418,3884941009446) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (30150707/67108864:ℚ) (2813542287751,2813542287778) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (32763853/67108864:ℚ) (3209715805636,3209715805664) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (34345011/67108864:ℚ) (3458666509580,3458666509608) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw55,pw7,![pw282,pw283,pw284,pw285]⟩

private def pw286 := cornerPower qLo qHi (38497873/67108864:ℚ) (4144576446886,4144576446913) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (32805295/67108864:ℚ) (3216152930297,3216152930325) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (30109265/67108864:ℚ) (2807415385046,2807415385073) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw55,pw55,![pw286,pw287,pw288,pw287]⟩

private theorem check_1100000000 : CornerCheck form profiles criticalQ box_1100000000 :=
  cornerCheck_leaf box_1100000000 qloPos qBounds.1 qBounds.2 qOne.le
    pt18 pt49 pt75 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_1100000001 : RayRectangle := box_110000000.half false true

private def pw289 := cornerPower qLo qHi (20589151/33554432:ℚ) (4611171779126,4611171779153) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (15062433/33554432:ℚ) (2809721302501,2809721302528) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (14297695/33554432:ℚ) (2587003222668,2587003222695) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (17159585/33554432:ℚ) (3454542898058,3454542898085) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw27,pw55,![pw289,pw290,pw291,pw292]⟩

private theorem check_1100000001 : CornerCheck form profiles criticalQ box_1100000001 :=
  cornerCheck_leaf box_1100000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt75 pt76 pt28 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_110000000 : CornerCheck form profiles criticalQ box_110000000 :=
  cornerCheck_split box_110000000 false check_1100000000 check_1100000001

private def box_110000001 : RayRectangle := box_11000000.half true true

private def box_1100000010 : RayRectangle := box_110000001.half false false

private def pw293 := cornerPower qLo qHi (40037589/67108864:ℚ) (4410358965690,4410358965718) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (35459883/67108864:ℚ) (3638294797393,3638294797421) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (27454677/67108864:ℚ) (2425355088874,2425355088900) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (31265579/67108864:ℚ) (2980208723815,2980208723842) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw55,pw27,![pw293,pw294,pw295,pw296]⟩

private theorem check_1100000010 : CornerCheck form profiles criticalQ box_1100000010 :=
  cornerCheck_leaf box_1100000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt49 pt51 pt76 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_1100000011 : RayRectangle := box_110000001.half false true

private def pw297 := cornerPower qLo qHi (21359009/33554432:ℚ) (4887421776013,4887421776040) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (16389727/33554432:ℚ) (3212138527263,3212138527291) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (12970401/33554432:ℚ) (2216833345298,2216833345324) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw27,pw27,![pw297,pw298,pw299,pw298]⟩

private theorem check_1100000011 : CornerCheck form profiles criticalQ box_1100000011 :=
  cornerCheck_leaf box_1100000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt76 pt78 pt77 pt79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private theorem check_110000001 : CornerCheck form profiles criticalQ box_110000001 :=
  cornerCheck_split box_110000001 false check_1100000010 check_1100000011

private theorem check_11000000 : CornerCheck form profiles criticalQ box_11000000 :=
  cornerCheck_split box_11000000 true check_110000000 check_110000001

private def box_11000001 : RayRectangle := box_1100000.half false true

private def pw300 := cornerPower qLo qHi (12019719/16777216:ℚ) (5894634541512,5894634541536) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (6854649/16777216:ℚ) (2420305110090,2420305110116) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (5728263/16777216:ℚ) (1820970207777,1820970207801) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (8951801/16777216:ℚ) (3694938459954,3694938459982) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw15,pw27,![pw300,pw301,pw302,pw303]⟩

private theorem check_11000001 : CornerCheck form profiles criticalQ box_11000001 :=
  cornerCheck_leaf box_11000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt28 pt79 pt29 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_1100000 : CornerCheck form profiles criticalQ box_1100000 :=
  cornerCheck_split box_1100000 false check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half true true

private def box_11000010 : RayRectangle := box_1100001.half false false

private def box_110000100 : RayRectangle := box_11000010.half false false

private def pw304 := cornerPower qLo qHi (43117021/67108864:ℚ) (4959973407091,4959973407117) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (40769059/67108864:ℚ) (4538748674518,4538748674545) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (22145501/67108864:ℚ) (1725239796050,1725239796073) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (28186147/67108864:ℚ) (2528567844536,2528567844562) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw55,pw15,![pw304,pw305,pw306,pw307]⟩

private theorem check_110000100 : CornerCheck form profiles criticalQ box_110000100 :=
  cornerCheck_leaf box_110000100 qloPos qBounds.1 qBounds.2 qOne.le
    pt51 pt54 pt78 pt81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_110000101 : RayRectangle := box_11000010.half false true

private def pw308 := cornerPower qLo qHi (22898725/33554432:ℚ) (5457497648996,5457497649021) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (19044315/33554432:ℚ) (4074963618780,4074963618807) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (10315813/33554432:ℚ) (1542086077253,1542086077276) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (14850011/33554432:ℚ) (2747176965472,2747176965499) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw27,pw15,![pw308,pw309,pw310,pw311]⟩

private theorem check_110000101 : CornerCheck form profiles criticalQ box_110000101 :=
  cornerCheck_leaf box_110000101 qloPos qBounds.1 qBounds.2 qOne.le
    pt78 pt81 pt79 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_11000010 : CornerCheck form profiles criticalQ box_11000010 :=
  cornerCheck_split box_11000010 false check_110000100 check_110000101

private def box_11000011 : RayRectangle := box_1100001.half false true

private def pw312 := cornerPower qLo qHi (12789577/16777216:ℚ) (6504148248604,6504148248626) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (8181943/16777216:ℚ) (3204115274163,3204115274191) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (4400969/16777216:ℚ) (1199126025605,1199126025625) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw312,pw313,pw314,pw313]⟩

private theorem check_11000011 : CornerCheck form profiles criticalQ box_11000011 :=
  cornerCheck_leaf box_11000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt79 pt82 pt80 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_1100001 : CornerCheck form profiles criticalQ box_1100001 :=
  cornerCheck_split box_1100001 false check_11000010 check_11000011

private theorem check_110000 : CornerCheck form profiles criticalQ box_110000 :=
  cornerCheck_split box_110000 true check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half false true

private def box_1100010 : RayRectangle := box_110001.half true false

private def pw315 := cornerPower qLo qHi (3675037/4194304:ℚ) (8110096527366,8110096527380) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (1043555/4194304:ℚ) (1102690226371,1102690226390) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (1053597/4194304:ℚ) (1119555616158,1119555616178) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (2616419/4194304:ℚ) (4733232067130,4733232067157) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw3,pw27,![pw315,pw316,pw317,pw318]⟩

private theorem check_1100010 : CornerCheck form profiles criticalQ box_1100010 :=
  cornerCheck_leaf box_1100010 qloPos qBounds.1 qBounds.2 qOne.le
    pt29 pt80 pt30 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_1100011 : RayRectangle := box_110001.half true true

private def pw319 := cornerPower qLo qHi (7735003/8388608:ℚ) (8793518876776,8793518876787) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (2750757/8388608:ℚ) (1708053407547,1708053407571) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (1443547/8388608:ℚ) (614721197085,614721197100) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (4847909/8388608:ℚ) (4193380348805,4193380348833) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw319,pw320,pw321,pw322]⟩

private theorem check_1100011 : CornerCheck form profiles criticalQ box_1100011 :=
  cornerCheck_leaf box_1100011 qloPos qBounds.1 qBounds.2 qOne.le
    pt80 pt83 pt84 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_110001 : CornerCheck form profiles criticalQ box_110001 :=
  cornerCheck_split box_110001 true check_1100010 check_1100011

private theorem check_11000 : CornerCheck form profiles criticalQ box_11000 :=
  cornerCheck_split box_11000 false check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half true true

private def box_110010 : RayRectangle := box_11001.half false false

private def box_1100100 : RayRectangle := box_110010.half false false

private def box_11001000 : RayRectangle := box_1100100.half true false

private def box_110010000 : RayRectangle := box_11001000.half false false

private def pw323 := cornerPower qLo qHi (46196453/67108864:ℚ) (5533050585087,5533050585112) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (46078235/67108864:ℚ) (5510625540446,5510625540471) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (16836325/67108864:ℚ) (1117322050252,1117322050271) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (25106715/67108864:ℚ) (2104926183587,2104926183612) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw55,pw213,![pw323,pw324,pw325,pw326]⟩

private theorem check_110010000 : CornerCheck form profiles criticalQ box_110010000 :=
  cornerCheck_leaf box_110010000 qloPos qBounds.1 qBounds.2 qOne.le
    pt54 pt59 pt81 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private def box_110010001 : RayRectangle := box_11001000.half false true

private def pw327 := cornerPower qLo qHi (24438441/33554432:ℚ) (6050455598061,6050455598084) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (21698903/33554432:ℚ) (5011265351261,5011265351287) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (7661225/33554432:ℚ) (962328061512,962328061530) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (13310295/33554432:ℚ) (2309611612447,2309611612473) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw27,pw213,![pw327,pw328,pw329,pw330]⟩

private theorem check_110010001 : CornerCheck form profiles criticalQ box_110010001 :=
  cornerCheck_leaf box_110010001 qloPos qBounds.1 qBounds.2 qOne.le
    pt81 pt86 pt82 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_11001000 : CornerCheck form profiles criticalQ box_11001000 :=
  cornerCheck_split box_11001000 false check_110010000 check_110010001

private def box_11001001 : RayRectangle := box_1100100.half true true

private def box_110010010 : RayRectangle := box_11001001.half false false

private def pw331 := cornerPower qLo qHi (49275885/67108864:ℚ) (6128927518270,6128927518293) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (51387411/67108864:ℚ) (6550374869920,6550374869942) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (11527149/67108864:ℚ) (612931286722,612931286737) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (22027283/67108864:ℚ) (1710665504763,1710665504786) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw55,pw3,![pw331,pw332,pw333,pw334]⟩

private theorem check_110010010 : CornerCheck form profiles criticalQ box_110010010 :=
  cornerCheck_leaf box_110010010 qloPos qBounds.1 qBounds.2 qOne.le
    pt59 pt61 pt86 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_110010011 : RayRectangle := box_11001001.half false true

private def pw335 := cornerPower qLo qHi (25978157/33554432:ℚ) (6665685269352,6665685269373) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (24353491/33554432:ℚ) (6017154774379,6017154774402) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (5006637/33554432:ℚ) (490340741633,490340741646) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (11770579/33554432:ℚ) (1900719530276,1900719530300) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw27,pw3,![pw335,pw336,pw337,pw338]⟩

private theorem check_110010011 : CornerCheck form profiles criticalQ box_110010011 :=
  cornerCheck_leaf box_110010011 qloPos qBounds.1 qBounds.2 qOne.le
    pt86 pt88 pt87 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private theorem check_11001001 : CornerCheck form profiles criticalQ box_11001001 :=
  cornerCheck_split box_11001001 false check_110010010 check_110010011

private theorem check_1100100 : CornerCheck form profiles criticalQ box_1100100 :=
  cornerCheck_split box_1100100 true check_11001000 check_11001001

private def box_1100101 : RayRectangle := box_110010.half false true

private def pw339 := cornerPower qLo qHi (14329293/16777216:ℚ) (7788212325140,7788212325156) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (10836531/16777216:ℚ) (5001809805361,5001809805387) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (1746381/16777216:ℚ) (277106123194,277106123203) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (6642227/16777216:ℚ) (2302508759253,2302508759278) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw339,pw340,pw341,pw342]⟩

private theorem check_1100101 : CornerCheck form profiles criticalQ box_1100101 :=
  cornerCheck_leaf box_1100101 qloPos qBounds.1 qBounds.2 qOne.le
    pt82 pt89 pt83 pt90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_110010 : CornerCheck form profiles criticalQ box_110010 :=
  cornerCheck_split box_110010 false check_1100100 check_1100101

private def box_110011 : RayRectangle := box_11001.half false true

private def pw343 := cornerPower qLo qHi (8504861/8388608:ℚ) (10220539658337,10220539658342) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (4078051/8388608:ℚ) (3188090996823,3188090996850) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (116253/8388608:ℚ) (11341925761,11341925765) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw343,pw344,pw345,pw344]⟩

private theorem check_110011 : CornerCheck form profiles criticalQ box_110011 :=
  cornerCheck_leaf box_110011 qloPos qBounds.1 qBounds.2 qOne.le
    pt83 pt90 pt85 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_11001 : CornerCheck form profiles criticalQ box_11001 :=
  cornerCheck_split box_11001 false check_110010 check_110011

private theorem check_1100 : CornerCheck form profiles criticalQ box_1100 :=
  cornerCheck_split box_1100 true check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half false true

private def box_11010 : RayRectangle := box_1101.half true false

private def box_110100 : RayRectangle := box_11010.half true false

private def box_1101000 : RayRectangle := box_110100.half false false

private def pw346 := cornerPower qLo qHi (17380577/16777216:ℚ) (10575968065386,10575968065393) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (1493791/16777216:ℚ) (216325516519,216325516528) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (2700513/16777216:ℚ) (552956609657,552956609671) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (11979551/16777216:ℚ) (5863442997393,5863442997417) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw127,pw27,![pw346,pw347,pw348,pw349]⟩

private theorem check_1101000 : CornerCheck form profiles criticalQ box_1101000 :=
  cornerCheck_leaf box_1101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt30 pt84 pt35 pt92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_1101001 : RayRectangle := box_110100.half false true

private def box_11010010 : RayRectangle := box_1101001.half true false

private def pw350 := cornerPower qLo qHi (265557/262144:ℚ) (10207139558766,10207139558770) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (12971/262144:ℚ) (85256228067,85256228073) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (52565/262144:ℚ) (783329734509,783329734525) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (193195/262144:ℚ) (6164852180856,6164852180880) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw127,pw55,![pw350,pw351,pw352,pw353]⟩

private def pw354 := cornerPower qLo qHi (19676077/16777216:ℚ) (12873863887331,12873863887355) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (1850285/16777216:ℚ) (303688324359,303688324369) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (13878355/16777216:ℚ) (7403341313850,7403341313868) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw0,pw55,![pw354,pw355,pw355,pw356]⟩

private theorem check_11010010 : CornerCheck form profiles criticalQ box_11010010 :=
  cornerCheck_leaf box_11010010 qloPos qBounds.1 qBounds.2 qOne.le
    pt35 pt93 pt38 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_11010011 : RayRectangle := box_1101001.half true true

private def pw357 := cornerPower qLo qHi (10030503/8388608:ℚ) (13275322969706,13275322969735) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (593319/8388608:ℚ) (150195365882,150195365889) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (6746713/8388608:ℚ) (7080537862309,7080537862329) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw0,pw27,![pw357,pw358,pw358,pw359]⟩

private theorem check_11010011 : CornerCheck form profiles criticalQ box_11010011 :=
  cornerCheck_leaf box_11010011 qloPos qBounds.1 qBounds.2 qOne.le
    pt93 pt92 pt94 pt95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private theorem check_1101001 : CornerCheck form profiles criticalQ box_1101001 :=
  cornerCheck_split box_1101001 true check_11010010 check_11010011

private theorem check_110100 : CornerCheck form profiles criticalQ box_110100 :=
  cornerCheck_split box_110100 false check_1101000 check_1101001

private def box_110101 : RayRectangle := box_11010.half true true

private def pw360 := cornerPower qLo qHi (1301929/1048576:ℚ) (14091800457305,14091800457340) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (8791/1048576:ℚ) (5113610921,5113610924) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (795223/1048576:ℚ) (6451023138255,6451023138277) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw360,pw361,pw361,pw362]⟩

private theorem check_110101 : CornerCheck form profiles criticalQ box_110101 :=
  cornerCheck_leaf box_110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt84 pt85 pt95 pt96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_11010 : CornerCheck form profiles criticalQ box_11010 :=
  cornerCheck_split box_11010 true check_110100 check_110101

private def box_11011 : RayRectangle := box_1101.half true true

private def pw363 := cornerPower qLo qHi (5592645/4194304:ℚ) (15778027588941,15778027588992) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (698811/4194304:ℚ) (584014208316,584014208330) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (2795963/4194304:ℚ) (5258270897461,5258270897486) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw363,pw364,pw364,pw365]⟩

private theorem check_11011 : CornerCheck form profiles criticalQ box_11011 :=
  cornerCheck_leaf box_11011 qloPos qBounds.1 qBounds.2 qOne.le
    pt85 pt91 pt96 pt97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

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

private def pw366 := cornerPower qLo qHi (52355317/67108864:ℚ) (6747001077502,6747001077523) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (56696587/67108864:ℚ) (7654984869799,7654984869816) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (6217973/67108864:ℚ) (230423102013,230423102022) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (18947851/67108864:ℚ) (1347432480707,1347432480729) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw55,pw251,![pw366,pw367,pw368,pw369]⟩

private theorem check_111000000 : CornerCheck form profiles criticalQ box_111000000 :=
  cornerCheck_leaf box_111000000 qloPos qBounds.1 qBounds.2 qOne.le
    pt61 pt69 pt88 pt98 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private def box_111000001 : RayRectangle := box_11100000.half false true

private def pw370 := cornerPower qLo qHi (27517873/33554432:ℚ) (7302628505229,7302628505248) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (27008079/33554432:ℚ) (7089367065742,7089367065761) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (2352049/33554432:ℚ) (148071745532,148071745539) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (10230863/33554432:ℚ) (1522007217572,1522007217594) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw27,pw251,![pw370,pw371,pw372,pw373]⟩

private theorem check_111000001 : CornerCheck form profiles criticalQ box_111000001 :=
  cornerCheck_leaf box_111000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt88 pt98 pt89 pt99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_11100000 : CornerCheck form profiles criticalQ box_11100000 :=
  cornerCheck_split box_11100000 false check_111000000 check_111000001

private def box_11100001 : RayRectangle := box_1110000.half true true

private def pw374 := cornerPower qLo qHi (29057589/33554432:ℚ) (7960772155205,7960772155221) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (29662667/33554432:ℚ) (8225107649110,8225107649124) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (302539/33554432:ℚ) (5738542116,5738542119) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (8691147/33554432:ℚ) (1175291561736,1175291561756) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw27,pw127,![pw374,pw375,pw376,pw377]⟩

private theorem check_11100001 : CornerCheck form profiles criticalQ box_11100001 :=
  cornerCheck_leaf box_11100001 qloPos qBounds.1 qBounds.2 qOne.le
    pt69 pt70 pt99 pt100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private theorem check_1110000 : CornerCheck form profiles criticalQ box_1110000 :=
  cornerCheck_split box_1110000 true check_11100000 check_11100001

private def box_1110001 : RayRectangle := box_111000.half false true

private def pw378 := cornerPower qLo qHi (15869009/16777216:ℚ) (9155694952728,9155694952737) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (13491119/16777216:ℚ) (7078619242671,7078619242690) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (908207/16777216:ℚ) (98308130712,98308130718) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (5102511/16777216:ℚ) (1515918698283,1515918698305) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw15,pw127,![pw378,pw379,pw380,pw381]⟩

private theorem check_1110001 : CornerCheck form profiles criticalQ box_1110001 :=
  cornerCheck_leaf box_1110001 qloPos qBounds.1 qBounds.2 qOne.le
    pt89 pt100 pt90 pt101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_111000 : CornerCheck form profiles criticalQ box_111000 :=
  cornerCheck_split box_111000 false check_1110000 check_1110001

private def box_111001 : RayRectangle := box_11100.half true true

private def box_1110010 : RayRectangle := box_111001.half false false

private def box_11100100 : RayRectangle := box_1110010.half false false

private def pw382 := cornerPower qLo qHi (55434749/67108864:ℚ) (7386719310448,7386719310466) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (62005763/67108864:ℚ) (8821856223201,8821856223211) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (908797/67108864:ℚ) (10934374677,10934374680) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (15868419/67108864:ℚ) (1017239492490,1017239492509) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw55,pw127,![pw382,pw383,pw384,pw385]⟩

private def pw386 := cornerPower qLo qHi (61593613/67108864:ℚ) (8729097172265,8729097172276) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (72624115/67108864:ℚ) (11333544249952,11333544249964) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (9709555/67108864:ℚ) (466977863965,466977863978) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw55,pw0,![pw386,pw387,pw388,pw388]⟩

private theorem check_11100100 : CornerCheck form profiles criticalQ box_11100100 :=
  cornerCheck_leaf box_11100100 qloPos qBounds.1 qBounds.2 qOne.le
    pt70 pt74 pt102 pt103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_11100101 : RayRectangle := box_1110010.half false true

private def pw389 := cornerPower qLo qHi (32137021/33554432:ℚ) (9338798975092,9338798975099) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (34971843/33554432:ℚ) (10677746406056,10677746406064) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (5611715/33554432:ℚ) (587532753148,587532753162) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw27,pw0,![pw389,pw390,pw391,pw391]⟩

private theorem check_11100101 : CornerCheck form profiles criticalQ box_11100101 :=
  cornerCheck_leaf box_11100101 qloPos qBounds.1 qBounds.2 qOne.le
    pt102 pt103 pt100 pt104 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_1110010 : CornerCheck form profiles criticalQ box_1110010 :=
  cornerCheck_split box_1110010 false check_11100100 check_11100101

private def box_1110011 : RayRectangle := box_111001.half false true

private def pw392 := cornerPower qLo qHi (17408725/16777216:ℚ) (10603127960892,10603127960899) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (16145707/16777216:ℚ) (9410009046362,9410009046369) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (3562795/16777216:ℚ) (857892105617,857892105635) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw392,pw393,pw394,pw394]⟩

private theorem check_1110011 : CornerCheck form profiles criticalQ box_1110011 :=
  cornerCheck_leaf box_1110011 qloPos qBounds.1 qBounds.2 qOne.le
    pt100 pt104 pt101 pt105 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_111001 : CornerCheck form profiles criticalQ box_111001 :=
  cornerCheck_split box_111001 false check_1110010 check_1110011

private theorem check_11100 : CornerCheck form profiles criticalQ box_11100 :=
  cornerCheck_split box_11100 true check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half false true

private def box_111010 : RayRectangle := box_11101.half true false

private def pw395 := cornerPower qLo qHi (9274719/8388608:ℚ) (11725235603554,11725235603569) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (5405345/8388608:ℚ) (4982918494425,4982918494451) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (1211041/8388608:ℚ) (465360801825,465360801837) (by decide +kernel)

private def pw398 := cornerPower qLo qHi (3308193/8388608:ℚ) (2288327292042,2288327292068) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw3,pw127,![pw395,pw396,pw397,pw398]⟩

private theorem check_111010 : CornerCheck form profiles criticalQ box_111010 :=
  cornerCheck_leaf box_111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt90 pt101 pt91 pt106 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_111011 : RayRectangle := box_11101.half true true

private def pw399 := cornerPower qLo qHi (10044577/8388608:ℚ) (13304857976772,13304857976801) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (6732639/8388608:ℚ) (7057141657335,7057141657354) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (2538335/8388608:ℚ) (1503768704734,1503768704756) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw399,pw400,pw401,pw401]⟩

private theorem check_111011 : CornerCheck form profiles criticalQ box_111011 :=
  cornerCheck_leaf box_111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt101 pt105 pt106 pt107 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_11101 : CornerCheck form profiles criticalQ box_11101 :=
  cornerCheck_split box_11101 true check_111010 check_111011

private theorem check_1110 : CornerCheck form profiles criticalQ box_1110 :=
  cornerCheck_split box_1110 false check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def pw402 := cornerPower qLo qHi (2988787/2097152:ℚ) (17533569731438,17533569731508) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (681229/2097152:ℚ) (1682691550382,1682691550405) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (1205517/2097152:ℚ) (4158008317629,4158008317657) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw0,pw127,![pw402,pw403,pw403,pw404]⟩

private theorem check_11110 : CornerCheck form profiles criticalQ box_11110 :=
  cornerCheck_leaf box_11110 qloPos qBounds.1 qBounds.2 qOne.le
    pt91 pt106 pt97 pt108 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_11111 : RayRectangle := box_1111.half true true

private def pw405 := cornerPower qLo qHi (6362503/4194304:ℚ) (19356536249688,19356536249777) (by decide +kernel)

private def pw406 := cornerPower qLo qHi (2026105/4194304:ℚ) (3156131494059,3156131494086) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw405,pw406,pw406,pw406]⟩

private theorem check_11111 : CornerCheck form profiles criticalQ box_11111 :=
  cornerCheck_leaf box_11111 qloPos qBounds.1 qBounds.2 qOne.le
    pt106 pt107 pt108 pt109 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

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

def weights : Fin 10 → Fin 4 → ℚ := ![![(91/300:ℚ), (91/300:ℚ), (59/300:ℚ), (59/300:ℚ)], ![(19/60:ℚ), (29/100:ℚ), (59/300:ℚ), (59/300:ℚ)], ![(103/300:ℚ), (103/300:ℚ), (47/300:ℚ), (47/300:ℚ)], ![(103/300:ℚ), (103/300:ℚ), (59/300:ℚ), (7/60:ℚ)], ![(37/100:ℚ), (103/300:ℚ), (59/300:ℚ), (9/100:ℚ)], ![(119/300:ℚ), (29/100:ℚ), (47/300:ℚ), (47/300:ℚ)], ![(119/300:ℚ), (29/100:ℚ), (59/300:ℚ), (7/60:ℚ)], ![(119/300:ℚ), (19/60:ℚ), (59/300:ℚ), (9/100:ℚ)], ![(119/300:ℚ), (103/300:ℚ), (13/100:ℚ), (13/100:ℚ)], ![(119/300:ℚ), (103/300:ℚ), (17/100:ℚ), (9/100:ℚ)]]

def coeffs : Fin 10 → Fin 3 → ℚ := ![![(159888783/500000000:ℚ), (170066439/500000000:ℚ), (85022389/250000000:ℚ)], ![(63955579/200000000:ℚ), (34001577/100000000:ℚ), (68041267/200000000:ℚ)], ![(279709439/1000000000:ℚ), (71859861/200000000:ℚ), (45123907/125000000:ℚ)], ![(27958681/100000000:ℚ), (178765681/500000000:ℚ), (90720457/250000000:ℚ)], ![(53029093/200000000:ℚ), (181787819/500000000:ℚ), (371278897/1000000000:ℚ)], ![(281639877/1000000000:ℚ), (362405633/1000000000:ℚ), (35595449/100000000:ℚ)], ![(140509787/500000000:ℚ), (356335207/1000000000:ℚ), (362645219/1000000000:ℚ)], ![(132833701/500000000:ℚ), (356991957/1000000000:ℚ), (377340641/1000000000:ℚ)], ![(249761347/1000000000:ℚ), (187460069/500000000:ℚ), (75063703/200000000:ℚ)], ![(249761347/1000000000:ℚ), (46224297/125000000:ℚ), (380444277/1000000000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) (j : Fin 10) :
    RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 1 x y) (cornerShift 1 center x y) := by
  have hX : box_root.horizontal.Contains x := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hx
  have hY : box_root.vertical.Contains y := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hy
  have H := check_root x y hX hY
  have Hv := List.forall_iff_forall_mem.mp H (profiles.get j) (List.get_mem _ _)
  apply rayBudget_of_corner
  fin_cases j <;> exact Hv

end HlawkaCompactBox1000Chart1
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaCompactBox1001Chart1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

def center : Fin 3 → ℚ := ![(460119/2097152:ℚ), (-11/4194304:ℚ), (7/2097152:ℚ)]

private def form : CornerChart := cornerChartOf 1 center

private def profiles : List CornerProfile := [
  cornerProfileOf 1 ![(103/300:ℚ), (103/300:ℚ), (47/300:ℚ), (47/300:ℚ)] ![(28580247/100000000:ℚ), (71419753/200000000:ℚ), (71419753/200000000:ℚ)],
  cornerProfileOf 1 ![(103/300:ℚ), (103/300:ℚ), (59/300:ℚ), (7/60:ℚ)] ![(28580247/100000000:ℚ), (178549409/500000000:ℚ), (44637339/125000000:ℚ)],
  cornerProfileOf 1 ![(107/300:ℚ), (107/300:ℚ), (59/300:ℚ), (9/100:ℚ)] ![(264762939/1000000000:ℚ), (91497353/250000000:ℚ), (369247649/1000000000:ℚ)],
  cornerProfileOf 1 ![(37/100:ℚ), (103/300:ℚ), (59/300:ℚ), (9/100:ℚ)] ![(264960631/1000000000:ℚ), (182807741/500000000:ℚ), (369423887/1000000000:ℚ)],
  cornerProfileOf 1 ![(119/300:ℚ), (103/300:ℚ), (13/100:ℚ), (13/100:ℚ)] ![(244764653/1000000000:ℚ), (188608761/500000000:ℚ), (15120713/40000000:ℚ)],
  cornerProfileOf 1 ![(119/300:ℚ), (103/300:ℚ), (17/100:ℚ), (9/100:ℚ)] ![(48727773/200000000:ℚ), (188073549/500000000:ℚ), (380214037/1000000000:ℚ)],
  cornerProfileOf 1 ![(119/300:ℚ), (119/300:ℚ), (31/300:ℚ), (31/300:ℚ)] ![(99315483/500000000:ℚ), (400684517/1000000000:ℚ), (400684517/1000000000:ℚ)],
  cornerProfileOf 1 ![(119/300:ℚ), (119/300:ℚ), (7/60:ℚ), (9/100:ℚ)] ![(99315483/500000000:ℚ), (200342257/500000000:ℚ), (10017113/25000000:ℚ)]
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

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (3274041/8388608:ℚ) (2250998215247,2250998215273) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (13503175/8388608:ℚ) (21265943249622,21265943249733) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw2,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (18389/131072:ℚ) (444737100883,444737100895) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (83925/131072:ℚ) (4933121556705,4933121556731) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (178219/131072:ℚ) (16274357678530,16274357678586) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (25/8388608:ℚ) (17452,17455) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (8388633/8388608:ℚ) (10000047235603,10000047235606) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (8388583/8388608:ℚ) (9999952764476,9999952764479) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (1048585/4194304:ℚ) (1111126226527,1111126226547) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (1048567/4194304:ℚ) (1111095995767,1111095995786) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (3145737/4194304:ℚ) (6338387069465,6338387069488) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (3145719/4194304:ℚ) (6338329585447,6338329585470) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw11,pw12,pw13,pw14]⟩

private def gap0Cap : ℚ := pw3.cert.values.hi

private theorem gap0 : MomentGapBound criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentGapBound_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap1Cap : ℚ := cornerSeparatedError qHi (-1:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap1 : MomentGapBound criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentGapBound_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_000 : CornerCheck form profiles criticalQ box_000 :=
  cornerCheck_leaf box_000 qloPos qBounds.1 qBounds.2 qOne.le
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half false false

private def pw17 := cornerPower qLo qHi (920249/8388608:ℚ) (301146268140,301146268150) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (7468359/8388608:ℚ) (8317931133519,8317931133532) (by decide +kernel)

private def pw19 := cornerPower qLo qHi (9308857/8388608:ℚ) (11793712636604,11793712636620) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw17,pw18,pw19,pw17]⟩

private def pw20 := cornerPower qLo qHi (460137/8388608:ℚ) (100386411663,100386411669) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (3734167/8388608:ℚ) (2772629000670,2772629000697) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (8848745/8388608:ℚ) (10883237359847,10883237359856) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw20,pw21,pw22,pw21]⟩

private def pw23 := cornerPower qLo qHi (1278641/4194304:ℚ) (1521598144049,1521598144071) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (2915663/4194304:ℚ) (5619512406036,5619512406060) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (3375793/4194304:ℚ) (7088645253774,7088645253793) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (818511/4194304:ℚ) (750333828123,750333828139) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw23,pw24,pw25,pw26]⟩

private def gap2Cap : ℚ := pw15.cert.values.hi

private theorem gap2 : MomentGapBound criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentGapBound_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0010 : CornerCheck form profiles criticalQ box_0010 :=
  cornerCheck_leaf box_0010 qloPos qBounds.1 qBounds.2 qOne.le
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_0011 : RayRectangle := box_001.half false true

private def box_00110 : RayRectangle := box_0011.half true false

private def pw27 := cornerPower qLo qHi (3017419/16777216:ℚ) (659279184335,659279184350) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (9565493/16777216:ℚ) (4104396211099,4104396211126) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (15600331/16777216:ℚ) (8911221590207,8911221590217) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (5371189/16777216:ℚ) (1644368514699,1644368514722) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw27,pw28,pw29,pw30]⟩

private def pw31 := cornerPower qLo qHi (6291485/16777216:ℚ) (2112801544686,2112801544712) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (6291427/16777216:ℚ) (2112770673640,2112770673665) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (10485789/16777216:ℚ) (4747657549285,4747657549312) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (10485731/16777216:ℚ) (4747615927131,4747615927158) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw31,pw32,pw33,pw34]⟩

private def pw35 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw36 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap3Cap : ℚ := cornerSeparatedError qHi (-1/2:ℚ) (-1/4:ℚ) pw36.cert.values.hi

private theorem gap3 : MomentGapBound criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentGapBound_rational_separated pw36 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_00110 : CornerCheck form profiles criticalQ box_00110 :=
  cornerCheck_leaf box_00110 qloPos qBounds.1 qBounds.2 qOne.le
    pt5 pt7 pt3 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_00111 : RayRectangle := box_0011.half true true

private def box_001110 : RayRectangle := box_00111.half false false

private def pw37 := cornerPower qLo qHi (1163613/4194304:ℚ) (1310423001644,1310423001665) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (1982115/4194304:ℚ) (3048214205482,3048214205510) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (3260765/4194304:ℚ) (6709645268531,6709645268552) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw37,pw38,pw39,pw38]⟩

private def pw40 := cornerPower qLo qHi (6751597/16777216:ℚ) (2362887852917,2362887852943) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (10025619/16777216:ℚ) (4421693103107,4421693103134) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (10945901/16777216:ℚ) (5082057476797,5082057476823) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (5831315/16777216:ℚ) (1873165201579,1873165201603) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw40,pw41,pw42,pw43]⟩

private def gap4Cap : ℚ := pw35.cert.values.hi

private theorem gap4 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentGapBound_rational_uniform pw35 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_001110 : CornerCheck form profiles criticalQ box_001110 :=
  cornerCheck_leaf box_001110 qloPos qBounds.1 qBounds.2 qOne.le
    pt7 pt6 pt9 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_001111 : RayRectangle := box_00111.half false true

private def box_0011110 : RayRectangle := box_001111.half true false

private def pw44 := cornerPower qLo qHi (11406049/33554432:ℚ) (1808270256311,1808270256335) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (17954079/33554432:ℚ) (3711463296045,3711463296073) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (23988961/33554432:ℚ) (5875029027893,5875029027917) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (13759775/33554432:ℚ) (2434444628949,2434444628975) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw15,pw35,![pw44,pw45,pw46,pw47]⟩

private def pw48 := cornerPower qLo qHi (14680115/33554432:ℚ) (2697528708306,2697528708333) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (14680013/33554432:ℚ) (2697499001572,2697499001599) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (18874419/33554432:ℚ) (4017495834327,4017495834354) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (18874317/33554432:ℚ) (4017461423087,4017461423115) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw7,pw35,![pw48,pw49,pw50,pw51]⟩

private def pw52 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw53 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap5Cap : ℚ := cornerSeparatedError qHi (-1/4:ℚ) (-1/8:ℚ) pw53.cert.values.hi

private theorem gap5 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentGapBound_rational_separated pw53 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0011110 : CornerCheck form profiles criticalQ box_0011110 :=
  cornerCheck_leaf box_0011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt9 pt11 pt8 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_0011111 : RayRectangle := box_001111.half true true

private def pw54 := cornerPower qLo qHi (4194315/8388608:ℚ) (3333347189107,3333347189134) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (4194293/8388608:ℚ) (3333319477576,3333319477604) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw54,pw55,pw54,pw55]⟩

private def gap6Cap : ℚ := pw52.cert.values.hi

private theorem gap6 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentGapBound_rational_uniform pw52 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0011111 : CornerCheck form profiles criticalQ box_0011111 :=
  cornerCheck_leaf box_0011111 qloPos qBounds.1 qBounds.2 qOne.le
    pt11 pt10 pt12 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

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

private def pw56 := cornerPower qLo qHi (3274091/8388608:ℚ) (2251052700877,2251052700903) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (13503125/8388608:ℚ) (21265818443101,21265818443212) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw56,pw56,pw56,pw57]⟩

private def pw58 := cornerPower qLo qHi (1342809/2097152:ℚ) (4933173961718,4933173961745) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (294233/2097152:ℚ) (444758662963,444758662975) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (2851495/2097152:ℚ) (16274276266052,16274276266108) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw58,pw59,pw59,pw60]⟩

private def gap7Cap : ℚ := pw3.cert.values.hi

private theorem gap7 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentGapBound_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_010 : CornerCheck form profiles criticalQ box_010 :=
  cornerCheck_leaf box_010 qloPos qBounds.1 qBounds.2 qOne.le
    pt2 pt3 pt14 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def pw61 := cornerPower qLo qHi (3734203/8388608:ℚ) (2772671366990,2772671367017) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (460101/8388608:ℚ) (100373963670,100373963676) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (8848709/8388608:ℚ) (10883167182427,10883167182436) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw61,pw62,pw61,pw63]⟩

private def pw64 := cornerPower qLo qHi (9565551/16777216:ℚ) (4104435655891,4104435655919) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (3017361/16777216:ℚ) (659259099037,659259099052) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (5371247/16777216:ℚ) (1644396658132,1644396658155) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (15600273/16777216:ℚ) (8911169079249,8911169079259) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw64,pw65,pw66,pw67]⟩

private def gap8Cap : ℚ := pw15.cert.values.hi

private theorem gap8 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentGapBound_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_01100 : CornerCheck form profiles criticalQ box_01100 :=
  cornerCheck_leaf box_01100 qloPos qBounds.1 qBounds.2 qOne.le
    pt3 pt8 pt16 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_01101 : RayRectangle := box_0110.half true true

private def box_011010 : RayRectangle := box_01101.half false false

private def box_0110100 : RayRectangle := box_011010.half true false

private def pw68 := cornerPower qLo qHi (3964259/8388608:ℚ) (3048249548576,3048249548603) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (2327197/8388608:ℚ) (1310397120209,1310397120229) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (6521501/8388608:ℚ) (6709597978839,6709597978860) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw68,pw69,pw68,pw70]⟩

private def pw71 := cornerPower qLo qHi (17954181/33554432:ℚ) (3711496715697,3711496715725) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (11405947/33554432:ℚ) (1808244626457,1808244626480) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (13759877/33554432:ℚ) (2434473231757,2434473231783) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (23988859/33554432:ℚ) (5874989435003,5874989435027) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw15,pw35,![pw71,pw72,pw73,pw74]⟩

private def gap9Cap : ℚ := pw35.cert.values.hi

private theorem gap9 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentGapBound_rational_uniform pw35 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110100 : CornerCheck form profiles criticalQ box_0110100 :=
  cornerCheck_leaf box_0110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt8 pt12 pt18 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_0110101 : RayRectangle := box_011010.half true true

private def pw75 := cornerPower qLo qHi (10025663/16777216:ℚ) (4421723860507,4421723860535) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (6751553/16777216:ℚ) (2362863446308,2362863446334) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (5831359/16777216:ℚ) (1873187603342,1873187603366) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (10945857/16777216:ℚ) (5082025098111,5082025098137) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw75,pw76,pw77,pw78]⟩

private theorem check_0110101 : CornerCheck form profiles criticalQ box_0110101 :=
  cornerCheck_leaf box_0110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt12 pt13 pt19 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private theorem check_011010 : CornerCheck form profiles criticalQ box_011010 :=
  cornerCheck_split box_011010 true check_0110100 check_0110101

private def box_011011 : RayRectangle := box_01101.half false true

private def pw79 := cornerPower qLo qHi (1457837/2097152:ℚ) (5619546008681,5619546008705) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (639315/2097152:ℚ) (1521577396732,1521577396755) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (409261/2097152:ℚ) (750349810574,750349810590) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (1687891/2097152:ℚ) (7088608643861,7088608643880) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw79,pw80,pw81,pw82]⟩

private def gap10Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (1/2:ℚ) pw36.cert.values.hi

private theorem gap10 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentGapBound_rational_separated pw36 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_011011 : CornerCheck form profiles criticalQ box_011011 :=
  cornerCheck_leaf box_011011 qloPos qBounds.1 qBounds.2 qOne.le
    pt18 pt20 pt17 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private theorem check_01101 : CornerCheck form profiles criticalQ box_01101 :=
  cornerCheck_split box_01101 false check_011010 check_011011

private theorem check_0110 : CornerCheck form profiles criticalQ box_0110 :=
  cornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def pw83 := cornerPower qLo qHi (7468381/8388608:ℚ) (8317969969312,8317969969325) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (920227/8388608:ℚ) (301134857480,301134857490) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (9308835/8388608:ℚ) (11793668459671,11793668459687) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw83,pw84,pw84,pw85]⟩

private def gap11Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (1:ℚ) pw16.cert.values.hi

private theorem gap11 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentGapBound_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0111 : CornerCheck form profiles criticalQ box_0111 :=
  cornerCheck_leaf box_0111 qloPos qBounds.1 qBounds.2 qOne.le
    pt16 pt21 pt15 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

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

private def box_10000 : RayRectangle := box_1000.half true false

private def pw86 := cornerPower qLo qHi (3937643/16777216:ℚ) (1005291863215,1005291863234) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (17033877/16777216:ℚ) (10243553173220,10243553173225) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (16520555/16777216:ℚ) (9758616688028,9758616688033) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw86,pw87,pw88,pw86]⟩

private def pw89 := cornerPower qLo qHi (7211709/16777216:ℚ) (2623150769295,2623150769322) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (13759811/16777216:ℚ) (7303364172136,7303364172155) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (11406013/16777216:ℚ) (5424783631399,5424783631424) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (1176899/16777216:ℚ) (148246299235,148246299242) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw89,pw90,pw91,pw92]⟩

private theorem check_10000 : CornerCheck form profiles criticalQ box_10000 :=
  cornerCheck_leaf box_10000 qloPos qBounds.1 qBounds.2 qOne.le
    pt4 pt23 pt6 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_10001 : RayRectangle := box_1000.half true true

private def pw93 := cornerPower qLo qHi (1508697/4194304:ℚ) (1977811580558,1977811580582) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (4782759/4194304:ℚ) (12313239639432,12313239639453) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (3605849/4194304:ℚ) (7869433283192,7869433283208) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw93,pw94,pw95,pw93]⟩

private def pw96 := cornerPower qLo qHi (4654427/8388608:ℚ) (3931235537493,3931235537521) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (7928485/8388608:ℚ) (9144688318673,9144688318682) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (460123/8388608:ℚ) (100381570709,100381570715) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw96,pw97,pw96,pw98]⟩

private theorem check_10001 : CornerCheck form profiles criticalQ box_10001 :=
  cornerCheck_leaf box_10001 qloPos qBounds.1 qBounds.2 qOne.le
    pt23 pt25 pt24 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private theorem check_1000 : CornerCheck form profiles criticalQ box_1000 :=
  cornerCheck_split box_1000 true check_10000 check_10001

private def box_1001 : RayRectangle := box_100.half false true

private def box_10010 : RayRectangle := box_1001.half true false

private def box_100100 : RayRectangle := box_10010.half false false

private def box_1001000 : RayRectangle := box_100100.half true false

private def pw99 := cornerPower qLo qHi (12326273/33554432:ℚ) (2044895436219,2044895436244) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (25422463/33554432:ℚ) (6441112367144,6441112367166) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (24909185/33554432:ℚ) (6236215439407,6236215439430) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (4450943/33554432:ℚ) (406926329954,406926329966) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw3,pw35,![pw99,pw100,pw101,pw102]⟩

private def pw103 := cornerPower qLo qHi (15600339/33554432:ℚ) (2970409611034,2970409611061) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (22148397/33554432:ℚ) (5176792189653,5176792189679) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (19794643/33554432:ℚ) (4332345455026,4332345455053) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (9565485/33554432:ℚ) (1368130256815,1368130256836) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw15,pw35,![pw103,pw104,pw105,pw106]⟩

private def gap12Cap : ℚ := pw52.cert.values.hi

private theorem gap12 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentGapBound_rational_uniform pw52 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001000 : CornerCheck form profiles criticalQ box_1001000 :=
  cornerCheck_leaf box_1001000 qloPos qBounds.1 qBounds.2 qOne.le
    pt6 pt27 pt10 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_1001001 : RayRectangle := box_100100.half true true

private def pw107 := cornerPower qLo qHi (4424371/8388608:ℚ) (3627743837241,3627743837268) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (6061389/8388608:ℚ) (5974941643311,5974941643334) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (1867085/8388608:ℚ) (924210843728,924210843746) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw107,pw108,pw107,pw109]⟩

private def gap13Cap : ℚ := cornerSeparatedError qHi (1/8:ℚ) (1/4:ℚ) pw53.cert.values.hi

private theorem gap13 : MomentGapBound criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentGapBound_rational_separated pw53 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001001 : CornerCheck form profiles criticalQ box_1001001 :=
  cornerCheck_leaf box_1001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt27 pt24 pt28 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_100100 : CornerCheck form profiles criticalQ box_100100 :=
  cornerCheck_split box_100100 true check_1001000 check_1001001

private def box_100101 : RayRectangle := box_10010.half false true

private def box_1001010 : RayRectangle := box_100101.half true false

private def box_10010100 : RayRectangle := box_1001010.half false false

private def pw110 := cornerPower qLo qHi (15140227/33554432:ℚ) (2832756306525,2832756306552) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (18414205/33554432:ℚ) (3863346464303,3863346464330) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (19334531/33554432:ℚ) (4173824865307,4173824865335) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (14219901/33554432:ℚ) (2564728934777,2564728934804) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw35,pw7,![pw110,pw111,pw112,pw113]⟩

private def pw114 := cornerPower qLo qHi (4309343/8388608:ℚ) (3479396245817,3479396245845) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (5127841/8388608:ℚ) (4583590242406,4583590242433) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (3030689/8388608:ℚ) (1991641485793,1991641485818) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw35,pw35,![pw114,pw115,pw114,pw116]⟩

private theorem check_10010100 : CornerCheck form profiles criticalQ box_10010100 :=
  cornerCheck_leaf box_10010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt10 pt28 pt30 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_10010101 : RayRectangle := box_1001010.half false true

private def pw117 := cornerPower qLo qHi (18874405/33554432:ℚ) (4017491111209,4017491111237) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (18874331/33554432:ℚ) (4017466146192,4017466146220) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (14680101/33554432:ℚ) (2697524630904,2697524630931) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (14680027/33554432:ℚ) (2697503078960,2697503078987) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw7,pw35,![pw117,pw118,pw119,pw120]⟩

private theorem check_10010101 : CornerCheck form profiles criticalQ box_10010101 :=
  cornerCheck_leaf box_10010101 qloPos qBounds.1 qBounds.2 qOne.le
    pt30 pt31 pt13 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_1001010 : CornerCheck form profiles criticalQ box_1001010 :=
  cornerCheck_split box_1001010 false check_10010100 check_10010101

private def box_1001011 : RayRectangle := box_100101.half true true

private def box_10010110 : RayRectangle := box_1001011.half false false

private def pw121 := cornerPower qLo qHi (19334517/33554432:ℚ) (4173820075175,4173820075202) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (22608523/33554432:ℚ) (5348281712621,5348281712646) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (15140213/33554432:ℚ) (2832752154846,2832752154873) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (10025611/33554432:ℚ) (1473895836952,1473895836974) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw35,pw15,![pw121,pw122,pw123,pw124]⟩

private theorem check_10010110 : CornerCheck form profiles criticalQ box_10010110 :=
  cornerCheck_leaf box_10010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt28 pt29 pt31 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_10010111 : RayRectangle := box_1001011.half false true

private def box_100101110 : RayRectangle := box_10010111.half false false

private def pw125 := cornerPower qLo qHi (36111777/67108864:ℚ) (3744875757048,3744875757075) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (39385695/67108864:ℚ) (4297086552240,4297086552267) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (31917473/67108864:ℚ) (3079293984687,3079293984715) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (26802783/67108864:ℚ) (2334715421407,2334715421432) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw52,pw35,![pw125,pw126,pw127,pw128]⟩

private def pw129 := cornerPower qLo qHi (40306067/67108864:ℚ) (4457324997482,4457324997509) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (43580013/67108864:ℚ) (5044653808205,5044653808231) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (27723155/67108864:ℚ) (2463053704050,2463053704076) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (22608493/67108864:ℚ) (1782756821479,1782756821503) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw52,pw15,![pw129,pw130,pw131,pw132]⟩

private def pw133 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw134 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap14Cap : ℚ := cornerSeparatedError qHi (-1/8:ℚ) (-1/16:ℚ) pw134.cert.values.hi

private theorem gap14 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentGapBound_rational_separated pw134 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_100101110 : CornerCheck form profiles criticalQ box_100101110 :=
  cornerCheck_leaf box_100101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt31 pt33 pt34 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_100101111 : RayRectangle := box_10010111.half false true

private def pw135 := cornerPower qLo qHi (10485775/16777216:ℚ) (4747647502546,4747647502573) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (10485745/16777216:ℚ) (4747625973845,4747625973872) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (6291471/16777216:ℚ) (2112794093039,2112794093064) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (6291441/16777216:ℚ) (2112778125257,2112778125282) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw135,pw136,pw137,pw138]⟩

private def gap15Cap : ℚ := pw133.cert.values.hi

private theorem gap15 : MomentGapBound criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentGapBound_rational_uniform pw133 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_100101111 : CornerCheck form profiles criticalQ box_100101111 :=
  cornerCheck_leaf box_100101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt34 pt35 pt32 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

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

private def pw139 := cornerPower qLo qHi (10945887/16777216:ℚ) (5082047174479,5082047174505) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (14219937/16777216:ℚ) (7694217677987,7694217678003) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (6751583/16777216:ℚ) (2362880087168,2362880087194) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (1637025/16777216:ℚ) (250112002512,250112002522) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw139,pw140,pw141,pw142]⟩

private theorem check_100110 : CornerCheck form profiles criticalQ box_100110 :=
  cornerCheck_leaf box_100110 qloPos qBounds.1 qBounds.2 qOne.le
    pt24 pt26 pt29 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_100111 : RayRectangle := box_10011.half false true

private def box_1001110 : RayRectangle := box_100111.half false false

private def pw143 := cornerPower qLo qHi (23528807/33554432:ℚ) (5697417634778,5697417634803) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (26802841/33554432:ℚ) (7004170286967,7004170286987) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (10945895/33554432:ℚ) (1694017687171,1694017687194) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (5831321/33554432:ℚ) (624389418785,624389418800) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw35,pw3,![pw143,pw144,pw145,pw146]⟩

private theorem check_1001110 : CornerCheck form profiles criticalQ box_1001110 :=
  cornerCheck_leaf box_1001110 qloPos qBounds.1 qBounds.2 qOne.le
    pt29 pt37 pt33 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_1001111 : RayRectangle := box_100111.half false true

private def box_10011110 : RayRectangle := box_1001111.half true false

private def box_100111100 : RayRectangle := box_10011110.half false false

private def pw147 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (10715831/16777216:ℚ) (4913797410593,4913797410620) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (12352841/16777216:ℚ) (6155656966265,6155656966288) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (6521527/16777216:ℚ) (2236546792161,2236546792187) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (3964233/16777216:ℚ) (1016072620551,1016072620570) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw35,pw147,![pw148,pw149,pw150,pw151]⟩

private def pw152 := cornerPower qLo qHi (44500357/67108864:ℚ) (5214548472813,5214548472839) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (47774331/67108864:ℚ) (5835564538837,5835564538861) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (23528837/67108864:ℚ) (1899143049523,1899143049548) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (18414203/67108864:ℚ) (1287781933080,1287781933101) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw52,pw147,![pw152,pw153,pw154,pw155]⟩

private def gap16Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (3/8:ℚ) pw36.cert.values.hi

private theorem gap16 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentGapBound_rational_separated pw36 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_100111100 : CornerCheck form profiles criticalQ box_100111100 :=
  cornerCheck_leaf box_100111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt33 pt39 pt35 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_100111101 : RayRectangle := box_10011110.half false true

private def pw156 := cornerPower qLo qHi (23068695/33554432:ℚ) (5521842587134,5521842587159) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (23068649/33554432:ℚ) (5521825135441,5521825135466) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (10485783/33554432:ℚ) (1582551081178,1582551081201) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (10485737/33554432:ℚ) (1582540077620,1582540077643) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw7,pw147,![pw156,pw157,pw158,pw159]⟩

private theorem check_100111101 : CornerCheck form profiles criticalQ box_100111101 :=
  cornerCheck_leaf box_100111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt35 pt40 pt36 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_10011110 : CornerCheck form profiles criticalQ box_10011110 :=
  cornerCheck_split box_10011110 false check_100111100 check_100111101

private def box_10011111 : RayRectangle := box_1001111.half true true

private def box_100111110 : RayRectangle := box_10011111.half false false

private def pw160 := cornerPower qLo qHi (48694647/67108864:ℚ) (6014739725435,6014739725458) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (51968649/67108864:ℚ) (6668193657679,6668193657700) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (19334519/67108864:ℚ) (1391273586492,1391273586513) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (14219913/67108864:ℚ) (854910788392,854910788410) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw52,pw3,![pw160,pw161,pw162,pw163]⟩

private def pw164 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def gap17Cap : ℚ := cornerSeparatedError qHi (3/8:ℚ) (1/2:ℚ) pw164.cert.values.hi

private theorem gap17 : MomentGapBound criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentGapBound_rational_separated pw164 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_100111110 : CornerCheck form profiles criticalQ box_100111110 :=
  cornerCheck_leaf box_100111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt39 pt38 pt40 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_100111111 : RayRectangle := box_10011111.half false true

private def pw165 := cornerPower qLo qHi (1572865/2097152:ℚ) (6338364714546,6338364714569) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (1572863/2097152:ℚ) (6338351940320,6338351940343) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (524289/2097152:ℚ) (1111114470084,1111114470104) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (524287/2097152:ℚ) (1111107752137,1111107752157) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw165,pw166,pw167,pw168]⟩

private theorem check_100111111 : CornerCheck form profiles criticalQ box_100111111 :=
  cornerCheck_leaf box_100111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt40 pt42 pt41 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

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

private def pw169 := cornerPower qLo qHi (5114539/8388608:ℚ) (4564759067368,4564759067395) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (11662677/8388608:ℚ) (16858594495265,16858594495327) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw169,pw170,pw169,pw169]⟩

private def pw171 := cornerPower qLo qHi (1687893/2097152:ℚ) (7088621956548,7088621956568) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (2506411/2097152:ℚ) (13265131736661,13265131736689) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (639317/2097152:ℚ) (1521584941199,1521584941221) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw171,pw172,pw173,pw173]⟩

private theorem check_1010 : CornerCheck form profiles criticalQ box_1010 :=
  cornerCheck_leaf box_1010 qloPos qBounds.1 qBounds.2 qOne.le
    pt25 pt44 pt26 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_1011 : RayRectangle := box_101.half false true

private def box_10110 : RayRectangle := box_1011.half false false

private def box_101100 : RayRectangle := box_10110.half true false

private def pw174 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (11405999/16777216:ℚ) (5424773077925,5424773077950) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (17954129/16777216:ℚ) (11134439034638,11134439034650) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (7211695/16777216:ℚ) (2623142698212,2623142698238) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (3017391/16777216:ℚ) (659269487956,659269487971) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw3,pw174,![pw175,pw176,pw177,pw178]⟩

private def pw179 := cornerPower qLo qHi (1630379/2097152:ℚ) (6709622439009,6709622439030) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (2039637/2097152:ℚ) (9568819549671,9568819549677) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (581803/2097152:ℚ) (1310410507134,1310410507155) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (57515/2097152:ℚ) (33460177790,33460177794) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw15,pw174,![pw179,pw180,pw181,pw182]⟩

private def gap18Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (3/4:ℚ) pw16.cert.values.hi

private theorem gap18 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentGapBound_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_101100 : CornerCheck form profiles criticalQ box_101100 :=
  cornerCheck_leaf box_101100 qloPos qBounds.1 qBounds.2 qOne.le
    pt26 pt46 pt37 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_101101 : RayRectangle := box_10110.half true true

private def pw183 := cornerPower qLo qHi (15140177/16777216:ℚ) (8498224437339,8498224437352) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (18414255/16777216:ℚ) (11590089272310,11590089272324) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (2557265/16777216:ℚ) (507194037340,507194037353) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw183,pw184,pw185,pw185]⟩

private def pw186 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap19Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (1:ℚ) pw186.cert.values.hi

private theorem gap19 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentGapBound_rational_separated pw186 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_101101 : CornerCheck form profiles criticalQ box_101101 :=
  cornerCheck_leaf box_101101 qloPos qBounds.1 qBounds.2 qOne.le
    pt46 pt45 pt47 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_10110 : CornerCheck form profiles criticalQ box_10110 :=
  cornerCheck_split box_10110 true check_101100 check_101101

private def box_10111 : RayRectangle := box_1011.half false true

private def box_101110 : RayRectangle := box_10111.half true false

private def box_1011100 : RayRectangle := box_101110.half false false

private def pw187 := cornerPower qLo qHi (27723097/33554432:ℚ) (7389136610287,7389136610305) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (30997159/33554432:ℚ) (8819275512867,8819275512877) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (6751577/33554432:ℚ) (787625586330,787625586346) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (1637031/33554432:ℚ) (83371151819,83371151825) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw35,pw174,![pw187,pw188,pw189,pw190]⟩

private theorem check_1011100 : CornerCheck form profiles criticalQ box_1011100 :=
  cornerCheck_leaf box_1011100 qloPos qBounds.1 qBounds.2 qOne.le
    pt37 pt47 pt38 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_1011101 : RayRectangle := box_101110.half false true

private def box_10111010 : RayRectangle := box_1011101.half true false

private def pw191 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (800811/1048576:ℚ) (6523018722721,6523018722742) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (903125/1048576:ℚ) (7892451730883,7892451730898) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (276523/1048576:ℚ) (1209246646163,1209246646183) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (116693/1048576:ℚ) (308071065802,308071065812) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw35,pw191,![pw192,pw193,pw194,pw195]⟩

private def pw196 := cornerPower qLo qHi (27262985/33554432:ℚ) (7195709958710,7195709958729) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (27262967/33554432:ℚ) (7195702428767,7195702428786) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (6291465/33554432:ℚ) (704263633158,704263633174) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (6291447/33554432:ℚ) (704260439602,704260439618) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw7,pw191,![pw196,pw197,pw198,pw199]⟩

private def gap20Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (5/8:ℚ) pw16.cert.values.hi

private theorem gap20 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentGapBound_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10111010 : CornerCheck form profiles criticalQ box_10111010 :=
  cornerCheck_leaf box_10111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt38 pt50 pt43 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_10111011 : RayRectangle := box_1011101.half true true

private def pw200 := cornerPower qLo qHi (14680065/16777216:ℚ) (8092542438505,8092542438520) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (14680063/16777216:ℚ) (8092540691050,8092540691065) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (2097153/16777216:ℚ) (370370650283,370370650294) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (2097151/16777216:ℚ) (370370090454,370370090465) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw7,pw174,![pw200,pw201,pw202,pw203]⟩

private def pw204 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def gap21Cap : ℚ := cornerSeparatedError qHi (5/8:ℚ) (3/4:ℚ) pw204.cert.values.hi

private theorem gap21 : MomentGapBound criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentGapBound_rational_separated pw204 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10111011 : CornerCheck form profiles criticalQ box_10111011 :=
  cornerCheck_leaf box_10111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt50 pt49 pt51 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_1011101 : CornerCheck form profiles criticalQ box_1011101 :=
  cornerCheck_split box_1011101 true check_10111010 check_10111011

private theorem check_101110 : CornerCheck form profiles criticalQ box_101110 :=
  cornerCheck_split box_101110 false check_1011100 check_1011101

private def box_101111 : RayRectangle := box_10111.half true true

private def box_1011110 : RayRectangle := box_101111.half false false

private def pw205 := cornerPower qLo qHi (31917387/33554432:ℚ) (9237842502796,9237842502804) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (35191477/33554432:ℚ) (10784228348865,10784228348873) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (2557259/33554432:ℚ) (169064050407,169064050415) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw35,pw0,![pw205,pw206,pw207,pw207]⟩

private theorem check_1011110 : CornerCheck form profiles criticalQ box_1011110 :=
  cornerCheck_leaf box_1011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt47 pt48 pt49 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private def box_1011111 : RayRectangle := box_101111.half false true

private def box_10111110 : RayRectangle := box_1011111.half true false

private def pw208 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (14910121/16777216:ℚ) (8294468028426,8294468028440) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (16547159/16777216:ℚ) (9783535883444,9783535883449) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (2327209/16777216:ℚ) (436802609914,436802609926) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (230057/16777216:ℚ) (11153162078,11153162081) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw35,pw208,![pw209,pw210,pw211,pw212]⟩

private def pw213 := cornerPower qLo qHi (31457275/33554432:ℚ) (9027664582271,9027664582280) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (31457285/33554432:ℚ) (9027669130825,9027669130834) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (2097147/33554432:ℚ) (123456323598,123456323605) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (2097157/33554432:ℚ) (123457256646,123457256653) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw7,pw208,![pw213,pw214,pw215,pw216]⟩

private def gap22Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (7/8:ℚ) pw186.cert.values.hi

private theorem gap22 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentGapBound_rational_separated pw186 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10111110 : CornerCheck form profiles criticalQ box_10111110 :=
  cornerCheck_leaf box_10111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt49 pt54 pt52 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_10111111 : RayRectangle := box_1011111.half true true

private def pw217 := cornerPower qLo qHi (8388605/8388608:ℚ) (9999994331731,9999994331734) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (8388611/8388608:ℚ) (10000005668267,10000005668270) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (3/8388608:ℚ) (604,607) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw217,pw218,pw219,pw219]⟩

private def pw220 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def gap23Cap : ℚ := cornerSeparatedError qHi (7/8:ℚ) (1:ℚ) pw220.cert.values.hi

private theorem gap23 : MomentGapBound criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentGapBound_rational_separated pw220 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10111111 : CornerCheck form profiles criticalQ box_10111111 :=
  cornerCheck_leaf box_10111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt54 pt53 pt55 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_1011111 : CornerCheck form profiles criticalQ box_1011111 :=
  cornerCheck_split box_1011111 true check_10111110 check_10111111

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

private def pw221 := cornerPower qLo qHi (18414293/33554432:ℚ) (3863375726905,3863375726933) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (15140139/33554432:ℚ) (2832730210296,2832730210323) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (14219989/33554432:ℚ) (2564754091111,2564754091137) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (19334443/33554432:ℚ) (4173794755937,4173794755965) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw35,pw7,![pw221,pw222,pw223,pw224]⟩

private def pw225 := cornerPower qLo qHi (10255719/16777216:ℚ) (4583616452128,4583616452155) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (8618649/16777216:ℚ) (3479372571198,3479372571226) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (6061415/16777216:ℚ) (1991660754887,1991660754911) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw35,pw35,![pw225,pw226,pw227,pw226]⟩

private theorem check_11000000 : CornerCheck form profiles criticalQ box_11000000 :=
  cornerCheck_leaf box_11000000 qloPos qBounds.1 qBounds.2 qOne.le
    pt13 pt32 pt57 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_11000001 : RayRectangle := box_1100000.half false true

private def pw228 := cornerPower qLo qHi (22148471/33554432:ℚ) (5176819603474,5176819603500) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (15600265/33554432:ℚ) (2970387278787,2970387278814) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (9565559/33554432:ℚ) (1368147032186,1368147032208) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (19794569/33554432:ℚ) (4332319785039,4332319785067) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw15,pw35,![pw228,pw229,pw230,pw231]⟩

private theorem check_11000001 : CornerCheck form profiles criticalQ box_11000001 :=
  cornerCheck_leaf box_11000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt57 pt58 pt20 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_1100000 : CornerCheck form profiles criticalQ box_1100000 :=
  cornerCheck_split box_1100000 false check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half true true

private def box_11000010 : RayRectangle := box_1100001.half false false

private def box_110000100 : RayRectangle := box_11000010.half false false

private def pw232 := cornerPower qLo qHi (39385843/67108864:ℚ) (4297112144979,4297112145006) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (36111629/67108864:ℚ) (3744851431158,3744851431185) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (26802931/67108864:ℚ) (2334735854563,2334735854589) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (31917325/67108864:ℚ) (3079271353738,3079271353765) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw52,pw35,![pw232,pw233,pw234,pw235]⟩

private def pw236 := cornerPower qLo qHi (43580133/67108864:ℚ) (5044675824518,5044675824545) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (40305947/67108864:ℚ) (4457303964360,4457303964387) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (22608613/67108864:ℚ) (1782771819067,1782771819091) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (27723035/67108864:ℚ) (2463036806221,2463036806247) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw52,pw15,![pw236,pw237,pw238,pw239]⟩

private def gap24Cap : ℚ := pw133.cert.values.hi

private theorem gap24 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentGapBound_rational_uniform pw133 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_110000100 : CornerCheck form profiles criticalQ box_110000100 :=
  cornerCheck_leaf box_110000100 qloPos qBounds.1 qBounds.2 qOne.le
    pt32 pt36 pt60 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_110000101 : RayRectangle := box_11000010.half false true

private def pw240 := cornerPower qLo qHi (22608583/33554432:ℚ) (5348304209002,5348304209027) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (19334457/33554432:ℚ) (4173799546059,4173799546087) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (10025671/33554432:ℚ) (1473909817589,1473909817611) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (15140153/33554432:ℚ) (2832734361963,2832734361990) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw35,pw15,![pw240,pw241,pw242,pw243]⟩

private def gap25Cap : ℚ := cornerSeparatedError qHi (1/16:ℚ) (1/8:ℚ) pw134.cert.values.hi

private theorem gap25 : MomentGapBound criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentGapBound_rational_separated pw134 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_110000101 : CornerCheck form profiles criticalQ box_110000101 :=
  cornerCheck_leaf box_110000101 qloPos qBounds.1 qBounds.2 qOne.le
    pt60 pt61 pt58 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_11000010 : CornerCheck form profiles criticalQ box_11000010 :=
  cornerCheck_split box_11000010 false check_110000100 check_110000101

private def box_11000011 : RayRectangle := box_1100001.half false true

private def pw244 := cornerPower qLo qHi (1515351/2097152:ℚ) (5974965078695,5974965078718) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (1106089/2097152:ℚ) (3627724343513,3627724343541) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (466775/2097152:ℚ) (924222612150,924222612168) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw244,pw245,pw246,pw245]⟩

private theorem check_11000011 : CornerCheck form profiles criticalQ box_11000011 :=
  cornerCheck_leaf box_11000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt58 pt62 pt59 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_1100001 : CornerCheck form profiles criticalQ box_1100001 :=
  cornerCheck_split box_1100001 false check_11000010 check_11000011

private theorem check_110000 : CornerCheck form profiles criticalQ box_110000 :=
  cornerCheck_split box_110000 true check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half false true

private def pw247 := cornerPower qLo qHi (13759841/16777216:ℚ) (7303389409908,7303389409926) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (7211679/16777216:ℚ) (2623133474127,2623133474154) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (1176929/16777216:ℚ) (148252288702,148252288709) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (11405983/16777216:ℚ) (5424761016821,5424761016847) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw247,pw248,pw249,pw250]⟩

private theorem check_110001 : CornerCheck form profiles criticalQ box_110001 :=
  cornerCheck_leaf box_110001 qloPos qBounds.1 qBounds.2 qOne.le
    pt20 pt63 pt21 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private theorem check_11000 : CornerCheck form profiles criticalQ box_11000 :=
  cornerCheck_split box_11000 false check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half true true

private def box_110010 : RayRectangle := box_11001.half false false

private def box_1100100 : RayRectangle := box_110010.half false false

private def box_11001000 : RayRectangle := box_1100100.half true false

private def box_110010000 : RayRectangle := box_11001000.half false false

private def pw251 := cornerPower qLo qHi (47774423/67108864:ℚ) (5835582350125,5835582350149) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (44500265/67108864:ℚ) (5214531386051,5214531386077) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (18414295/67108864:ℚ) (1287792130654,1287792130675) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (23528745/67108864:ℚ) (1899131279874,1899131279898) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw52,pw147,![pw251,pw252,pw253,pw254]⟩

private theorem check_110010000 : CornerCheck form profiles criticalQ box_110010000 :=
  cornerCheck_leaf box_110010000 qloPos qBounds.1 qBounds.2 qOne.le
    pt36 pt41 pt61 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_110010001 : RayRectangle := box_11001000.half false true

private def pw255 := cornerPower qLo qHi (386027/524288:ℚ) (6155675132069,6155675132092) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (334869/524288:ℚ) (4913780694378,4913780694405) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (123883/524288:ℚ) (1016081964128,1016081964146) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (203797/524288:ℚ) (2236534290288,2236534290314) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw35,pw147,![pw255,pw256,pw257,pw258]⟩

private theorem check_110010001 : CornerCheck form profiles criticalQ box_110010001 :=
  cornerCheck_leaf box_110010001 qloPos qBounds.1 qBounds.2 qOne.le
    pt61 pt65 pt62 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_11001000 : CornerCheck form profiles criticalQ box_11001000 :=
  cornerCheck_split box_11001000 false check_110010000 check_110010001

private def box_11001001 : RayRectangle := box_1100100.half true true

private def box_110010010 : RayRectangle := box_11001001.half false false

private def pw259 := cornerPower qLo qHi (51968713/67108864:ℚ) (6668206673330,6668206673351) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (48694583/67108864:ℚ) (6014727195915,6014727195939) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (14219977/67108864:ℚ) (854916886898,854916886915) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (19334455/67108864:ℚ) (1391266287250,1391266287272) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw52,pw3,![pw259,pw260,pw261,pw262]⟩

private theorem check_110010010 : CornerCheck form profiles criticalQ box_110010010 :=
  cornerCheck_leaf box_110010010 qloPos qBounds.1 qBounds.2 qOne.le
    pt41 pt43 pt65 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_110010011 : RayRectangle := box_11001001.half false true

private def pw263 := cornerPower qLo qHi (26802873/33554432:ℚ) (7004183540907,7004183540926) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (23528775/33554432:ℚ) (5697405353405,5697405353429) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (5831353/33554432:ℚ) (624394849516,624394849530) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (10945863/33554432:ℚ) (1694009837792,1694009837816) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw35,pw3,![pw263,pw264,pw265,pw266]⟩

private theorem check_110010011 : CornerCheck form profiles criticalQ box_110010011 :=
  cornerCheck_leaf box_110010011 qloPos qBounds.1 qBounds.2 qOne.le
    pt65 pt67 pt66 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_11001001 : CornerCheck form profiles criticalQ box_11001001 :=
  cornerCheck_split box_11001001 false check_110010010 check_110010011

private theorem check_1100100 : CornerCheck form profiles criticalQ box_1100100 :=
  cornerCheck_split box_1100100 true check_11001000 check_11001001

private def box_1100101 : RayRectangle := box_110010.half false true

private def pw267 := cornerPower qLo qHi (14219953/16777216:ℚ) (7694231399623,7694231399640) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (10945871/16777216:ℚ) (5082035400412,5082035400438) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (1637041/16777216:ℚ) (250115877046,250115877055) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (6751567/16777216:ℚ) (2362871212037,2362871212063) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw267,pw268,pw269,pw270]⟩

private theorem check_1100101 : CornerCheck form profiles criticalQ box_1100101 :=
  cornerCheck_leaf box_1100101 qloPos qBounds.1 qBounds.2 qOne.le
    pt62 pt68 pt63 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private theorem check_110010 : CornerCheck form profiles criticalQ box_110010 :=
  cornerCheck_split box_110010 false check_1100100 check_1100101

private def box_110011 : RayRectangle := box_11001.half false true

private def pw271 := cornerPower qLo qHi (7928493/8388608:ℚ) (9144702943402,9144702943410) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (4654419/8388608:ℚ) (3931224827934,3931224827961) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (460115/8388608:ℚ) (100378804489,100378804495) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw271,pw272,pw273,pw272]⟩

private theorem check_110011 : CornerCheck form profiles criticalQ box_110011 :=
  cornerCheck_leaf box_110011 qloPos qBounds.1 qBounds.2 qOne.le
    pt63 pt69 pt64 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private theorem check_11001 : CornerCheck form profiles criticalQ box_11001 :=
  cornerCheck_split box_11001 false check_110010 check_110011

private theorem check_1100 : CornerCheck form profiles criticalQ box_1100 :=
  cornerCheck_split box_1100 true check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half false true

private def box_11010 : RayRectangle := box_1101.half true false

private def pw274 := cornerPower qLo qHi (17033907/16777216:ℚ) (10243581767396,10243581767401) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (3937613/16777216:ℚ) (1005279723874,1005279723893) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (16520525/16777216:ℚ) (9758588601139,9758588601144) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw274,pw275,pw275,pw276]⟩

private theorem check_11010 : CornerCheck form profiles criticalQ box_11010 :=
  cornerCheck_leaf box_11010 qloPos qBounds.1 qBounds.2 qOne.le
    pt21 pt64 pt22 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_11011 : RayRectangle := box_1101.half true true

private def pw277 := cornerPower qLo qHi (4782763/4194304:ℚ) (12313255961415,12313255961436) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (1508693/4194304:ℚ) (1977803269400,1977803269424) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (3605845/4194304:ℚ) (7869419447058,7869419447073) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw277,pw278,pw278,pw279]⟩

private theorem check_11011 : CornerCheck form profiles criticalQ box_11011 :=
  cornerCheck_leaf box_11011 qloPos qBounds.1 qBounds.2 qOne.le
    pt64 pt70 pt71 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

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

private def pw280 := cornerPower qLo qHi (14450009/16777216:ℚ) (7892459522106,7892459522122) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (12812967/16777216:ℚ) (6523011460658,6523011460679) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (1867097/16777216:ℚ) (308073419486,308073419496) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (4424359/16777216:ℚ) (1209242747417,1209242747437) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw35,pw191,![pw280,pw281,pw282,pw283]⟩

private theorem check_11100000 : CornerCheck form profiles criticalQ box_11100000 :=
  cornerCheck_leaf box_11100000 qloPos qBounds.1 qBounds.2 qOne.le
    pt43 pt51 pt68 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_11100001 : RayRectangle := box_1110000.half true true

private def pw284 := cornerPower qLo qHi (30997163/33554432:ℚ) (8819277316673,8819277316684) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (27723093/33554432:ℚ) (7389134920504,7389134920522) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (1637035/33554432:ℚ) (83371474697,83371474702) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (6751573/33554432:ℚ) (787624846735,787624846752) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw35,pw174,![pw284,pw285,pw286,pw287]⟩

private theorem check_11100001 : CornerCheck form profiles criticalQ box_11100001 :=
  cornerCheck_leaf box_11100001 qloPos qBounds.1 qBounds.2 qOne.le
    pt51 pt52 pt73 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_1110000 : CornerCheck form profiles criticalQ box_1110000 :=
  cornerCheck_split box_1110000 true check_11100000 check_11100001

private def box_1110001 : RayRectangle := box_111000.half false true

private def pw288 := cornerPower qLo qHi (8158549/8388608:ℚ) (9568821408607,9568821408613) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (6521515/8388608:ℚ) (6709620808330,6709620808351) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (230059/8388608:ℚ) (33459947272,33459947276) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (2327211/8388608:ℚ) (1310409614671,1310409614692) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw15,pw174,![pw288,pw289,pw290,pw291]⟩

private theorem check_1110001 : CornerCheck form profiles criticalQ box_1110001 :=
  cornerCheck_leaf box_1110001 qloPos qBounds.1 qBounds.2 qOne.le
    pt68 pt74 pt69 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private theorem check_111000 : CornerCheck form profiles criticalQ box_111000 :=
  cornerCheck_split box_111000 false check_1110000 check_1110001

private def box_111001 : RayRectangle := box_11100.half true true

private def box_1110010 : RayRectangle := box_111001.half false false

private def box_11100100 : RayRectangle := box_1110010.half true false

private def pw292 := cornerPower qLo qHi (8273577/8388608:ℚ) (9783531197886,9783531197890) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (7455063/8388608:ℚ) (8294472436983,8294472436996) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (115031/8388608:ℚ) (11153546275,11153546279) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (1163607/8388608:ℚ) (436804097353,436804097365) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw35,pw208,![pw292,pw293,pw294,pw295]⟩

private theorem check_11100100 : CornerCheck form profiles criticalQ box_11100100 :=
  cornerCheck_leaf box_11100100 qloPos qBounds.1 qBounds.2 qOne.le
    pt52 pt55 pt74 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_11100101 : RayRectangle := box_1110010.half true true

private def pw296 := cornerPower qLo qHi (35191453/33554432:ℚ) (10784216692001,10784216692009) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (31917411/33554432:ℚ) (9237853512447,9237853512455) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (2557283/33554432:ℚ) (169066565233,169066565241) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw35,pw0,![pw296,pw297,pw298,pw298]⟩

private theorem check_11100101 : CornerCheck form profiles criticalQ box_11100101 :=
  cornerCheck_leaf box_11100101 qloPos qBounds.1 qBounds.2 qOne.le
    pt55 pt56 pt76 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_1110010 : CornerCheck form profiles criticalQ box_1110010 :=
  cornerCheck_split box_1110010 true check_11100100 check_11100101

private def box_1110011 : RayRectangle := box_111001.half false true

private def pw299 := cornerPower qLo qHi (18414243/16777216:ℚ) (11590077301245,11590077301259) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (15140189/16777216:ℚ) (8498235113069,8498235113082) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (2557277/16777216:ℚ) (507197809579,507197809592) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw299,pw300,pw301,pw301]⟩

private theorem check_1110011 : CornerCheck form profiles criticalQ box_1110011 :=
  cornerCheck_leaf box_1110011 qloPos qBounds.1 qBounds.2 qOne.le
    pt74 pt77 pt75 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_111001 : CornerCheck form profiles criticalQ box_111001 :=
  cornerCheck_split box_111001 false check_1110010 check_1110011

private theorem check_11100 : CornerCheck form profiles criticalQ box_11100 :=
  cornerCheck_split box_11100 true check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half false true

private def box_111010 : RayRectangle := box_11101.half true false

private def pw302 := cornerPower qLo qHi (17954131/16777216:ℚ) (11134441000500,11134441000511) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (11405997/16777216:ℚ) (5424771570286,5424771570312) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (3017389/16777216:ℚ) (659268795360,659268795375) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (7211693/16777216:ℚ) (2623141545200,2623141545227) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw3,pw174,![pw302,pw303,pw304,pw305]⟩

private theorem check_111010 : CornerCheck form profiles criticalQ box_111010 :=
  cornerCheck_leaf box_111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt69 pt75 pt70 pt79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_111011 : RayRectangle := box_11101.half true true

private def pw306 := cornerPower qLo qHi (5012819/4194304:ℚ) (13265119154088,13265119154116) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (3375789/4194304:ℚ) (7088631941070,7088631941089) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (1278637/4194304:ℚ) (1521590599558,1521590599580) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw306,pw307,pw308,pw308]⟩

private theorem check_111011 : CornerCheck form profiles criticalQ box_111011 :=
  cornerCheck_leaf box_111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt75 pt78 pt79 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_11101 : CornerCheck form profiles criticalQ box_11101 :=
  cornerCheck_split box_11101 true check_111010 check_111011

private theorem check_1110 : CornerCheck form profiles criticalQ box_1110 :=
  cornerCheck_split box_1110 false check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def pw309 := cornerPower qLo qHi (11662671/8388608:ℚ) (16858580748728,16858580748790) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (5114545/8388608:ℚ) (4564767554907,4564767554934) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw309,pw310,pw310,pw310]⟩

private theorem check_1111 : CornerCheck form profiles criticalQ box_1111 :=
  cornerCheck_leaf box_1111 qloPos qBounds.1 qBounds.2 qOne.le
    pt70 pt80 pt72 pt81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private theorem check_111 : CornerCheck form profiles criticalQ box_111 :=
  cornerCheck_split box_111 false check_1110 check_1111

private theorem check_11 : CornerCheck form profiles criticalQ box_11 :=
  cornerCheck_split box_11 true check_110 check_111

private theorem check_1 : CornerCheck form profiles criticalQ box_1 :=
  cornerCheck_split box_1 false check_10 check_11

private theorem check_root : CornerCheck form profiles criticalQ box_root :=
  cornerCheck_split box_root true check_0 check_1

def weights : Fin 8 → Fin 4 → ℚ := ![![(103/300:ℚ), (103/300:ℚ), (47/300:ℚ), (47/300:ℚ)], ![(103/300:ℚ), (103/300:ℚ), (59/300:ℚ), (7/60:ℚ)], ![(107/300:ℚ), (107/300:ℚ), (59/300:ℚ), (9/100:ℚ)], ![(37/100:ℚ), (103/300:ℚ), (59/300:ℚ), (9/100:ℚ)], ![(119/300:ℚ), (103/300:ℚ), (13/100:ℚ), (13/100:ℚ)], ![(119/300:ℚ), (103/300:ℚ), (17/100:ℚ), (9/100:ℚ)], ![(119/300:ℚ), (119/300:ℚ), (31/300:ℚ), (31/300:ℚ)], ![(119/300:ℚ), (119/300:ℚ), (7/60:ℚ), (9/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(28580247/100000000:ℚ), (71419753/200000000:ℚ), (71419753/200000000:ℚ)], ![(28580247/100000000:ℚ), (178549409/500000000:ℚ), (44637339/125000000:ℚ)], ![(264762939/1000000000:ℚ), (91497353/250000000:ℚ), (369247649/1000000000:ℚ)], ![(264960631/1000000000:ℚ), (182807741/500000000:ℚ), (369423887/1000000000:ℚ)], ![(244764653/1000000000:ℚ), (188608761/500000000:ℚ), (15120713/40000000:ℚ)], ![(48727773/200000000:ℚ), (188073549/500000000:ℚ), (380214037/1000000000:ℚ)], ![(99315483/500000000:ℚ), (400684517/1000000000:ℚ), (400684517/1000000000:ℚ)], ![(99315483/500000000:ℚ), (200342257/500000000:ℚ), (10017113/25000000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) (j : Fin 8) :
    RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 1 x y) (cornerShift 1 center x y) := by
  have hX : box_root.horizontal.Contains x := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hx
  have hY : box_root.vertical.Contains y := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hy
  have H := check_root x y hX hY
  have Hv := List.forall_iff_forall_mem.mp H (profiles.get j) (List.get_mem _ _)
  apply rayBudget_of_corner
  fin_cases j <;> exact Hv

end HlawkaCompactBox1001Chart1
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    (let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 10 → Fin 4 → ℚ := ![![(91/300:ℚ), (91/300:ℚ), (59/300:ℚ), (59/300:ℚ)], ![(19/60:ℚ), (29/100:ℚ), (59/300:ℚ), (59/300:ℚ)], ![(103/300:ℚ), (103/300:ℚ), (47/300:ℚ), (47/300:ℚ)], ![(103/300:ℚ), (103/300:ℚ), (59/300:ℚ), (7/60:ℚ)], ![(37/100:ℚ), (103/300:ℚ), (59/300:ℚ), (9/100:ℚ)], ![(119/300:ℚ), (29/100:ℚ), (47/300:ℚ), (47/300:ℚ)], ![(119/300:ℚ), (29/100:ℚ), (59/300:ℚ), (7/60:ℚ)], ![(119/300:ℚ), (19/60:ℚ), (59/300:ℚ), (9/100:ℚ)], ![(119/300:ℚ), (103/300:ℚ), (13/100:ℚ), (13/100:ℚ)], ![(119/300:ℚ), (103/300:ℚ), (17/100:ℚ), (9/100:ℚ)]]
      let A : Fin 10 → Fin 3 → ℚ := ![![(159888783/500000000:ℚ), (170066439/500000000:ℚ), (85022389/250000000:ℚ)], ![(63955579/200000000:ℚ), (34001577/100000000:ℚ), (68041267/200000000:ℚ)], ![(279709439/1000000000:ℚ), (71859861/200000000:ℚ), (45123907/125000000:ℚ)], ![(27958681/100000000:ℚ), (178765681/500000000:ℚ), (90720457/250000000:ℚ)], ![(53029093/200000000:ℚ), (181787819/500000000:ℚ), (371278897/1000000000:ℚ)], ![(281639877/1000000000:ℚ), (362405633/1000000000:ℚ), (35595449/100000000:ℚ)], ![(140509787/500000000:ℚ), (356335207/1000000000:ℚ), (362645219/1000000000:ℚ)], ![(132833701/500000000:ℚ), (356991957/1000000000:ℚ), (377340641/1000000000:ℚ)], ![(249761347/1000000000:ℚ), (187460069/500000000:ℚ), (75063703/200000000:ℚ)], ![(249761347/1000000000:ℚ), (46224297/125000000:ℚ), (380444277/1000000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 10,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(103/300:ℚ), (103/300:ℚ), (47/300:ℚ), (47/300:ℚ)], ![(103/300:ℚ), (103/300:ℚ), (59/300:ℚ), (7/60:ℚ)], ![(107/300:ℚ), (107/300:ℚ), (59/300:ℚ), (9/100:ℚ)], ![(37/100:ℚ), (103/300:ℚ), (59/300:ℚ), (9/100:ℚ)], ![(119/300:ℚ), (103/300:ℚ), (13/100:ℚ), (13/100:ℚ)], ![(119/300:ℚ), (103/300:ℚ), (17/100:ℚ), (9/100:ℚ)], ![(119/300:ℚ), (119/300:ℚ), (31/300:ℚ), (31/300:ℚ)], ![(119/300:ℚ), (119/300:ℚ), (7/60:ℚ), (9/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(28580247/100000000:ℚ), (71419753/200000000:ℚ), (71419753/200000000:ℚ)], ![(28580247/100000000:ℚ), (178549409/500000000:ℚ), (44637339/125000000:ℚ)], ![(264762939/1000000000:ℚ), (91497353/250000000:ℚ), (369247649/1000000000:ℚ)], ![(264960631/1000000000:ℚ), (182807741/500000000:ℚ), (369423887/1000000000:ℚ)], ![(244764653/1000000000:ℚ), (188608761/500000000:ℚ), (15120713/40000000:ℚ)], ![(48727773/200000000:ℚ), (188073549/500000000:ℚ), (380214037/1000000000:ℚ)], ![(99315483/500000000:ℚ), (400684517/1000000000:ℚ), (400684517/1000000000:ℚ)], ![(99315483/500000000:ℚ), (200342257/500000000:ℚ), (10017113/25000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) := by
  intro x y hx hy
  constructor
  · refine ⟨cornerShift 1 HlawkaCompactBox1000Chart1.center x y,?_⟩
    intro j
    have H := HlawkaCompactBox1000Chart1.verified x y hx hy j
    fin_cases j <;> exact H
  · refine ⟨cornerShift 1 HlawkaCompactBox1001Chart1.center x y,?_⟩
    intro j
    have H := HlawkaCompactBox1001Chart1.verified x y hx hy j
    fin_cases j <;> exact H


#print axioms solution

