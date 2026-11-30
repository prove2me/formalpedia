-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g25
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T02:19:19.239547+00:00
-- url     : https://prove2.me/submissions/141054b7-d307-4e90-9d24-bce2ea49e9f3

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

structure PackedPowerRow where
  center : ℕ × ℕ
  left : ℕ × ℕ
  right : ℕ × ℕ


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
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def RayProfile.omittedBeta (p : RayProfile) (j : Fin 3) : ℚ :=
  (p.coefficients j-p.weights (![2,1,0] j))/p.weights 3

def RayProfile.OmittedCoherent (p : RayProfile) : Prop :=
  0 ≤ p.weights 3 ∧ ∀ j,
    p.coefficients j = p.weights (![2,1,0] j)+p.weights 3*p.omittedBeta j

instance (p : RayProfile) : Decidable p.OmittedCoherent := by
  unfold RayProfile.OmittedCoherent
  infer_instance

def omittedCornerArgs {R : Type*} [Sub R] (x : Fin 3 → R) : Fin 4 → R :=
  ![x 0,x 1,x 2,x 2-x 0-x 1]

def omittedCornerCenter (r : RayRectangle) (main : Fin 3) : Fin 4 → ℚ :=
  omittedCornerArgs (rayPoint main ((r.horizontal.lo+r.horizontal.hi)/2) ((r.vertical.lo+r.vertical.hi)/2))

def omittedCornerX (main : Fin 3) : Fin 4 → ℚ :=
  omittedCornerArgs (![![0,1,0],![1,0,0],![1,0,0]] main)

def omittedCornerY (main : Fin 3) : Fin 4 → ℚ :=
  omittedCornerArgs (![![0,0,1],![0,0,1],![0,1,0]] main)

def RayProfile.omittedWeights (p : RayProfile) : Fin 4 → ℚ :=
  ![-p.omittedBeta 0,-p.omittedBeta 1,-p.omittedBeta 2,1]

def omittedCornerPowerRows (r : RayRectangle) (main : Fin 3)
    (data : Fin 4 → PackedPowerRow) (i : Fin 4) : PowerRowCertificate :=
  let c := omittedCornerCenter r main i
  let range := affineArgumentInterval c (omittedCornerX main i) (omittedCornerY main i)
    r.horizontal.radius r.vertical.radius
  ⟨powerIntervalFromScaled |c| (data i).center,
    powerIntervalFromScaled |range.lo| (data i).left,
    powerIntervalFromScaled |range.hi| (data i).right⟩

def OmittedCornerValid (r : RayRectangle) (main : Fin 3) (lo hi : ℚ)
    (data : Fin 4 → PackedPowerRow) (profiles : List RayProfile) : Prop :=
  let c := omittedCornerCenter r main
  let u := omittedCornerX main
  let v := omittedCornerY main
  let rx := r.horizontal.radius
  let ry := r.vertical.radius
  let powers := omittedCornerPowerRows r main data
  (∀ i,(powers i).Valid (c i) (affineArgumentInterval (c i) (u i) (v i) rx ry) lo hi) ∧
    profiles.Forall (fun p => p.weights 3 = 0 ∨
      affinePowerBound p.omittedWeights u v (fun i => (powers i).center.values)
        (fun i => (powers i).slopes (affineArgumentInterval (c i) (u i) (v i) rx ry)) rx ry hi≤0)

instance (r : RayRectangle) (main : Fin 3) (lo hi : ℚ) (data : Fin 4 → PackedPowerRow)
    (profiles : List RayProfile) : Decidable (OmittedCornerValid r main lo hi data profiles) := by
  unfold OmittedCornerValid
  infer_instance

theorem omittedCornerArgs_affine (r : RayRectangle) (main : Fin 3) (x y : ℝ) (i : Fin 4) :
    omittedCornerArgs (rayPoint main x y) i =
      (omittedCornerCenter r main i:ℝ)+(omittedCornerX main i:ℝ)*
        (x-((r.horizontal.lo+r.horizontal.hi)/2:ℚ))+(omittedCornerY main i:ℝ)*
        (y-((r.vertical.lo+r.vertical.hi)/2:ℚ)) := by
  fin_cases main <;> fin_cases i <;> simp [omittedCornerCenter,omittedCornerX,omittedCornerY,
    omittedCornerArgs, rayPoint,Matrix.cons_val_two,Matrix.cons_val_three] <;> ring

private theorem omittedCorner_budget {q : ℝ} {p : RayProfile} (hp : p.OmittedCoherent)
    (x : Fin 3 → ℝ) (h : p.weights 3 = 0 ∨
      moment q (x 2-x 0-x 1) - (∑ j, (p.omittedBeta j:ℝ)*moment q (x j)) ≤ 0) :
    RayBudget q (fun i => (p.weights i:ℝ)) (fun j => (p.coefficients j:ℝ))
      x (x 0+x 1-x 2) := by
  have hRow (i : Fin 4) : (signCenters (x 0) (x 1) (x 2) i-(x 0+x 1-x 2))/2 =
      (![x 2,-x 1,-x 0,x 2-x 0-x 1] : Fin 4 → ℝ) i := by
    fin_cases i <;> simp [signCenters,Matrix.cons_val_two,Matrix.cons_val_three] <;> ring
  have hCoeffs (j : Fin 3) : (p.coefficients j:ℝ) =
      (p.weights (![2,1,0] j):ℝ)+(p.weights 3:ℝ)*(p.omittedBeta j:ℝ) := by
    exact_mod_cast hp.2 j
  have hE : (p.weights 3:ℝ)*(moment q (x 2-x 0-x 1)-
      (∑ j, (p.omittedBeta j:ℝ)*moment q (x j)))≤0 := by
    rcases h with h₀ | h₁
    · simp [h₀]
    · exact mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast hp.1) h₁
  unfold RayBudget
  simp_rw [hRow,hCoeffs]
  rw [Fin.sum_univ_four,Fin.sum_univ_three]
  rw [Fin.sum_univ_three] at hE
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,
    Matrix.head_cons,Matrix.tail_cons,moment_even] at ⊢
  nlinarith only [hE]

theorem omittedCorner_centered {r : RatInterval} {x : ℝ} (hx : r.Contains x) :
    |x-((r.lo+r.hi)/2:ℚ)| ≤ (r.radius:ℝ) := by
  unfold RatInterval.radius
  push_cast
  exact abs_le.mpr ⟨by linarith only [hx.1],by linarith only [hx.2]⟩

theorem adaptiveCornerCheck_omitted {r : RayRectangle} {main : Fin 3} {ps : List RayProfile}
    {lo hi : ℚ} {q : ℝ} (data : Fin 4 → PackedPowerRow) (hlo : 1<lo)
    (hl : (lo:ℝ)≤q) (hh : q≤(hi:ℝ)) (hm : ps.Forall RayProfile.OmittedCoherent)
    (H : OmittedCornerValid r main lo hi data ps) : AdaptiveCornerCheck main ps q r := by
  intro x y hx hy
  let R := rayPoint main x y
  refine ⟨R 0+R 1-R 2,List.forall_iff_forall_mem.mpr ?_⟩
  intro p hp
  apply omittedCorner_budget (List.forall_iff_forall_mem.mp hm p hp)
  obtain ⟨valid,check⟩ := H
  rcases List.forall_iff_forall_mem.mp check p hp with h₀ | h₁
  · exact Or.inl h₀
  · right
    have HB := affinePowerSum_nonpos_of_certificate p.omittedWeights (omittedCornerCenter r main)
      (omittedCornerX main) (omittedCornerY main) (omittedCornerPowerRows r main data)
      hlo hl hh valid h₁ (omittedCorner_centered hx) (omittedCorner_centered hy)
    unfold affinePowerSum at HB
    simp_rw [← omittedCornerArgs_affine] at HB
    rw [Fin.sum_univ_four] at HB
    rw [Fin.sum_univ_three]
    simp only [RayProfile.omittedWeights,omittedCornerArgs,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,Rat.cast_neg,Rat.cast_one,one_mul] at HB
    linarith only [HB]


end HlawkaSchatten.Threshold
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaExplicitHighZeroBox11001100Ray2

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(2179/15840:ℚ), (2059/5280:ℚ), (1871/3960:ℚ), (0:ℚ)],![(1871/3960:ℚ), (2059/5280:ℚ), (2179/15840:ℚ)]⟩,
  ⟨![(2179/16000:ℚ), (6177/16000:ℚ), (1871/4000:ℚ), (1/100:ℚ)],![(1937395441/4194304000:ℚ), (3295396141/8388608000:ℚ), (1218420977/8388608000:ℚ)]⟩,
  ⟨![(133/990:ℚ), (173/440:ℚ), (1871/3960:ℚ), (0:ℚ)],![(1871/3960:ℚ), (173/440:ℚ), (133/990:ℚ)]⟩,
  ⟨![(133/1000:ℚ), (1557/4000:ℚ), (1871/4000:ℚ), (1/100:ℚ)],![(3876110747/8388608000:ℚ), (3320356039/8388608000:ℚ), (596070607/4194304000:ℚ)]⟩,
  ⟨![(247/1980:ℚ), (173/440:ℚ), (1909/3960:ℚ), (0:ℚ)],![(1909/3960:ℚ), (173/440:ℚ), (247/1980:ℚ)]⟩,
  ⟨![(247/2000:ℚ), (1557/4000:ℚ), (1909/4000:ℚ), (1/100:ℚ)],![(1980851259/4194304000:ℚ), (414196993/1048576000:ℚ), (556664769/4194304000:ℚ)]⟩,
  ⟨![(2179/15840:ℚ), (5999/15840:ℚ), (1277/2640:ℚ), (0:ℚ)],![(1277/2640:ℚ), (5999/15840:ℚ), (2179/15840:ℚ)]⟩,
  ⟨![(2179/16000:ℚ), (5999/16000:ℚ), (3831/8000:ℚ), (1/100:ℚ)],![(992209529/2097152000:ℚ), (1600554811/4194304000:ℚ), (609330131/4194304000:ℚ)]⟩,
  ⟨![(247/1980:ℚ), (3101/7920:ℚ), (1277/2640:ℚ), (0:ℚ)],![(1277/2640:ℚ), (3101/7920:ℚ), (247/1980:ℚ)]⟩,
  ⟨![(247/2000:ℚ), (3101/8000:ℚ), (3831/8000:ℚ), (1/100:ℚ)],![(994005829/2097152000:ℚ), (3299242381/8388608000:ℚ), (1113342303/8388608000:ℚ)]⟩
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

private theorem qloStrict : 1 < qLo := by norm_num [qLo]

private theorem hOmitted : rayProfiles.Forall RayProfile.OmittedCoherent := by decide +kernel

private def box_root : RayRectangle := RayRectangle.root

private def box_0 : RayRectangle := box_root.half false false

private def box_00 : RayRectangle := box_0.half true false

private def box_000 : RayRectangle := box_00.half false false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw1,pw2]⟩

private def pw3 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (1294197/4194304:ℚ) (1551042924004,1551042924026) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (2900107/4194304:ℚ) (5572066418014,5572066418039) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (5488501/4194304:ℚ) (15314889286171,15314889286217) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw4,pw6]⟩

private def pw7 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (7475181/33554432:ℚ) (925552996285,925552996303) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (9302035/33554432:ℚ) (1308890744289,1308890744310) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (57806829/33554432:ℚ) (23681789200418,23681789200558) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (10087713/16777216:ℚ) (4465177291308,4465177291335) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (6689503/16777216:ℚ) (2328537283907,2328537283933) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (1699105/16777216:ℚ) (265311028583,265311028592) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (18476321/16777216:ℚ) (11652066636571,11652066636586) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw11,pw12,pw13,pw14]⟩

private def pw15 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap1Cap : ℚ := 4*(pw7.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw7 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw17 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def pw18 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def pw19 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def pw20 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def shift_000 : Fin 3 → ℚ := ![(-716621/4194304:ℚ), (1756307/16777216:ℚ), (-3305015/4194304:ℚ)]

private def mixed_000 : ℚ := (-290083/1048576:ℚ)

private def form_000 : CornerBilinear := cornerBilinearOf 2 shift_000 mixed_000

private theorem check_000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000) (cross:=mixed_000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000) (ps:=profiles) box_000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw18,pw19,pw20] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_001 : RayRectangle := box_00.half false true

private def box_0010 : RayRectangle := box_001.half true false

private def pw21 := cornerPower qLo qHi (501287/1048576:ℚ) (3104546486307,3104546486335) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (23001/1048576:ℚ) (23484422835,23484422839) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (1549863/1048576:ℚ) (18576233914542,18576233914622) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw21,pw22,pw22,pw23]⟩

private def pw24 := cornerPower qLo qHi (7651763/16777216:ℚ) (2881334929422,2881334929449) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (9125453/16777216:ℚ) (3809185810975,3809185811002) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (24428979/16777216:ℚ) (18140229271865,18140229271941) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw24,pw24,pw25,pw26]⟩

private def pw27 := cornerPower qLo qHi (11310919/16777216:ℚ) (5353274890550,5353274890576) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (2922311/16777216:ℚ) (626648237706,626648237721) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (5466297/16777216:ℚ) (1690756201002,1690756201025) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (19699527/16777216:ℚ) (12898190608272,12898190608297) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw27,pw28,pw29,pw30]⟩

private def gap2Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw31 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def pw32 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def pw33 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def pw34 := cornerPower (2-qHi) (2-qLo) (4/7:ℚ) (7927387655248,7927387655298) (by decide +kernel)

private def shift_0010 : Fin 3 → ℚ := ![(3055645/8388608:ℚ), (133787/1048576:ℚ), (-6581467/8388608:ℚ)]

private def mixed_0010 : ℚ := (1247691/4194304:ℚ)

private def form_0010 : CornerBilinear := cornerBilinearOf 2 shift_0010 mixed_0010

private theorem check_0010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010) (cross:=mixed_0010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010) (ps:=profiles) box_0010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw31,pw32,pw33,pw34] (by decide +kernel) (gx:=gap2Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def pw35 := cornerPower qLo qHi (18956891/33554432:ℚ) (4045354589129,4045354589157) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (2179675/33554432:ℚ) (131244725719,131244725726) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (6208933/33554432:ℚ) (689677093227,689677093243) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (44122715/33554432:ℚ) (15433754723589,15433754723637) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw35,pw36,pw37,pw38]⟩

private def pw39 := cornerPower qLo qHi (6460319/8388608:ℚ) (6610104017075,6610104017097) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (1928289/8388608:ℚ) (972687350985,972687351003) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (168863/8388608:ℚ) (20495442354,20495442357) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (8557471/8388608:ℚ) (10320926841803,10320926841809) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw39,pw40,pw41,pw42]⟩

private def pw43 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw44 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw44.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw45 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def pw46 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def pw47 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def pw48 := cornerPower (2-qHi) (2-qLo) (2/3:ℚ) (8451144436543,8451144436583) (by decide +kernel)

private def shift_00110 : Fin 3 → ℚ := ![(-735773/2097152:ℚ), (-38935/262144:ℚ), (-7364955/8388608:ℚ)]

private def mixed_00110 : ℚ := (-2750143/2097152:ℚ)

private def form_00110 : CornerBilinear := cornerBilinearOf 2 shift_00110 mixed_00110

private theorem check_00110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110) (cross:=mixed_00110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110) (ps:=profiles) box_00110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt3 pt7 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw46,pw47,pw48] (by decide +kernel) (gx:=gap3Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_00111 : RayRectangle := box_0011.half false true

private def box_001110 : RayRectangle := box_00111.half true false

private def pw49 := cornerPower qLo qHi (12066707/16777216:ℚ) (5931199453609,5931199453632) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (516205/16777216:ℚ) (40151230348,40151230352) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (20455315/16777216:ℚ) (13691263188440,13691263188472) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw49,pw50,pw50,pw51]⟩

private def pw52 := cornerPower qLo qHi (6716301/8388608:ℚ) (7030017707540,7030017707560) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (424845/8388608:ℚ) (88459696997,88459697003) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (1672307/8388608:ℚ) (776128522119,776128522136) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (8813453/8388608:ℚ) (10814520311991,10814520312000) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw52,pw53,pw54,pw55]⟩

private def gap4Cap : ℚ := 4*(pw43.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw43 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw56 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw57 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def pw58 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def shift_001110 : Fin 3 → ℚ := ![(2395671/4194304:ℚ), (-24531/2097152:ℚ), (-7165677/8388608:ℚ)]

private def mixed_001110 : ℚ := (933157/1048576:ℚ)

private def form_001110 : CornerBilinear := cornerBilinearOf 2 shift_001110 mixed_001110

private theorem check_001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001110) (cross:=mixed_001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001110) (ps:=profiles) box_001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt9 pt6 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw56,pw47,pw57,pw58] (by decide +kernel) (gx:=gap4Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_001111 : RayRectangle := box_00111.half true true

private def pw59 := cornerPower qLo qHi (32236965/33554432:ℚ) (9384872963933,9384872963940) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (1317467/33554432:ℚ) (59091721624,59091721629) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw59,pw60,pw60,pw59]⟩

private def pw61 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw62 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def pw63 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (by decide +kernel)

private def shift_001111 : Fin 3 → ℚ := ![(-2201385/4194304:ℚ), (-1177457/4194304:ℚ), (-15459749/16777216:ℚ)]

private def mixed_001111 : ℚ := (-3663899/1048576:ℚ)

private def form_001111 : CornerBilinear := cornerBilinearOf 2 shift_001111 mixed_001111

private theorem check_001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111) (cross:=mixed_001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111) (ps:=profiles) box_001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt8 pt10 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw61,pw44,pw62,pw63] (by decide +kernel) (gx:=gap4Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private theorem check_00111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00111 :=
  adaptiveCornerCheck_split box_00111 true check_001110 check_001111

private theorem check_0011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0011 :=
  adaptiveCornerCheck_split box_0011 false check_00110 check_00111

private theorem check_001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_split box_001 true check_0010 check_0011

private theorem check_00 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 false check_000 check_001

private def box_01 : RayRectangle := box_0.half true true

private def box_010 : RayRectangle := box_01.half false false

private def box_0100 : RayRectangle := box_010.half true false

private def pw64 := cornerPower qLo qHi (15768337/33554432:ℚ) (3021268764713,3021268764741) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (34563311/33554432:ℚ) (10480723215709,10480723215715) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (32545553/33554432:ℚ) (9527658725647,9527658725653) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw64,pw65,pw64,pw66]⟩

private def pw67 := cornerPower qLo qHi (6417721/8388608:ℚ) (6541155744179,6541155744201) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (6165191/8388608:ℚ) (6137927898412,6137927898435) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (2223417/8388608:ℚ) (1218993230850,1218993230871) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw67,pw68,pw69,pw67]⟩

private def gap5Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap5 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw70 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def pw71 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (by decide +kernel)

private def shift_0100 : Fin 3 → ℚ := ![(-716621/4194304:ℚ), (2812453/8388608:ℚ), (-3305015/4194304:ℚ)]

private def mixed_0100 : ℚ := (-80697/4194304:ℚ)

private def form_0100 : CornerBilinear := cornerBilinearOf 2 shift_0100 mixed_0100

private theorem check_0100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0100) (cross:=mixed_0100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0100) (ps:=profiles) box_0100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt12 pt3 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw70,pw16,pw71] (by decide +kernel) (gx:=gap0Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_0101 : RayRectangle := box_010.half true true

private def pw72 := cornerPower qLo qHi (5412309/8388608:ℚ) (4993097414628,4993097414655) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (11364907/8388608:ℚ) (16181489376758,16181489376813) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw72,pw73,pw72,pw72]⟩

private def pw74 := cornerPower qLo qHi (30978073/33554432:ℚ) (8810670199222,8810670199232) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (36130791/33554432:ℚ) (11244004384396,11244004384408) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (14200857/33554432:ℚ) (2559287018167,2559287018193) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw74,pw75,pw76,pw76]⟩

private def gap6Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw16.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw77 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw78 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (by decide +kernel)

private def pw79 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def pw80 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def shift_0101 : Fin 3 → ℚ := ![(-2087649/8388608:ℚ), (3655129/8388608:ℚ), (-878921/1048576:ℚ)]

private def mixed_0101 : ℚ := (286855/2097152:ℚ)

private def form_0101 : CornerBilinear := cornerBilinearOf 2 shift_0101 mixed_0101

private theorem check_0101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101) (cross:=mixed_0101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101) (ps:=profiles) box_0101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt14 pt13 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw77,pw78,pw79,pw80] (by decide +kernel) (gx:=gap0Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_split box_010 true check_0100 check_0101

private def box_011 : RayRectangle := box_01.half false true

private def box_0110 : RayRectangle := box_011.half true false

private def box_01100 : RayRectangle := box_0110.half false false

private def box_011000 : RayRectangle := box_01100.half true false

private def pw81 := cornerPower qLo qHi (11355495/16777216:ℚ) (5386751523633,5386751523658) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (9616025/16777216:ℚ) (4138815145569,4138815145596) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (2966887/16777216:ℚ) (641865855990,641865856005) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (15549799/16777216:ℚ) (8865515183350,8865515183360) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw81,pw82,pw83,pw84]⟩

private def pw85 := cornerPower qLo qHi (28267961/33554432:ℚ) (7620631650169,7620631650186) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (13675079/33554432:ℚ) (2410737049301,2410737049327) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (3102137/33554432:ℚ) (229619011347,229619011356) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw85,pw86,pw87,pw85]⟩

private def gap7Cap : ℚ := 4*(pw43.cert.values.hi)

private theorem gap7 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_uniform pw43 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw88 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw89 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def pw90 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def shift_011000 : Fin 3 → ℚ := ![(-735773/2097152:ℚ), (938249/2097152:ℚ), (-7364955/8388608:ℚ)]

private def mixed_011000 : ℚ := (108879/1048576:ℚ)

private def form_011000 : CornerBilinear := cornerBilinearOf 2 shift_011000 mixed_011000

private theorem check_011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011000) (cross:=mixed_011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011000) (ps:=profiles) box_011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt16 pt8 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw89,pw47,pw90] (by decide +kernel) (gx:=gap3Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_011001 : RayRectangle := box_01100.half true true

private def pw91 := cornerPower qLo qHi (30733171/33554432:ℚ) (8700526564841,8700526564852) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (19598477/33554432:ℚ) (4264494531360,4264494531387) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (5567347/33554432:ℚ) (580187297037,580187297051) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (22344563/33554432:ℚ) (5249651216130,5249651216155) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw91,pw92,pw93,pw94]⟩

private def gap8Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw44.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw95 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def pw96 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def shift_011001 : Fin 3 → ℚ := ![(-1857351/4194304:ℚ), (1111889/2097152:ℚ), (-7538595/8388608:ℚ)]

private def mixed_011001 : ℚ := (123671/262144:ℚ)

private def form_011001 : CornerBilinear := cornerBilinearOf 2 shift_011001 mixed_011001

private theorem check_011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011001) (cross:=mixed_011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011001) (ps:=profiles) box_011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt13 pt17 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw77,pw95,pw96,pw77] (by decide +kernel) (gx:=gap3Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_01100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_split box_01100 true check_011000 check_011001

private def box_01101 : RayRectangle := box_0110.half false true

private def box_011010 : RayRectangle := box_01101.half true false

private def box_0110100 : RayRectangle := box_011010.half false false

private def pw97 := cornerPower qLo qHi (14663667/16777216:ℚ) (8078219736781,8078219736796) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (2113549/16777216:ℚ) (374970612243,374970612254) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (16397/16777216:ℚ) (169563902,169563905) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (16760819/16777216:ℚ) (9984513997914,9984513997917) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw43,pw3,![pw97,pw98,pw99,pw100]⟩

private def pw101 := cornerPower qLo qHi (31060971/33554432:ℚ) (8848068963134,8848068963144) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (10882069/33554432:ℚ) (1678388320742,1678388320765) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (1700843/33554432:ℚ) (88580430441,88580430447) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (26866667/33554432:ℚ) (7030624494880,7030624494900) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw43,pw15,![pw101,pw102,pw103,pw104]⟩

private def pw105 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw106 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap9Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw106.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw106 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw107 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def pw108 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def shift_0110100 : Fin 3 → ℚ := ![(-694453/1048576:ℚ), (3153715/4194304:ℚ), (-1002261/1048576:ℚ)]

private def mixed_0110100 : ℚ := (86631/65536:ℚ)

private def form_0110100 : CornerBilinear := cornerBilinearOf 2 shift_0110100 mixed_0110100

private theorem check_0110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110100) (cross:=mixed_0110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110100) (ps:=profiles) box_0110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt17 pt19 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw77,pw107,pw108,pw70] (by decide +kernel) (gx:=gap9Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_0110101 : RayRectangle := box_011010.half false true

private def box_01101010 : RayRectangle := box_0110101.half true false

private def box_011010100 : RayRectangle := box_01101010.half false false

private def pw109 := cornerPower qLo qHi (15021035/16777216:ℚ) (8392474699607,8392474699620) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (3853333/16777216:ℚ) (971390476529,971390476547) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (340971/16777216:ℚ) (20808441861,20808441865) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw43,pw43,![pw109,pw110,pw111,pw109]⟩

private def pw112 := cornerPower qLo qHi (30959549/33554432:ℚ) (8802321239978,8802321239989) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (2594883/33554432:ℚ) (173023379267,173023379275) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (497731/33554432:ℚ) (12632566216,12632566220) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (33056701/33554432:ℚ) (9765916077279,9765916077284) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw105,pw3,![pw112,pw113,pw114,pw115]⟩

private def pw116 := cornerPower qLo qHi (31660301/33554432:ℚ) (9120186211820,9120186211828) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (6088435/33554432:ℚ) (668583587162,668583587178) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (203021/33554432:ℚ) (3049453593,3049453596) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (29563149/33554432:ℚ) (8181413281637,8181413281651) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw105,pw43,![pw116,pw117,pw118,pw119]⟩

private def pw120 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw121 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap10Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw121.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw121 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap11Cap : ℚ := 4*(pw105.cert.values.hi)

private theorem gap11 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_uniform pw105 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw122 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def shift_011010100 : Fin 3 → ℚ := ![(-583639/1048576:ℚ), (88149/131072:ℚ), (-3953637/4194304:ℚ)]

private def mixed_011010100 : ℚ := (437/4096:ℚ)

private def form_011010100 : CornerBilinear := cornerBilinearOf 2 shift_011010100 mixed_011010100

private theorem check_011010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010100) (cross:=mixed_011010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010100) (ps:=profiles) box_011010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt21 pt22 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw61,pw44,pw122,pw80] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_011010101 : RayRectangle := box_01101010.half false true

private def box_0110101010 : RayRectangle := box_011010101.half true false

private def box_01101010100 : RayRectangle := box_0110101010.half false false

private def pw123 := cornerPower qLo qHi (31449915/33554432:ℚ) (9024317075992,9024317076001) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (4201669/33554432:ℚ) (371401684596,371401684607) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (7365/33554432:ℚ) (15896166,15896169) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw105,pw105,![pw123,pw124,pw125,pw123]⟩

private def pw126 := cornerPower qLo qHi (31638537/33554432:ℚ) (9110251413861,9110251413870) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (1915895/33554432:ℚ) (106977439404,106977439411) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (867319/33554432:ℚ) (30462072562,30462072567) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (32687113/33554432:ℚ) (9593425402655,9593425402660) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw120,pw3,![pw126,pw127,pw128,pw129]⟩

private def pw130 := cornerPower qLo qHi (32349857/33554432:ℚ) (9437016537773,9437016537780) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (3301727/33554432:ℚ) (253471377148,253471377157) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (155999/33554432:ℚ) (2008500616,2008500619) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (31301281/33554432:ℚ) (8956812859522,8956812859532) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw120,pw105,![pw130,pw131,pw132,pw133]⟩

private def pw134 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def gap12Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw122.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw122 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap13Cap : ℚ := 4*(pw120.cert.values.hi)

private theorem gap13 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_uniform pw120 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw135 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def shift_01101010100 : Fin 3 → ℚ := ![(-38675/131072:ℚ), (58151/524288:ℚ), (-15540309/16777216:ℚ)]

private def mixed_01101010100 : ℚ := (-110477/16384:ℚ)

private def form_01101010100 : CornerBilinear := cornerBilinearOf 2 shift_01101010100 mixed_01101010100

private theorem check_01101010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101010100) (cross:=mixed_01101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101010100) (ps:=profiles) box_01101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt24 pt25 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw61,pw135,pw122,pw80] (by decide +kernel) (gx:=gap12Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_01101010101 : RayRectangle := box_0110101010.half false true

private def box_011010101010 : RayRectangle := box_01101010101.half true false

private def pw136 := cornerPower qLo qHi (15988635/16777216:ℚ) (9265328022733,9265328022741) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (1312869/16777216:ℚ) (176295556802,176295556810) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (264293/16777216:ℚ) (13896080923,13896080927) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw120,pw120,![pw136,pw137,pw138,pw136]⟩

private def pw139 := cornerPower qLo qHi (16402711/16777216:ℚ) (9648517993010,9648517993015) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (898793/16777216:ℚ) (96697940345,96697940351) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (374505/16777216:ℚ) (24144110734,24144110738) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (15878423/16777216:ℚ) (9164305089196,9164305089204) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw3,pw120,![pw139,pw140,pw141,pw142]⟩

private def gap14Cap : ℚ := 4*(pw134.cert.values.hi)

private theorem gap14 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_uniform pw134 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap15Cap : ℚ := 4*(pw134.cert.values.hi)

private theorem gap15 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_uniform pw134 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_011010101010 : Fin 3 → ℚ := ![(-18535/131072:ℚ), (-44169/524288:ℚ), (-15459749/16777216:ℚ)]

private def mixed_011010101010 : ℚ := (-57431/4096:ℚ)

private def form_011010101010 : CornerBilinear := cornerBilinearOf 2 shift_011010101010 mixed_011010101010

private theorem check_011010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010101010) (cross:=mixed_011010101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010101010) (ps:=profiles) box_011010101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt27 pt11 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw108,pw121,pw80] (by decide +kernel) (gx:=gap14Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_011010101011 : RayRectangle := box_01101010101.half true true

private def pw143 := cornerPower qLo qHi (33131167/33554432:ℚ) (9800807321292,9800807321296) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (2520417/33554432:ℚ) (165219892698,165219892706) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (423265/33554432:ℚ) (9770982273,9770982276) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (31034015/33554432:ℚ) (8835901567018,8835901567028) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw3,pw105,![pw143,pw144,pw145,pw146]⟩

private def gap16Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw122.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw122 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011010101011 : Fin 3 → ℚ := ![(-175353/262144:ℚ), (198543/524288:ℚ), (-15702461/16777216:ℚ)]

private def mixed_011010101011 : ℚ := (23421/8192:ℚ)

private def form_011010101011 : CornerBilinear := cornerBilinearOf 2 shift_011010101011 mixed_011010101011

private theorem check_011010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010101011) (cross:=mixed_011010101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010101011) (ps:=profiles) box_011010101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt26 pt28 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw106,pw122,pw61] (by decide +kernel) (gx:=gap14Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_01101010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010101 :=
  adaptiveCornerCheck_split box_01101010101 true check_011010101010 check_011010101011

private theorem check_0110101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101010 :=
  adaptiveCornerCheck_split box_0110101010 false check_01101010100 check_01101010101

private def box_0110101011 : RayRectangle := box_011010101.half true true

private def box_01101010110 : RayRectangle := box_0110101011.half false false

private def pw147 := cornerPower qLo qHi (8136813/8388608:ℚ) (9528447065603,9528447065609) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (1300371/8388608:ℚ) (520928957968,520928957982) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (10349/8388608:ℚ) (245286997,245287000) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (7350381/8388608:ℚ) (8110633431792,8110633431806) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw120,pw43,![pw147,pw148,pw149,pw150]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw121.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw121 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01101010110 : Fin 3 → ℚ := ![(-388645/524288:ℚ), (216043/262144:ℚ), (-16288179/16777216:ℚ)]

private def mixed_01101010110 : ℚ := (12991/32768:ℚ)

private def form_01101010110 : CornerBilinear := cornerBilinearOf 2 shift_01101010110 mixed_01101010110

private theorem check_01101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101010110) (cross:=mixed_01101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101010110) (ps:=profiles) box_01101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt23 pt26 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw47,pw122,pw77] (by decide +kernel) (gx:=gap12Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_01101010111 : RayRectangle := box_0110101011.half false true

private def box_011010101110 : RayRectangle := box_01101010111.half false false

private def pw151 := cornerPower qLo qHi (16376531/16777216:ℚ) (9624121310133,9624121310139) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (1449261/16777216:ℚ) (206194092118,206194092127) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (138541/16777216:ℚ) (4992277469,4992277472) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (15590099/16777216:ℚ) (8901959700069,8901959700079) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw134,pw105,![pw151,pw152,pw153,pw154]⟩

private def pw155 := cornerPower qLo qHi (33031303/33554432:ℚ) (9754026282093,9754026282098) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (4717433/33554432:ℚ) (446212746273,446212746285) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (1159/33554432:ℚ) (848057,848060) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (29361287/33554432:ℚ) (8093047895682,8093047895697) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw134,pw43,![pw155,pw156,pw157,pw158]⟩

private def pw159 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def pw160 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap18Cap : ℚ := cornerBlendUpper qHi (-1/32:ℚ) (-1/64:ℚ) pw160.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw160 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011010101110 : Fin 3 → ℚ := ![(-60215/262144:ℚ), (689489/1048576:ℚ), (-4004991/4194304:ℚ)]

private def mixed_011010101110 : ℚ := (-40423/8192:ℚ)

private def form_011010101110 : CornerBilinear := cornerBilinearOf 2 shift_011010101110 mixed_011010101110

private theorem check_011010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010101110) (cross:=mixed_011010101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010101110) (ps:=profiles) box_011010101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt30 pt31 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw135,pw122,pw77] (by decide +kernel) (gx:=gap18Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_011010101111 : RayRectangle := box_01101010111.half false true

private def box_0110101011110 : RayRectangle := box_011010101111.half true false

private def pw161 := cornerPower qLo qHi (3/32:ℚ) (234754012125,234754012134) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (32948301/33554432:ℚ) (9715207102849,9715207102854) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (3751859/33554432:ℚ) (310386496399,310386496409) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (81843/33554432:ℚ) (722537079,722537082) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (30326861/33554432:ℚ) (8518921064329,8518921064341) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw134,pw161,![pw162,pw163,pw164,pw165]⟩

private def pw166 := cornerPower qLo qHi (33374441/33554432:ℚ) (9915113724854,9915113724858) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (3325719/33554432:ℚ) (256396838176,256396838186) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (179991/33554432:ℚ) (2519672323,2519672326) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (30228713/33554432:ℚ) (8475264846216,8475264846229) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw3,pw161,![pw166,pw167,pw168,pw169]⟩

private def gap19Cap : ℚ := 4*(pw159.cert.values.hi)

private theorem gap19 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((0:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_uniform pw159 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap20Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (3/32:ℚ) pw121.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((3/32:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw121 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110101011110 : Fin 3 → ℚ := ![(-19891/262144:ℚ), (140507/262144:ℚ), (-15867403/16777216:ℚ)]

private def mixed_0110101011110 : ℚ := (-48035/8192:ℚ)

private def form_0110101011110 : CornerBilinear := cornerBilinearOf 2 shift_0110101011110 mixed_0110101011110

private theorem check_0110101011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101011110) (cross:=mixed_0110101011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101011110) (ps:=profiles) box_0110101011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt33 pt29 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw106,pw122,pw77] (by decide +kernel) (gx:=gap19Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_0110101011111 : RayRectangle := box_011010101111.half true true

private theorem check_0110101011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101011111 :=
  adaptiveCornerCheck_omitted (r:=box_0110101011111) (main:=2) ![⟨(4572473707,4572473710),
    (877914951986,877914952028),
    (0,0)⟩,⟨(299723761657,299723761667),
    (2504042796019,2504042796085),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8438786884725,8438786884738),
    (9248618931175,9248618931191),
    (9535302314482,9535302314493)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_011010101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101111 :=
  adaptiveCornerCheck_split box_011010101111 true check_0110101011110 check_0110101011111

private theorem check_01101010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010111 :=
  adaptiveCornerCheck_split box_01101010111 false check_011010101110 check_011010101111

private theorem check_0110101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101011 :=
  adaptiveCornerCheck_split box_0110101011 false check_01101010110 check_01101010111

private theorem check_011010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101 :=
  adaptiveCornerCheck_split box_011010101 true check_0110101010 check_0110101011

private theorem check_01101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010 :=
  adaptiveCornerCheck_split box_01101010 false check_011010100 check_011010101

private def box_01101011 : RayRectangle := box_0110101.half true true

private def box_011010110 : RayRectangle := box_01101011.half false false

private def pw170 := cornerPower qLo qHi (32531895/33554432:ℚ) (9521322256498,9521322256505) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (9411145/33554432:ℚ) (1333307837755,1333307837776) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (1074615/33554432:ℚ) (42783696844,42783696848) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (26240439/33554432:ℚ) (6772665303339,6772665303359) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw105,pw15,![pw170,pw171,pw172,pw173]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw106.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw106 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw174 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def shift_011010110 : Fin 3 → ℚ := ![(-358481/524288:ℚ), (1372865/2097152:ℚ), (-15777029/16777216:ℚ)]

private def mixed_011010110 : ℚ := (147307/131072:ℚ)

private def form_011010110 : CornerBilinear := cornerBilinearOf 2 shift_011010110 mixed_011010110

private theorem check_011010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010110) (cross:=mixed_011010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010110) (ps:=profiles) box_011010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt20 pt23 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw57,pw121,pw174] (by decide +kernel) (gx:=gap10Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_011010111 : RayRectangle := box_01101011.half false true

private theorem check_011010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010111 :=
  adaptiveCornerCheck_omitted (r:=box_011010111) (main:=2) ![⟨(41152263373,41152263377),
    (1975308641971,1975308642033),
    (0,0)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101011 :=
  adaptiveCornerCheck_split box_01101011 false check_011010110 check_011010111

private theorem check_0110101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101 :=
  adaptiveCornerCheck_split box_0110101 true check_01101010 check_01101011

private theorem check_011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010 :=
  adaptiveCornerCheck_split box_011010 false check_0110100 check_0110101

private def box_011011 : RayRectangle := box_01101.half true true

private def box_0110110 : RayRectangle := box_011011.half false false

private def box_01101100 : RayRectangle := box_0110110.half true false

private def pw175 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (7371323/8388608:ℚ) (8147289314144,8147289314158) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (4163013/8388608:ℚ) (3294004811845,3294004811872) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (1079867/8388608:ℚ) (388040246484,388040246496) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (6322747/8388608:ℚ) (6388395749128,6388395749151) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw15,pw175,![pw176,pw177,pw178,pw179]⟩

private def pw180 := cornerPower qLo qHi (8047857/8388608:ℚ) (9363870117517,9363870117524) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (3486479/8388608:ℚ) (2486848259957,2486848259984) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (707825/8388608:ℚ) (198666353842,198666353850) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (5950705/8388608:ℚ) (5802939563092,5802939563116) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw43,pw175,![pw180,pw181,pw182,pw183]⟩

private def gap22Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw44.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01101100 : Fin 3 → ℚ := ![(-434803/1048576:ℚ), (1053569/2097152:ℚ), (-14989599/16777216:ℚ)]

private def mixed_01101100 : ℚ := (43437/131072:ℚ)

private def form_01101100 : CornerBilinear := cornerBilinearOf 2 shift_01101100 mixed_01101100

private theorem check_01101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101100) (cross:=mixed_01101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101100) (ps:=profiles) box_01101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt36 pt20 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw61,pw16,pw135,pw88] (by decide +kernel) (gx:=gap9Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private def box_01101101 : RayRectangle := box_0110110.half true true

private theorem check_01101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101101 :=
  adaptiveCornerCheck_omitted (r:=box_01101101) (main:=2) ![⟨(704262036380,704262036395),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (7596218781107,7596218781148),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110110 :=
  adaptiveCornerCheck_split box_0110110 true check_01101100 check_01101101

private def box_0110111 : RayRectangle := box_011011.half false true

private theorem check_0110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110111 :=
  adaptiveCornerCheck_omitted (r:=box_0110111) (main:=2) ![⟨(123456790122,123456790128),
    (2962962962958,2962962963027),
    (0,0)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (6666666666663,6666666666715),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011011 :=
  adaptiveCornerCheck_split box_011011 false check_0110110 check_0110111

private theorem check_01101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101 :=
  adaptiveCornerCheck_split box_01101 true check_011010 check_011011

private theorem check_0110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_split box_0110 false check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half true true

private def box_01110 : RayRectangle := box_0111.half false false

private def box_011100 : RayRectangle := box_01110.half true false

private def box_0111000 : RayRectangle := box_011100.half false false

private def pw184 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (28316417/33554432:ℚ) (7641346446674,7641346446691) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (30403839/33554432:ℚ) (8553218759428,8553218759440) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (11539201/33554432:ℚ) (1841841909699,1841841909723) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (19927809/33554432:ℚ) (4378630495939,4378630495967) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw7,pw184,![pw185,pw186,pw187,pw188]⟩

private def pw189 := cornerPower qLo qHi (14083957/16777216:ℚ) (7577927554365,7577927554382) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (11081867/16777216:ℚ) (5182475034289,5182475034315) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (3598197/16777216:ℚ) (871442353691,871442353708) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (11986805/16777216:ℚ) (5869071405924,5869071405948) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw175,pw7,![pw189,pw190,pw191,pw192]⟩

private def pw193 := cornerPower qLo qHi (15387125/16777216:ℚ) (8718965962830,8718965962841) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (13973003/16777216:ℚ) (7483524777256,7483524777274) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (4901365/16777216:ℚ) (1422301019464,1422301019486) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (9095669/16777216:ℚ) (3789499480472,3789499480500) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw175,pw184,![pw193,pw194,pw195,pw196]⟩

private def pw197 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def gap23Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-3/8:ℚ) pw197.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw197 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap24Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw16.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0111000 : Fin 3 → ℚ := ![(-7473/32768:ℚ), (1705559/4194304:ℚ), (-6952149/8388608:ℚ)]

private def mixed_0111000 : ℚ := (39197/524288:ℚ)

private def form_0111000 : CornerBilinear := cornerBilinearOf 2 shift_0111000 mixed_0111000

private theorem check_0111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111000) (cross:=mixed_0111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111000) (ps:=profiles) box_0111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt38 pt39 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw77,pw174,pw197,pw45] (by decide +kernel) (gx:=gap23Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_0111001 : RayRectangle := box_011100.half false true

private theorem check_0111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0111001 :=
  adaptiveCornerCheck_omitted (r:=box_0111001) (main:=2) ![⟨(1582545579396,1582545579418),
    (5634096291049,5634096291111),
    (4444444444440,4444444444509)⟩,⟨(4747636738191,4747636738218),
    (6666666666663,6666666666715),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (6666666666663,6666666666715),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011100 :=
  adaptiveCornerCheck_split box_011100 false check_0111000 check_0111001

private def box_011101 : RayRectangle := box_01110.half true true

private theorem check_011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011101 :=
  adaptiveCornerCheck_omitted (r:=box_011101) (main:=2) ![⟨(2112786109142,2112786109167),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3333333333331,3333333333358),
    (4444444444440,4444444444509),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01110 :=
  adaptiveCornerCheck_split box_01110 true check_011100 check_011101

private def box_01111 : RayRectangle := box_0111.half false true

private theorem check_01111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01111 :=
  adaptiveCornerCheck_omitted (r:=box_01111) (main:=2) ![⟨(370370370368,370370370380),
    (4444444444440,4444444444509),
    (0,0)⟩,⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (0,0),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_split box_0111 false check_01110 check_01111

private theorem check_011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 true check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 false check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 true check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def box_10 : RayRectangle := box_1.half true false

private def box_100 : RayRectangle := box_10.half false false

private def box_1000 : RayRectangle := box_100.half true false

private def box_10000 : RayRectangle := box_1000.half false false

private def pw198 := cornerPower qLo qHi (19244095/33554432:ℚ) (4142924331440,4142924331468) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (22698945/33554432:ℚ) (5382224119167,5382224119193) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (44409919/33554432:ℚ) (15593285373168,15593285373217) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw198,pw198,pw199,pw200]⟩

private def pw201 := cornerPower qLo qHi (26441943/33554432:ℚ) (6855281364005,6855281364026) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (9664727/33554432:ℚ) (1390695963687,1390695963709) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (15501097/33554432:ℚ) (2940515387482,2940515387509) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (34830551/33554432:ℚ) (10609452199846,10609452199853) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw201,pw202,pw203,pw204]⟩

private def pw205 := cornerPower (2-qHi) (2-qLo) (32/47:ℚ) (8525313722457,8525313722495) (by decide +kernel)

private def shift_10000 : Fin 3 → ℚ := ![(494663/4194304:ℚ), (133787/1048576:ℚ), (-6581467/8388608:ℚ)]

private def mixed_10000 : ℚ := (7529/131072:ℚ)

private def form_10000 : CornerBilinear := cornerBilinearOf 2 shift_10000 mixed_10000

private theorem check_10000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10000) (cross:=mixed_10000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10000) (ps:=profiles) box_10000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt6 pt41 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw56,pw89,pw31,pw205] (by decide +kernel) (gx:=gap7Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_10001 : RayRectangle := box_1000.half false true

private def pw206 := cornerPower qLo qHi (23196951/33554432:ℚ) (5570580034345,5570580034370) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (27134697/33554432:ℚ) (7142117121030,7142117121049) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (39974167/33554432:ℚ) (13197873318084,13197873318111) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw206,pw206,pw207,pw208]⟩

private def pw209 := cornerPower qLo qHi (1921633/2097152:ℚ) (8706341102147,8706341102158) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (873057/2097152:ℚ) (2493350797802,2493350797829) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (1224095/2097152:ℚ) (4260026824243,4260026824271) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw209,pw210,pw211,pw209]⟩

private def shift_10001 : Fin 3 → ℚ := ![(-230605/2097152:ℚ), (1542089/8388608:ℚ), (-12207061/16777216:ℚ)]

private def mixed_10001 : ℚ := (-351329/2097152:ℚ)

private def form_10001 : CornerBilinear := cornerBilinearOf 2 shift_10001 mixed_10001

private theorem check_10001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10001) (cross:=mixed_10001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10001) (ps:=profiles) box_10001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt42 pt43 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw77,pw18,pw56,pw58] (by decide +kernel) (gx:=gap8Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private theorem check_1000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1000 :=
  adaptiveCornerCheck_split box_1000 false check_10000 check_10001

private def box_1001 : RayRectangle := box_100.half true true

private def box_10010 : RayRectangle := box_1001.half false false

private def box_100100 : RayRectangle := box_10010.half true false

private def pw212 := cornerPower qLo qHi (7677471/8388608:ℚ) (8690079977692,8690079977704) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (1386015/8388608:ℚ) (576345622962,576345622976) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (2808289/8388608:ℚ) (1765019796060,1765019796083) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw212,pw213,pw214,pw212]⟩

private def pw215 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private def shift_100100 : Fin 3 → ℚ := ![(325049/4194304:ℚ), (-24531/2097152:ℚ), (-7165677/8388608:ℚ)]

private def mixed_100100 : ℚ := (-24575/1048576:ℚ)

private def form_100100 : CornerBilinear := cornerBilinearOf 2 shift_100100 mixed_100100

private theorem check_100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100100) (cross:=mixed_100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100100) (ps:=profiles) box_100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt10 pt42 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw77,pw19,pw32,pw215] (by decide +kernel) (gx:=gap7Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_100101 : RayRectangle := box_10010.half true true

private def box_1001010 : RayRectangle := box_100101.half false false

private def box_10010100 : RayRectangle := box_1001010.half true false

private def pw216 := cornerPower qLo qHi (14743457/16777216:ℚ) (8147999684017,8147999684031) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (63393/16777216:ℚ) (1445923384,1445923387) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (2033759/16777216:ℚ) (352783299901,352783299912) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (16840609/16777216:ℚ) (10059954231923,10059954231927) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw3,pw43,![pw216,pw217,pw218,pw219]⟩

private def pw220 := cornerPower qLo qHi (14291069/16777216:ℚ) (7755309813835,7755309813851) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (1708157/16777216:ℚ) (267554777802,267554777812) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (4583299/16777216:ℚ) (1278814431816,1278814431836) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (16388221/16777216:ℚ) (9635012199179,9635012199184) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw43,pw15,![pw220,pw221,pw222,pw223]⟩

private def pw224 := cornerPower qLo qHi (31075997/33554432:ℚ) (8854854079289,8854854079299) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (1715869/33554432:ℚ) (89823957677,89823957683) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (6672739/33554432:ℚ) (773098417512,773098417529) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw43,pw43,![pw224,pw225,pw226,pw224]⟩

private def pw227 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def shift_10010100 : Fin 3 → ℚ := ![(39745/131072:ℚ), (-262279/1048576:ℚ), (-958213/1048576:ℚ)]

private def mixed_10010100 : ℚ := (127851/262144:ℚ)

private def form_10010100 : CornerBilinear := cornerBilinearOf 2 shift_10010100 mixed_10010100

private theorem check_10010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010100) (cross:=mixed_10010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010100) (ps:=profiles) box_10010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt46 pt47 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw77,pw106,pw96,pw227] (by decide +kernel) (gx:=gap11Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_10010101 : RayRectangle := box_1001010.half true true

private def box_100101010 : RayRectangle := box_10010101.half false false

private def box_1001010100 : RayRectangle := box_100101010.half true false

private def pw228 := cornerPower qLo qHi (31138911/33554432:ℚ) (8883284261301,8883284261311) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (318369/33554432:ℚ) (6221678301,6221678304) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (2415521/33554432:ℚ) (154454803555,154454803562) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (33236063/33554432:ℚ) (9850034487962,9850034487966) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw3,pw105,![pw228,pw229,pw230,pw231]⟩

private def pw232 := cornerPower qLo qHi (30097963/33554432:ℚ) (8417235962957,8417235962969) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (737835/33554432:ℚ) (23575667789,23575667793) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (5553621/33554432:ℚ) (577921768574,577921768588) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (32195115/33554432:ℚ) (9365570011418,9365570011426) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw105,pw43,![pw232,pw233,pw234,pw235]⟩

private def pw236 := cornerPower qLo qHi (15823363/16777216:ℚ) (9113989047302,9113989047311) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (94723/16777216:ℚ) (2732657184,2732657187) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (2002429/16777216:ℚ) (344208529555,344208529565) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw105,pw105,![pw236,pw237,pw238,pw236]⟩

private def shift_1001010100 : Fin 3 → ℚ := ![(643995/1048576:ℚ), (-603421/1048576:ℚ), (-4003423/4194304:ℚ)]

private def mixed_1001010100 : ℚ := (51617/32768:ℚ)

private def form_1001010100 : CornerBilinear := cornerBilinearOf 2 shift_1001010100 mixed_1001010100

private theorem check_1001010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010100) (cross:=mixed_1001010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010100) (ps:=profiles) box_1001010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt49 pt50 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw61,pw122,pw47,pw70] (by decide +kernel) (gx:=gap13Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_1001010101 : RayRectangle := box_100101010.half true true

private def box_10010101010 : RayRectangle := box_1001010101.half false false

private def pw239 := cornerPower qLo qHi (31415119/33554432:ℚ) (9008497217221,9008497217230) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (42161/33554432:ℚ) (252510232,252510235) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (3187889/33554432:ℚ) (239760322069,239760322078) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (32463695/33554432:ℚ) (9489704953722,9489704953729) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw120,pw105,![pw239,pw240,pw241,pw242]⟩

private def pw243 := cornerPower qLo qHi (16433993/16777216:ℚ) (9677699021753,9677699021758) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (343223/16777216:ℚ) (21026688150,21026688154) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (867511/16777216:ℚ) (91418284088,91418284094) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (15909705/16777216:ℚ) (9192937359271,9192937359280) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw120,pw3,![pw243,pw244,pw245,pw246]⟩

private def gap25Cap : ℚ := 4*(pw120.cert.values.hi)

private theorem gap25 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_uniform pw120 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101010 : Fin 3 → ℚ := ![(-106733/524288:ℚ), (-24739/524288:ℚ), (-15459749/16777216:ℚ)]

private def mixed_10010101010 : ℚ := (-354813/32768:ℚ)

private def form_10010101010 : CornerBilinear := cornerBilinearOf 2 shift_10010101010 mixed_10010101010

private theorem check_10010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101010) (cross:=mixed_10010101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101010) (ps:=profiles) box_10010101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt11 pt52 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw121,pw106,pw80] (by decide +kernel) (gx:=gap15Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private def box_10010101011 : RayRectangle := box_1001010101.half false true

private def pw247 := cornerPower qLo qHi (33306193/33554432:ℚ) (9882996891585,9882996891589) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (248239/33554432:ℚ) (4194066371,4194066374) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (2345391/33554432:ℚ) (147407958511,147407958518) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (31209041/33554432:ℚ) (8915014903615,8915014903624) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw105,pw3,![pw247,pw248,pw249,pw250]⟩

private def shift_10010101011 : Fin 3 → ℚ := ![(86081/524288:ℚ), (-197691/1048576:ℚ), (-15652563/16777216:ℚ)]

private def mixed_10010101011 : ℚ := (-25825/4096:ℚ)

private def form_10010101011 : CornerBilinear := cornerBilinearOf 2 shift_10010101011 mixed_10010101011

private theorem check_10010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101011) (cross:=mixed_10010101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101011) (ps:=profiles) box_10010101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt52 pt53 pt51 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw122,pw106,pw61] (by decide +kernel) (gx:=gap16Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private theorem check_1001010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010101 :=
  adaptiveCornerCheck_split box_1001010101 false check_10010101010 check_10010101011

private theorem check_100101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010 :=
  adaptiveCornerCheck_split box_100101010 true check_1001010100 check_1001010101

private def box_100101011 : RayRectangle := box_10010101.half false true

private def box_1001010110 : RayRectangle := box_100101011.half true false

private def pw251 := cornerPower qLo qHi (32293341/33554432:ℚ) (9410899089927,9410899089933) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (836061/33554432:ℚ) (28740460818,28740460822) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (5455395/33554432:ℚ) (561804915822,561804915836) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (30196189/33554432:ℚ) (8460816442928,8460816442940) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw43,pw105,![pw251,pw252,pw253,pw254]⟩

private def shift_1001010110 : Fin 3 → ℚ := ![(183345/262144:ℚ), (-415803/524288:ℚ), (-16103077/16777216:ℚ)]

private def mixed_1001010110 : ℚ := (331419/65536:ℚ)

private def form_1001010110 : CornerBilinear := cornerBilinearOf 2 shift_1001010110 mixed_1001010110

private theorem check_1001010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010110) (cross:=mixed_1001010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010110) (ps:=profiles) box_1001010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt51 pt48 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw61,pw121,pw62,pw61] (by decide +kernel) (gx:=gap17Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_1001010111 : RayRectangle := box_100101011.half true true

private def box_10010101110 : RayRectangle := box_1001010111.half true false

private def pw255 := cornerPower qLo qHi (32503961/33554432:ℚ) (9508367450133,9508367450139) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (1895/33554432:ℚ) (1848655,1848658) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (3147623/33554432:ℚ) (234978191972,234978191981) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (31455385/33554432:ℚ) (9026804920766,9026804920775) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw105,pw120,![pw255,pw256,pw257,pw258]⟩

private def pw259 := cornerPower qLo qHi (32957125/33554432:ℚ) (9719331282215,9719331282220) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (451269/33554432:ℚ) (10815257479,10815257483) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (4791611/33554432:ℚ) (457384434340,457384434353) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (29811397/33554432:ℚ) (8290568998908,8290568998921) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw43,pw120,![pw259,pw260,pw261,pw262]⟩

private def shift_10010101110 : Fin 3 → ℚ := ![(788863/1048576:ℚ), (-263199/262144:ℚ), (-16324267/16777216:ℚ)]

private def mixed_10010101110 : ℚ := (193451/32768:ℚ)

private def form_10010101110 : CornerBilinear := cornerBilinearOf 2 shift_10010101110 mixed_10010101110

private theorem check_10010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101110) (cross:=mixed_10010101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101110) (ps:=profiles) box_10010101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt51 pt56 pt55 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw122,pw47,pw61] (by decide +kernel) (gx:=gap17Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_10010101111 : RayRectangle := box_1001010111.half true true

private def box_100101011110 : RayRectangle := box_10010101111.half true false

private def pw263 := cornerPower qLo qHi (32939167/33554432:ℚ) (9710938715534,9710938715539) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (90977/33554432:ℚ) (854455165,854455168) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (2712417/33554432:ℚ) (185608290648,185608290656) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (31366303/33554432:ℚ) (8986320495196,8986320495205) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw105,pw134,![pw263,pw264,pw265,pw266]⟩

private def pw267 := cornerPower qLo qHi (8327941/8388608:ℚ) (9885617107379,9885617107382) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (70405/8388608:ℚ) (5122487551,5122487555) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (1109243/8388608:ℚ) (404903724491,404903724503) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (7410437/8388608:ℚ) (8215915824956,8215915824970) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw43,pw134,![pw267,pw268,pw269,pw270]⟩

private def shift_100101011110 : Fin 3 → ℚ := ![(378273/524288:ℚ), (-253629/262144:ℚ), (-16305127/16777216:ℚ)]

private def mixed_100101011110 : ℚ := (80567/16384:ℚ)

private def form_100101011110 : CornerBilinear := cornerBilinearOf 2 shift_100101011110 mixed_100101011110

private theorem check_100101011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101011110) (cross:=mixed_100101011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101011110) (ps:=profiles) box_100101011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt56 pt58 pt57 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw122,pw135,pw77] (by decide +kernel) (gx:=gap17Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_100101011111 : RayRectangle := box_10010101111.half true true

private def box_1001010111110 : RayRectangle := box_100101011111.half false false

private def box_10010101111100 : RayRectangle := box_1001010111110.half true false

private def pw271 := cornerPower qLo qHi (8282259/8388608:ℚ) (9799808197298,9799808197302) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (40813/8388608:ℚ) (2158509142,2158509145) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (630637/8388608:ℚ) (165441354969,165441354976) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (7823507/8388608:ℚ) (8953523596348,8953523596358) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw105,pw159,![pw271,pw272,pw273,pw274]⟩

private def pw275 := cornerPower qLo qHi (16536515/16777216:ℚ) (9773563142523,9773563142527) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (21443/16777216:ℚ) (259426929,259426932) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (1813565/16777216:ℚ) (294191554154,294191554164) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (15225795/16777216:ℚ) (8574519859178,8574519859190) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw161,pw134,![pw275,pw276,pw277,pw278]⟩

private def pw279 := cornerPower qLo qHi (16649321/16777216:ℚ) (9879445829001,9879445829005) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (3177/16777216:ℚ) (12579280,12579283) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (1700759/16777216:ℚ) (265720490201,265720490211) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (15207529/16777216:ℚ) (8558221651821,8558221651833) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw161,pw159,![pw279,pw280,pw281,pw282]⟩

private def pw283 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def pw284 := cornerPower (2-qHi) (2-qLo) (128:ℚ) (74915409236218,74915409240096) (by decide +kernel)

private def gap26Cap : ℚ := cornerBlendUpper qHi (-1/64:ℚ) (-1/128:ℚ) pw284.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((-1/128:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw284 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101111100 : Fin 3 → ℚ := ![(318939/524288:ℚ), (12689/131072:ℚ), (-16130991/16777216:ℚ)]

private def mixed_10010101111100 : ℚ := (-35743/4096:ℚ)

private def form_10010101111100 : CornerBilinear := cornerBilinearOf 2 shift_10010101111100 mixed_10010101111100

private theorem check_10010101111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101111100) (cross:=mixed_10010101111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101111100) (ps:=profiles) box_10010101111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt58 pt60 pt61 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw122,pw106,pw77] (by decide +kernel) (gx:=gap20Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private def box_10010101111101 : RayRectangle := box_1001010111110.half true true

private def box_100101011111010 : RayRectangle := box_10010101111101.half false false

private def pw285 := cornerPower qLo qHi (5/64:ℚ) (175838397709,175838397717) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (33249221/33554432:ℚ) (9856215894872,9856215894876) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (43067/33554432:ℚ) (261164459,261164462) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (2926651/33554432:ℚ) (209374642049,209374642057) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (30889925/33554432:ℚ) (8770967113247,8770967113258) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw285,pw159,![pw286,pw287,pw288,pw289]⟩

private def pw290 := cornerPower qLo qHi (33452395/33554432:ℚ) (9951845134146,9951845134149) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (102037/33554432:ℚ) (1024853365,1024853368) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (2723477/33554432:ℚ) (186809261242,186809261250) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (30830955/33554432:ℚ) (8744443167881,8744443167892) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw285,pw3,![pw290,pw291,pw292,pw293]⟩

private def gap27Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (5/64:ℚ) pw121.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((5/64:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw121 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap28Cap : ℚ := 4*(pw283.cert.values.hi)

private theorem gap28 : MomentBlendGap criticalQ ((-1/128:ℚ):ℝ) ((0:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_uniform pw283 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_100101011111010 : Fin 3 → ℚ := ![(57971/131072:ℚ), (57983/131072:ℚ), (-15944169/16777216:ℚ)]

private def mixed_100101011111010 : ℚ := (-26017/2048:ℚ)

private def form_100101011111010 : CornerBilinear := cornerBilinearOf 2 shift_100101011111010 mixed_100101011111010

private theorem check_100101011111010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101011111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101011111010) (cross:=mixed_100101011111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101011111010) (ps:=profiles) box_100101011111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt60 pt54 pt63 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw122,pw108,pw77] (by decide +kernel) (gx:=gap27Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private def box_100101011111011 : RayRectangle := box_10010101111101.half false true

private theorem check_100101011111011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101011111011 :=
  adaptiveCornerCheck_omitted (r:=box_100101011111011) (main:=2) ![⟨(204512365231,204512365239),
    (2250731490695,2250731490759),
    (2504042796019,2504042796085)⟩,⟨(1524157901,1524157904),
    (585276634656,585276634690),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8731394494868,8731394494879),
    (9440428223900,9440428223913),
    (9582488958570,9582488958580)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10010101111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101111101 :=
  adaptiveCornerCheck_split box_10010101111101 false check_100101011111010 check_100101011111011

private theorem check_1001010111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010111110 :=
  adaptiveCornerCheck_split box_1001010111110 true check_10010101111100 check_10010101111101

private def box_1001010111111 : RayRectangle := box_100101011111.half false true

private theorem check_1001010111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010111111 :=
  adaptiveCornerCheck_omitted (r:=box_1001010111111) (main:=2) ![⟨(299723761657,299723761667),
    (2504042796019,2504042796085),
    (2962962962958,2962962963027)⟩,⟨(4572473707,4572473710),
    (877914951986,877914952028),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8438786884725,8438786884738),
    (9248618931175,9248618931191),
    (9535302314482,9535302314493)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_100101011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101011111 :=
  adaptiveCornerCheck_split box_100101011111 false check_1001010111110 check_1001010111111

private theorem check_10010101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101111 :=
  adaptiveCornerCheck_split box_10010101111 true check_100101011110 check_100101011111

private theorem check_1001010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010111 :=
  adaptiveCornerCheck_split box_1001010111 true check_10010101110 check_10010101111

private theorem check_100101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101011 :=
  adaptiveCornerCheck_split box_100101011 true check_1001010110 check_1001010111

private theorem check_10010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101 :=
  adaptiveCornerCheck_split box_10010101 false check_100101010 check_100101011

private theorem check_1001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010 :=
  adaptiveCornerCheck_split box_1001010 true check_10010100 check_10010101

private def box_1001011 : RayRectangle := box_100101.half false true

private def box_10010110 : RayRectangle := box_1001011.half true false

private def pw294 := cornerPower qLo qHi (32790803/33554432:ℚ) (9641704104429,9641704104435) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (3430675/33554432:ℚ) (269339587540,269339587549) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (9152237/33554432:ℚ) (1275640453720,1275640453741) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (28596499/33554432:ℚ) (7761486733130,7761486733146) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw15,pw43,![pw294,pw295,pw296,pw297]⟩

private def shift_10010110 : Fin 3 → ℚ := ![(397643/1048576:ℚ), (-809647/2097152:ℚ), (-7745387/8388608:ℚ)]

private def mixed_10010110 : ℚ := (103235/65536:ℚ)

private def form_10010110 : CornerBilinear := cornerBilinearOf 2 shift_10010110 mixed_10010110

private theorem check_10010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010110) (cross:=mixed_10010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010110) (ps:=profiles) box_10010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt48 pt45 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw47,pw57,pw80] (by decide +kernel) (gx:=gap21Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_10010111 : RayRectangle := box_1001011.half true true

private def box_100101110 : RayRectangle := box_10010111.half true false

private def box_1001011100 : RayRectangle := box_100101110.half false false

private def pw298 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (15958665/16777216:ℚ) (9237816354894,9237816354902) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (1278601/16777216:ℚ) (169058077750,169058077758) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (3964279/16777216:ℚ) (1016091307736,1016091307754) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (14910089/16777216:ℚ) (8294439813686,8294439813699) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw298,pw43,![pw299,pw300,pw301,pw302]⟩

private def pw303 := cornerPower qLo qHi (16531783/16777216:ℚ) (9769130769425,9769130769430) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (803143/16777216:ℚ) (80903101992,80903101997) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (3391161/16777216:ℚ) (793317859881,793317859898) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (14434631/16777216:ℚ) (7879151060003,7879151060019) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw298,pw105,![pw303,pw304,pw305,pw306]⟩

private def gap29Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (3/16:ℚ) pw106.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw106 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001011100 : Fin 3 → ℚ := ![(349459/1048576:ℚ), (-38873/131072:ℚ), (-15335235/16777216:ℚ)]

private def mixed_1001011100 : ℚ := (17777/16384:ℚ)

private def form_1001011100 : CornerBilinear := cornerBilinearOf 2 shift_1001011100 mixed_1001011100

private theorem check_1001011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001011100) (cross:=mixed_1001011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001011100) (ps:=profiles) box_1001011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt55 pt66 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw108,pw44,pw77] (by decide +kernel) (gx:=gap29Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_1001011101 : RayRectangle := box_100101110.half false true

private def box_10010111010 : RayRectangle := box_1001011101.half true false

private def pw307 := cornerPower qLo qHi (32481561/33554432:ℚ) (9497983822067,9497983822073) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (2072857/33554432:ℚ) (121197642754,121197642761) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (7364327/33554432:ℚ) (903893006964,903893006981) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (29335833/33554432:ℚ) (8081930529586,8081930529600) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw298,pw161,![pw307,pw308,pw309,pw310]⟩

private def pw311 := cornerPower qLo qHi (33335073/33554432:ℚ) (9896582839963,9896582839967) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (2926369/33554432:ℚ) (209342667163,209342667171) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (8607967/33554432:ℚ) (1157513377110,1157513377130) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (28092193/33554432:ℚ) (7545665696725,7545665696743) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw15,pw161,![pw311,pw312,pw313,pw314]⟩

private def gap30Cap : ℚ := cornerBlendUpper qHi (3/16:ℚ) (1/4:ℚ) pw47.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((3/16:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw47 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap31Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-3/32:ℚ) pw108.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-3/32:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw108 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010111010 : Fin 3 → ℚ := ![(254947/1048576:ℚ), (-49913/262144:ℚ), (-15016151/16777216:ℚ)]

private def mixed_10010111010 : ℚ := (19961/32768:ℚ)

private def form_10010111010 : CornerBilinear := cornerBilinearOf 2 shift_10010111010 mixed_10010111010

private theorem check_10010111010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010111010) (cross:=mixed_10010111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010111010) (ps:=profiles) box_10010111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt66 pt68 pt65 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw106,pw96,pw174] (by decide +kernel) (gx:=gap30Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private def box_10010111011 : RayRectangle := box_1001011101.half true true

private theorem check_10010111011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010111011 :=
  adaptiveCornerCheck_omitted (r:=box_10010111011) (main:=2) ![⟨(899171284973,899171284991),
    (3756064194031,3756064194101),
    (4444444444440,4444444444509)⟩,⟨(175838397709,175838397717),
    (2504042796019,2504042796085),
    (1975308641971,1975308642033)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7864698390614,7864698390629),
    (8856253776909,8856253776931),
    (9440428223900,9440428223913)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1001011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011101 :=
  adaptiveCornerCheck_split box_1001011101 true check_10010111010 check_10010111011

private theorem check_100101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101110 :=
  adaptiveCornerCheck_split box_100101110 false check_1001011100 check_1001011101

private def box_100101111 : RayRectangle := box_10010111.half true true

private def box_1001011110 : RayRectangle := box_100101111.half true false

private def box_10010111100 : RayRectangle := box_1001011110.half false false

private def box_100101111000 : RayRectangle := box_10010111100.half false false

private def pw315 := cornerPower qLo qHi (5/32:ℚ) (527515193131,527515193144) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (32668807/33554432:ℚ) (9584911308686,9584911308692) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (1211527/33554432:ℚ) (51739648090,51739648094) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (6128505/33554432:ℚ) (675571102752,675571102767) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (29523079/33554432:ℚ) (8163844415278,8163844415293) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw315,pw105,![pw316,pw317,pw318,pw319]⟩

private def pw320 := cornerPower qLo qHi (2081105/2097152:ℚ) (9878993456230,9878993456234) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (49489/2097152:ℚ) (26367798143,26367798147) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (343727/2097152:ℚ) (569042466772,569042466786) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (1818961/2097152:ℚ) (7980663166445,7980663166460) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw315,pw120,![pw320,pw321,pw322,pw323]⟩

private def gap32Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (5/32:ℚ) pw106.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((5/32:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw106 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101111000 : Fin 3 → ℚ := ![(54661/131072:ℚ), (-69785/131072:ℚ), (-15621117/16777216:ℚ)]

private def mixed_100101111000 : ℚ := (34911/16384:ℚ)

private def form_100101111000 : CornerBilinear := cornerBilinearOf 2 shift_100101111000 mixed_100101111000

private theorem check_100101111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101111000) (cross:=mixed_100101111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101111000) (ps:=profiles) box_100101111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt55 pt57 pt70 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw121,pw47,pw174] (by decide +kernel) (gx:=gap32Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_100101111001 : RayRectangle := box_10010111100.half false true

private theorem check_100101111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101111001 :=
  adaptiveCornerCheck_omitted (r:=box_100101111001) (main:=2) ![⟨(613537095697,613537095711),
    (3376097236044,3376097236114),
    (3756064194031,3756064194101)⟩,⟨(78251337374,78251337380),
    (1975308641971,1975308642033),
    (1316872427980,1316872428031)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (9053944576526,9053944576545),
    (9440428223900,9440428223913)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10010111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010111100 :=
  adaptiveCornerCheck_split box_10010111100 false check_100101111000 check_100101111001

private def box_10010111101 : RayRectangle := box_1001011110.half false true

private theorem check_10010111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010111101 :=
  adaptiveCornerCheck_omitted (r:=box_10010111101) (main:=2) ![⟨(899171284973,899171284991),
    (3756064194031,3756064194101),
    (4444444444440,4444444444509)⟩,⟨(78251337374,78251337380),
    (1975308641971,1975308642033),
    (1316872427980,1316872428031)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7416262031325,7416262031343),
    (8655380965571,8655380965596),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1001011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011110 :=
  adaptiveCornerCheck_split box_1001011110 false check_10010111100 check_10010111101

private def box_1001011111 : RayRectangle := box_100101111.half true true

private theorem check_1001011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011111 :=
  adaptiveCornerCheck_omitted (r:=box_1001011111) (main:=2) ![⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(13717421123,13717421127),
    (1316872427980,1316872428031),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7416262031325,7416262031343),
    (8451144436577,8451144436606),
    (9440428223900,9440428223913)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_100101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101111 :=
  adaptiveCornerCheck_split box_100101111 true check_1001011110 check_1001011111

private theorem check_10010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010111 :=
  adaptiveCornerCheck_split box_10010111 true check_100101110 check_100101111

private theorem check_1001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011 :=
  adaptiveCornerCheck_split box_1001011 true check_10010110 check_10010111

private theorem check_100101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101 :=
  adaptiveCornerCheck_split box_100101 false check_1001010 check_1001011

private theorem check_10010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010 :=
  adaptiveCornerCheck_split box_10010 true check_100100 check_100101

private def box_10011 : RayRectangle := box_1001.half false true

private def box_100110 : RayRectangle := box_10011.half true false

private def box_1001100 : RayRectangle := box_100110.half false false

private def pw324 := cornerPower qLo qHi (28793671/33554432:ℚ) (7846477234653,7846477234669) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (12016455/33554432:ℚ) (1964032559111,1964032559136) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (17343673/33554432:ℚ) (3513466168156,3513466168184) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (32987975/33554432:ℚ) (9733755095639,9733755095644) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw175,pw7,![pw324,pw325,pw326,pw327]⟩

private def pw328 := cornerPower qLo qHi (16293213/16777216:ℚ) (9546630568190,9546630568196) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (3710301/16777216:ℚ) (914865037506,914865037523) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (6775459/16777216:ℚ) (2376137701472,2376137701498) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (14196061/16777216:ℚ) (7673751630466,7673751630483) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw175,pw15,![pw328,pw329,pw330,pw331]⟩

private def pw332 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def shift_1001100 : Fin 3 → ℚ := ![(173949/524288:ℚ), (-1024009/4194304:ℚ), (-15397897/16777216:ℚ)]

private def mixed_1001100 : ℚ := (237593/262144:ℚ)

private def form_1001100 : CornerBilinear := cornerBilinearOf 2 shift_1001100 mixed_1001100

private theorem check_1001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001100) (cross:=mixed_1001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001100) (ps:=profiles) box_1001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt45 pt72 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw197,pw332,pw227] (by decide +kernel) (gx:=gap22Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_1001101 : RayRectangle := box_100110.half false true

private def box_10011010 : RayRectangle := box_1001101.half true false

private def pw333 := cornerPower qLo qHi (30658497/33554432:ℚ) (8667044076685,8667044076696) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (9686977/33554432:ℚ) (1395773860240,1395773860262) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (15478847/33554432:ℚ) (2933828444375,2933828444402) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw175,pw175,![pw333,pw334,pw335,pw333]⟩

private def pw336 := cornerPower qLo qHi (32590471/33554432:ℚ) (9548508875594,9548508875600) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (11618951/33554432:ℚ) (1862058246223,1862058246247) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (17741177/33554432:ℚ) (3641949755964,3641949755992) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (28396167/33554432:ℚ) (7675484498537,7675484498554) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw7,pw175,![pw336,pw337,pw338,pw339]⟩

private def gap33Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw197.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw197 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10011010 : Fin 3 → ℚ := ![(226627/2097152:ℚ), (170877/2097152:ℚ), (-1733023/2097152:ℚ)]

private def mixed_10011010 : ℚ := (20483/262144:ℚ)

private def form_10011010 : CornerBilinear := cornerBilinearOf 2 shift_10011010 mixed_10011010

private theorem check_10011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011010) (cross:=mixed_10011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011010) (ps:=profiles) box_10011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt72 pt74 pt44 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw107,pw89,pw80] (by decide +kernel) (gx:=gap33Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private def box_10011011 : RayRectangle := box_1001101.half true true

private def box_100110110 : RayRectangle := box_10011011.half false false

private def box_1001101100 : RayRectangle := box_100110110.half true false

private def pw340 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (15806811/16777216:ℚ) (9098883159018,9098883159027) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (4272475/16777216:ℚ) (1144111356207,1144111356227) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (7261861/16777216:ℚ) (2652122464871,2652122464898) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (14758235/16777216:ℚ) (8160948009687,8160948009701) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw175,pw340,![pw341,pw342,pw343,pw344]⟩

private def pw345 := cornerPower qLo qHi (7/16:ℚ) (2697513854924,2697513854951) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (31623131/33554432:ℚ) (9103221322105,9103221322114) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (10651611/33554432:ℚ) (1622401561063,1622401561085) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (16611365/33554432:ℚ) (3281257443007,3281257443035) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (29525979/33554432:ℚ) (8165115464992,8165115465006) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw345,pw175,![pw346,pw347,pw348,pw349]⟩

private def pw350 := cornerPower qLo qHi (16285439/16777216:ℚ) (9539412079262,9539412079268) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (4751103/16777216:ℚ) (1353813087399,1353813087420) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (7831809/16777216:ℚ) (2989529067804,2989529067832) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (14188287/16777216:ℚ) (7667092249831,7667092249847) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw345,pw340,![pw350,pw351,pw352,pw353]⟩

private def gap34Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (7/16:ℚ) pw197.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((7/16:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw197 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap35Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-5/16:ℚ) pw19.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-5/16:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw19 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001101100 : Fin 3 → ℚ := ![(64105/524288:ℚ), (49183/1048576:ℚ), (-14089835/16777216:ℚ)]

private def mixed_1001101100 : ℚ := (3689/32768:ℚ)

private def form_1001101100 : CornerBilinear := cornerBilinearOf 2 shift_1001101100 mixed_1001101100

private theorem check_1001101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001101100) (cross:=mixed_1001101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001101100) (ps:=profiles) box_1001101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt74 pt76 pt77 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw57,pw16,pw77] (by decide +kernel) (gx:=gap34Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private def box_1001101101 : RayRectangle := box_100110110.half true true

private def box_10011011010 : RayRectangle := box_1001101101.half false false

private def pw354 := cornerPower qLo qHi (13/32:ℚ) (2398568731244,2398568731270) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (16045875/16777216:ℚ) (9317956682790,9317956682797) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (4511539/16777216:ℚ) (1247225636665,1247225636685) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (7547085/16777216:ℚ) (2819110326742,2819110326769) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (14473011/16777216:ℚ) (7912381430745,7912381430761) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw354,pw340,![pw355,pw356,pw357,pw358]⟩

private def pw359 := cornerPower qLo qHi (33059811/33554432:ℚ) (9767372357024,9767372357028) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (7893987/33554432:ℚ) (1009078128898,1009078128917) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (14126109/33554432:ℚ) (2537968677264,2537968677290) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (27816931/33554432:ℚ) (7428815607910,7428815607928) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw354,pw15,![pw359,pw360,pw361,pw362]⟩

private def gap36Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (13/32:ℚ) pw197.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((13/32:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw197 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap37Cap : ℚ := cornerBlendUpper qHi (-5/16:ℚ) (-1/4:ℚ) pw44.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((-5/16:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10011011010 : Fin 3 → ℚ := ![(69875/524288:ℚ), (2357/131072:ℚ), (-7123735/8388608:ℚ)]

private def mixed_10011011010 : ℚ := (4743/32768:ℚ)

private def form_10011011010 : CornerBilinear := cornerBilinearOf 2 shift_10011011010 mixed_10011011010

private theorem check_10011011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011011010) (cross:=mixed_10011011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011011010) (ps:=profiles) box_10011011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt76 pt73 pt79 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw96,pw32,pw174] (by decide +kernel) (gx:=gap36Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private def box_10011011011 : RayRectangle := box_1001101101.half false true

private theorem check_10011011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011011011 :=
  adaptiveCornerCheck_omitted (r:=box_10011011011) (main:=2) ![⟨(2546421912146,2546421912172),
    (5904169184603,5904169184663),
    (6165745954114,6165745954171)⟩,⟨(1339159542896,1339159542917),
    (5064145854069,5064145854135),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7864698390614,7864698390629),
    (8856253776909,8856253776931),
    (9440428223900,9440428223913)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1001101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001101101 :=
  adaptiveCornerCheck_split box_1001101101 false check_10011011010 check_10011011011

private theorem check_100110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110110 :=
  adaptiveCornerCheck_split box_100110110 true check_1001101100 check_1001101101

private def box_100110111 : RayRectangle := box_10011011.half false true

private def box_1001101110 : RayRectangle := box_100110111.half true false

private def box_10011011100 : RayRectangle := box_1001101110.half false false

private def pw363 := cornerPower qLo qHi (15/32:ℚ) (3009222285514,3009222285541) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (8026623/8388608:ℚ) (9324741857399,9324741857406) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (2783743/8388608:ℚ) (1740630768735,1740630768758) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (4294145/8388608:ℚ) (3459967273478,3459967273506) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (7240191/8388608:ℚ) (7918769335147,7918769335163) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw363,pw175,![pw364,pw365,pw366,pw367]⟩

private def pw368 := cornerPower qLo qHi (33050915/33554432:ℚ) (9763206954644,9763206954649) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (9982243/33554432:ℚ) (1463803443235,1463803443257) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (16232157/33554432:ℚ) (3163330581859,3163330581887) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (27808035/33554432:ℚ) (7425050447314,7425050447332) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw363,pw340,![pw368,pw369,pw370,pw371]⟩

private def gap38Cap : ℚ := cornerBlendUpper qHi (7/16:ℚ) (15/32:ℚ) pw107.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((7/16:ℚ):ℝ) ((15/32:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw107 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10011011100 : Fin 3 → ℚ := ![(60871/524288:ℚ), (54293/1048576:ℚ), (-14044559/16777216:ℚ)]

private def mixed_10011011100 : ℚ := (831/8192:ℚ)

private def form_10011011100 : CornerBilinear := cornerBilinearOf 2 shift_10011011100 mixed_10011011100

private theorem check_10011011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011011100) (cross:=mixed_10011011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011011100) (ps:=profiles) box_10011011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt77 pt78 pt81 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw57,pw332,pw174] (by decide +kernel) (gx:=gap38Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private def box_10011011101 : RayRectangle := box_1001101110.half false true

private theorem check_10011011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011011101 :=
  adaptiveCornerCheck_omitted (r:=box_10011011101) (main:=2) ![⟨(3169748692871,3169748692899),
    (6419674209098,6419674209153),
    (6666666666663,6666666666715)⟩,⟨(1840611287094,1840611287117),
    (5634096291049,5634096291111),
    (5064145854069,5064145854135)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7864698390614,7864698390629),
    (8856253776909,8856253776931),
    (9440428223900,9440428223913)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1001101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001101110 :=
  adaptiveCornerCheck_split box_1001101110 false check_10011011100 check_10011011101

private def box_1001101111 : RayRectangle := box_100110111.half true true

private theorem check_1001101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001101111 :=
  adaptiveCornerCheck_omitted (r:=box_1001101111) (main:=2) ![⟨(3009222285514,3009222285541),
    (6165745954114,6165745954171),
    (6666666666663,6666666666715)⟩,⟨(1339159542896,1339159542917),
    (5064145854069,5064145854135),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7195706193738,7195706193757),
    (8451144436577,8451144436606),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_100110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110111 :=
  adaptiveCornerCheck_split box_100110111 true check_1001101110 check_1001101111

private theorem check_10011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011011 :=
  adaptiveCornerCheck_split box_10011011 false check_100110110 check_100110111

private theorem check_1001101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001101 :=
  adaptiveCornerCheck_split box_1001101 true check_10011010 check_10011011

private theorem check_100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110 :=
  adaptiveCornerCheck_split box_100110 false check_1001100 check_1001101

private def box_100111 : RayRectangle := box_10011.half true true

private def box_1001110 : RayRectangle := box_100111.half true false

private def box_10011100 : RayRectangle := box_1001110.half false false

private def box_100111000 : RayRectangle := box_10011100.half true false

private def box_1001110000 : RayRectangle := box_100111000.half false false

private def pw372 := cornerPower qLo qHi (31733495/33554432:ℚ) (9153627007705,9153627007713) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (4470519/33554432:ℚ) (409766632986,409766632998) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (10209545/33554432:ℚ) (1516983733172,1516983733194) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (29636343/33554432:ℚ) (8213541480648,8213541480662) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw15,pw298,![pw372,pw373,pw374,pw375]⟩

private def pw376 := cornerPower qLo qHi (31644353/33554432:ℚ) (9112905901501,9112905901510) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (6478529/33554432:ℚ) (737739966874,737739966889) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (12395839/33554432:ℚ) (2063217360356,2063217360381) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (29547201/33554432:ℚ) (8174419141593,8174419141607) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw340,pw15,![pw376,pw377,pw378,pw379]⟩

private def pw380 := cornerPower qLo qHi (32651147/33554432:ℚ) (9576700312736,9576700312742) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (5388171/33554432:ℚ) (550872102813,550872102827) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (11389045/33554432:ℚ) (1803999461082,1803999461105) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (28456843/33554432:ℚ) (7701495271909,7701495271925) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw340,pw298,![pw380,pw381,pw382,pw383]⟩

private def gap39Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (5/16:ℚ) pw44.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((5/16:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap40Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-3/16:ℚ) pw47.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-3/16:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw47 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001110000 : Fin 3 → ℚ := ![(181375/1048576:ℚ), (-42303/1048576:ℚ), (-3639577/4194304:ℚ)]

private def mixed_1001110000 : ℚ := (16817/65536:ℚ)

private def form_1001110000 : CornerBilinear := cornerBilinearOf 2 shift_1001110000 mixed_1001110000

private theorem check_1001110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001110000) (cross:=mixed_1001110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001110000) (ps:=profiles) box_1001110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt83 pt84 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw62,pw197,pw77] (by decide +kernel) (gx:=gap39Cap) (gy:=gap40Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel) hx hy)

private def box_1001110001 : RayRectangle := box_100111000.half false true

private def box_10011100010 : RayRectangle := box_1001110001.half true false

private def pw384 := cornerPower qLo qHi (7/32:ℚ) (899171284973,899171284991) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (32144591/33554432:ℚ) (9342285800485,9342285800493) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (5930191/33554432:ℚ) (641251666531,641251666546) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (11895601/33554432:ℚ) (1932816997735,1932816997759) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (28998863/33554432:ℚ) (7935286948179,7935286948194) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw340,pw384,![pw385,pw386,pw387,pw388]⟩

private def pw389 := cornerPower qLo qHi (33080245/33554432:ℚ) (9776942716629,9776942716634) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (6865845/33554432:ℚ) (808857920661,808857920678) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (13057099/33554432:ℚ) (2240365145993,2240365146018) (by decide +kernel)

private def pw392 := cornerPower qLo qHi (27837365/33554432:ℚ) (7437466801615,7437466801633) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw175,pw384,![pw389,pw390,pw391,pw392]⟩

private def gap41Cap : ℚ := cornerBlendUpper qHi (5/16:ℚ) (3/8:ℚ) pw19.cert.values.hi

private theorem gap41 : MomentBlendGap criticalQ ((5/16:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_separated pw19 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap42Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-7/32:ℚ) pw62.cert.values.hi

private theorem gap42 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-7/32:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_separated pw62 (B:=(7/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10011100010 : Fin 3 → ℚ := ![(157855/1048576:ℚ), (-8045/524288:ℚ), (-3603859/4194304:ℚ)]

private def mixed_10011100010 : ℚ := (6419/32768:ℚ)

private def form_10011100010 : CornerBilinear := cornerBilinearOf 2 shift_10011100010 mixed_10011100010

private theorem check_10011100010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011100010) (cross:=mixed_10011100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011100010) (ps:=profiles) box_10011100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt84 pt86 pt73 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw44,pw46,pw174] (by decide +kernel) (gx:=gap41Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel) hx hy)

private def box_10011100011 : RayRectangle := box_1001110001.half true true

private theorem check_10011100011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011100011 :=
  adaptiveCornerCheck_omitted (r:=box_10011100011) (main:=2) ![⟨(1840611287094,1840611287117),
    (5064145854069,5064145854135),
    (5634096291049,5634096291111)⟩,⟨(799522910413,799522910430),
    (4110497302741,4110497302810),
    (3756064194031,3756064194101)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7864698390614,7864698390629),
    (8856253776909,8856253776931),
    (9440428223900,9440428223913)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1001110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001110001 :=
  adaptiveCornerCheck_split box_1001110001 true check_10011100010 check_10011100011

private theorem check_100111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111000 :=
  adaptiveCornerCheck_split box_100111000 false check_1001110000 check_1001110001

private def box_100111001 : RayRectangle := box_10011100.half true true

private def box_1001110010 : RayRectangle := box_100111001.half false false

private def box_10011100100 : RayRectangle := box_1001110010.half true false

private def pw393 := cornerPower qLo qHi (8064353/8388608:ℚ) (9394309299829,9394309299836) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (986465/8388608:ℚ) (336206288294,336206288305) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (2421407/8388608:ℚ) (1395465796883,1395465796905) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (7277921/8388608:ℚ) (7984274331575,7984274331590) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw15,pw315,![pw393,pw394,pw395,pw396]⟩

private def pw397 := cornerPower qLo qHi (33164653/33554432:ℚ) (9816512241297,9816512241302) (by decide +kernel)

private def pw398 := cornerPower qLo qHi (4853101/33554432:ℚ) (466722296454,466722296467) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (10875539/33554432:ℚ) (1676792305956,1676792305979) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (27921773/33554432:ℚ) (7473242188821,7473242188839) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw340,pw315,![pw397,pw398,pw399,pw400]⟩

private def gap43Cap : ℚ := cornerBlendUpper qHi (-3/16:ℚ) (-5/32:ℚ) pw135.cert.values.hi

private theorem gap43 : MomentBlendGap criticalQ ((-3/16:ℚ):ℝ) ((-5/32:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_separated pw135 (B:=(5/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10011100100 : Fin 3 → ℚ := ![(96695/524288:ℚ), (-41273/524288:ℚ), (-14679037/16777216:ℚ)]

private def mixed_10011100100 : ℚ := (10411/32768:ℚ)

private def form_10011100100 : CornerBilinear := cornerBilinearOf 2 shift_10011100100 mixed_10011100100

private theorem check_10011100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011100100) (cross:=mixed_10011100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011100100) (ps:=profiles) box_10011100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt83 pt88 pt85 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw47,pw57,pw174] (by decide +kernel) (gx:=gap39Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel) hx hy)

private def box_10011100101 : RayRectangle := box_1001110010.half true true

private theorem check_10011100101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011100101 :=
  adaptiveCornerCheck_omitted (r:=box_10011100101) (main:=2) ![⟨(1339159542896,1339159542917),
    (4444444444440,4444444444509),
    (5064145854069,5064145854135)⟩,⟨(446386514298,446386514310),
    (3376097236044,3376097236114),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7864698390614,7864698390629),
    (8856253776909,8856253776931),
    (9440428223900,9440428223913)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1001110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001110010 :=
  adaptiveCornerCheck_split box_1001110010 true check_10011100100 check_10011100101

private def box_1001110011 : RayRectangle := box_100111001.half false true

private theorem check_1001110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001110011 :=
  adaptiveCornerCheck_omitted (r:=box_1001110011) (main:=2) ![⟨(1840611287094,1840611287117),
    (5064145854069,5064145854135),
    (5634096291049,5634096291111)⟩,⟨(527515193131,527515193144),
    (3756064194031,3756064194101),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7195706193738,7195706193757),
    (8451144436577,8451144436606),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_100111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111001 :=
  adaptiveCornerCheck_split box_100111001 false check_1001110010 check_1001110011

private theorem check_10011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011100 :=
  adaptiveCornerCheck_split box_10011100 true check_100111000 check_100111001

private def box_10011101 : RayRectangle := box_1001110.half false true

private theorem check_10011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011101 :=
  adaptiveCornerCheck_omitted (r:=box_10011101) (main:=2) ![⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(704262036380,704262036395),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (7596218781107,7596218781148),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001110 :=
  adaptiveCornerCheck_split box_1001110 false check_10011100 check_10011101

private def box_1001111 : RayRectangle := box_100111.half true true

private theorem check_1001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001111 :=
  adaptiveCornerCheck_omitted (r:=box_1001111) (main:=2) ![⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(123456790122,123456790128),
    (2962962962958,2962962963027),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (6666666666663,6666666666715),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111 :=
  adaptiveCornerCheck_split box_100111 true check_1001110 check_1001111

private theorem check_10011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011 :=
  adaptiveCornerCheck_split box_10011 true check_100110 check_100111

private theorem check_1001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001 :=
  adaptiveCornerCheck_split box_1001 false check_10010 check_10011

private theorem check_100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100 :=
  adaptiveCornerCheck_split box_100 true check_1000 check_1001

private def box_101 : RayRectangle := box_10.half false true

private def box_1010 : RayRectangle := box_101.half true false

private def box_10100 : RayRectangle := box_1010.half false false

private def box_101000 : RayRectangle := box_10100.half true false

private def pw401 := cornerPower qLo qHi (27185477/33554432:ℚ) (7163312991867,7163312991887) (by decide +kernel)

private def pw402 := cornerPower qLo qHi (18796869/33554432:ℚ) (3991364588129,3991364588156) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (23146171/33554432:ℚ) (5551264667350,5551264667375) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (35574085/33554432:ℚ) (10970652159598,10970652159608) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw7,pw184,![pw401,pw402,pw403,pw404]⟩

private def pw405 := cornerPower qLo qHi (13863107/16777216:ℚ) (7390453416983,7390453417001) (by decide +kernel)

private def pw406 := cornerPower qLo qHi (15497021/16777216:ℚ) (8817869937817,8817869937827) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (18057411/16777216:ℚ) (11236128776227,11236128776239) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw184,pw0,![pw405,pw405,pw406,pw407]⟩

private def pw408 := cornerPower qLo qHi (31137069/33554432:ℚ) (8882451402762,8882451402773) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (22748461/33554432:ℚ) (5400844886360,5400844886385) (by decide +kernel)

private def pw410 := cornerPower qLo qHi (27583187/33554432:ℚ) (7330119528575,7330119528593) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw184,pw184,![pw408,pw409,pw410,pw408]⟩

private def gap44Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw95.cert.values.hi

private theorem gap44 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_separated pw95 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw411 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (by decide +kernel)

private def shift_101000 : Fin 3 → ℚ := ![(1975725/4194304:ℚ), (-237391/1048576:ℚ), (-17936681/16777216:ℚ)]

private def mixed_101000 : ℚ := (577671/1048576:ℚ)

private def form_101000 : CornerBilinear := cornerBilinearOf 2 shift_101000 mixed_101000

private theorem check_101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101000) (cross:=mixed_101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101000) (ps:=profiles) box_101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt90 pt91 pt92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw77,pw88,pw77,pw411] (by decide +kernel) (gx:=gap24Cap) (gy:=gap44Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel) hx hy)

private def box_101001 : RayRectangle := box_10100.half true true

private def box_1010010 : RayRectangle := box_101001.half false false

private def pw412 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw413 := cornerPower qLo qHi (29160897/33554432:ℚ) (8005677673108,8005677673123) (by decide +kernel)

private def pw414 := cornerPower qLo qHi (20772289/33554432:ℚ) (4676349223195,4676349223222) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (25365055/33554432:ℚ) (6418074215244,6418074215266) (by decide +kernel)

private def pw416 := cornerPower qLo qHi (33355201/33554432:ℚ) (9906055678905,9906055678909) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw412,pw184,![pw413,pw414,pw415,pw416]⟩

private def pw417 := cornerPower qLo qHi (16351783/16777216:ℚ) (9601080049438,9601080049443) (by decide +kernel)

private def pw418 := cornerPower qLo qHi (7963175/16777216:ℚ) (3069395294554,3069395294581) (by decide +kernel)

private def pw419 := cornerPower qLo qHi (10911193/16777216:ℚ) (5056540248454,5056540248480) (by decide +kernel)

private def pw420 := cornerPower qLo qHi (14254631/16777216:ℚ) (7723992547007,7723992547023) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw412,pw7,![pw417,pw418,pw419,pw420]⟩

private def gap45Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw16.cert.values.hi

private theorem gap45 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap46Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap46 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010010 : Fin 3 → ℚ := ![(87839/1048576:ℚ), (561725/4194304:ℚ), (-6702159/8388608:ℚ)]

private def mixed_1010010 : ℚ := (8991/262144:ℚ)

private def form_1010010 : CornerBilinear := cornerBilinearOf 2 shift_1010010 mixed_1010010

private theorem check_1010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010010) (cross:=mixed_1010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010010) (ps:=profiles) box_1010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt90 pt44 pt93 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw17,pw45,pw227] (by decide +kernel) (gx:=gap45Cap) (gy:=gap46Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel) hx hy)

private def box_1010011 : RayRectangle := box_101001.half false true

private def box_10100110 : RayRectangle := box_1010011.half true false

private def pw421 := cornerPower qLo qHi (15457387/16777216:ℚ) (8782152749568,8782152749579) (by decide +kernel)

private def pw422 := cornerPower qLo qHi (9165931/16777216:ℚ) (3836000853621,3836000853649) (by decide +kernel)

private def pw423 := cornerPower qLo qHi (11805589/16777216:ℚ) (5729063408987,5729063409011) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw412,pw412,![pw421,pw422,pw423,pw421]⟩

private def pw424 := cornerPower qLo qHi (16442531/16777216:ℚ) (9685669238620,9685669238625) (by decide +kernel)

private def pw425 := cornerPower qLo qHi (10151075/16777216:ℚ) (4509711145275,4509711145302) (by decide +kernel)

private def pw426 := cornerPower qLo qHi (12917597/16777216:ℚ) (6607638376046,6607638376068) (by decide +kernel)

private def pw427 := cornerPower qLo qHi (14345379/16777216:ℚ) (7802074220803,7802074220819) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw184,pw412,![pw424,pw425,pw426,pw427]⟩

private def gap47Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw17.cert.values.hi

private theorem gap47 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap48Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-5/8:ℚ) pw17.cert.values.hi

private theorem gap48 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap48Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10100110 : Fin 3 → ℚ := ![(39071/524288:ℚ), (313855/2097152:ℚ), (-13202603/16777216:ℚ)]

private def mixed_10100110 : ℚ := (1471/65536:ℚ)

private def form_10100110 : CornerBilinear := cornerBilinearOf 2 shift_10100110 mixed_10100110

private theorem check_10100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10100110) (cross:=mixed_10100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10100110) (ps:=profiles) box_10100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt93 pt95 pt92 pt96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw31,pw88,pw80] (by decide +kernel) (gx:=gap47Cap) (gy:=gap48Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel) hx hy)

private def box_10100111 : RayRectangle := box_1010011.half true true

private def box_101001110 : RayRectangle := box_10100111.half false false

private def box_1010011100 : RayRectangle := box_101001110.half true false

private def pw428 := cornerPower qLo qHi (9/16:ℚ) (4017478628693,4017478628721) (by decide +kernel)

private def pw429 := cornerPower qLo qHi (31804563/33554432:ℚ) (9186139681074,9186139681082) (by decide +kernel)

private def pw430 := cornerPower qLo qHi (17124499/33554432:ℚ) (3443354271295,3443354271323) (by decide +kernel)

private def pw431 := cornerPower qLo qHi (22721389/33554432:ℚ) (5390661369175,5390661369201) (by decide +kernel)

private def pw432 := cornerPower qLo qHi (29707411/33554432:ℚ) (8244780926480,8244780926494) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw412,pw428,![pw429,pw430,pw431,pw432]⟩

private def pw433 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (by decide +kernel)

private def pw434 := cornerPower qLo qHi (31899713/33554432:ℚ) (9229736127292,9229736127300) (by decide +kernel)

private def pw435 := cornerPower qLo qHi (19316801/33554432:ℚ) (4167760130778,4167760130806) (by decide +kernel)

private def pw436 := cornerPower qLo qHi (24723391/33554432:ℚ) (6162651868096,6162651868119) (by decide +kernel)

private def pw437 := cornerPower qLo qHi (29802561/33554432:ℚ) (8286674612360,8286674612374) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw433,pw412,![pw434,pw435,pw436,pw437]⟩

private def pw438 := cornerPower qLo qHi (32787361/33554432:ℚ) (9640100053065,9640100053071) (by decide +kernel)

private def pw439 := cornerPower qLo qHi (18107297/33554432:ℚ) (3761789270722,3761789270750) (by decide +kernel)

private def pw440 := cornerPower qLo qHi (23835743/33554432:ℚ) (5815666199946,5815666199970) (by decide +kernel)

private def pw441 := cornerPower qLo qHi (28593057/33554432:ℚ) (7760006102871,7760006102887) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw433,pw428,![pw438,pw439,pw440,pw441]⟩

private def gap49Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (11/16:ℚ) pw17.cert.values.hi

private theorem gap49 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((11/16:ℚ):ℝ) (gap49Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap50Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-9/16:ℚ) pw33.cert.values.hi

private theorem gap50 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-9/16:ℚ):ℝ) (gap50Cap:ℝ) :=
  momentBlendGap_rational_separated pw33 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010011100 : Fin 3 → ℚ := ![(85047/1048576:ℚ), (137377/1048576:ℚ), (-6700079/8388608:ℚ)]

private def mixed_1010011100 : ℚ := (2141/65536:ℚ)

private def form_1010011100 : CornerBilinear := cornerBilinearOf 2 shift_1010011100 mixed_1010011100

private theorem check_1010011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010011100) (cross:=mixed_1010011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010011100) (ps:=profiles) box_1010011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt95 pt97 pt98 pt99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw89,pw95,pw77] (by decide +kernel) (gx:=gap49Cap) (gy:=gap50Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) hp (by decide +kernel) hx hy)

private def box_1010011101 : RayRectangle := box_101001110.half true true

private def box_10100111010 : RayRectangle := box_1010011101.half false false

private def pw442 := cornerPower qLo qHi (21/32:ℚ) (5129342821721,5129342821747) (by decide +kernel)

private def pw443 := cornerPower qLo qHi (8073971/8388608:ℚ) (9412073699381,9412073699388) (by decide +kernel)

private def pw444 := cornerPower qLo qHi (4403955/8388608:ℚ) (3601247379783,3601247379811) (by decide +kernel)

private def pw445 := cornerPower qLo qHi (5819661/8388608:ℚ) (5601705814122,5601705814147) (by decide +kernel)

private def pw446 := cornerPower qLo qHi (7287539/8388608:ℚ) (8001004475587,8001004475602) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw442,pw428,![pw443,pw444,pw445,pw446]⟩

private def pw447 := cornerPower qLo qHi (8298387/8388608:ℚ) (9830071441952,9830071441956) (by decide +kernel)

private def pw448 := cornerPower qLo qHi (4104083/8388608:ℚ) (3220406725857,3220406725884) (by decide +kernel)

private def pw449 := cornerPower qLo qHi (5595245/8388608:ℚ) (5263218367405,5263218367431) (by decide +kernel)

private def pw450 := cornerPower qLo qHi (6987667/8388608:ℚ) (7485503563592,7485503563610) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw442,pw7,![pw447,pw448,pw449,pw450]⟩

private def gap51Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (21/32:ℚ) pw17.cert.values.hi

private theorem gap51 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((21/32:ℚ):ℝ) (gap51Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap52Cap : ℚ := cornerBlendUpper qHi (-9/16:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap52 : MomentBlendGap criticalQ ((-9/16:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap52Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10100111010 : Fin 3 → ℚ := ![(22509/262144:ℚ), (122793/1048576:ℚ), (-6766487/8388608:ℚ)]

private def mixed_10100111010 : ℚ := (1339/32768:ℚ)

private def form_10100111010 : CornerBilinear := cornerBilinearOf 2 shift_10100111010 mixed_10100111010

private theorem check_10100111010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10100111010) (cross:=mixed_10100111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10100111010) (ps:=profiles) box_10100111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt97 pt94 pt100 pt101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw332,pw18,pw174] (by decide +kernel) (gx:=gap51Cap) (gy:=gap52Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) hp (by decide +kernel) hx hy)

private def box_10100111011 : RayRectangle := box_1010011101.half false true

private theorem check_10100111011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100111011 :=
  adaptiveCornerCheck_omitted (r:=box_10100111011) (main:=2) ![⟨(5324253436601,5324253436627),
    (7816141442623,7816141442661),
    (8031758343689,8031758343724)⟩,⟨(3669518874201,3669518874229),
    (7142184228789,7142184228836),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7864698390614,7864698390629),
    (8856253776909,8856253776931),
    (9440428223900,9440428223913)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1010011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011101 :=
  adaptiveCornerCheck_split box_1010011101 false check_10100111010 check_10100111011

private theorem check_101001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001110 :=
  adaptiveCornerCheck_split box_101001110 true check_1010011100 check_1010011101

private def box_101001111 : RayRectangle := box_10100111.half false true

private def box_1010011110 : RayRectangle := box_101001111.half true false

private def box_10100111100 : RayRectangle := box_1010011110.half false false

private theorem check_10100111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100111100 :=
  adaptiveCornerCheck_omitted (r:=box_10100111100) (main:=2) ![⟨(5722058739749,5722058739773),
    (8031758343689,8031758343724),
    (8243344026051,8243344026083)⟩,⟨(4376936354876,4376936354903),
    (7596218781107,7596218781148),
    (7142184228789,7142184228836)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8322777298077,8322777298090),
    (9053944576526,9053944576545),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_10100111101 : RayRectangle := box_1010011110.half false true

private theorem check_10100111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100111101 :=
  adaptiveCornerCheck_omitted (r:=box_10100111101) (main:=2) ![⟨(6130344405266,6130344405289),
    (8243344026051,8243344026083),
    (8451144436577,8451144436606)⟩,⟨(4376936354876,4376936354903),
    (7596218781107,7596218781148),
    (7142184228789,7142184228836)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7864698390614,7864698390629),
    (8856253776909,8856253776931),
    (9440428223900,9440428223913)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1010011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011110 :=
  adaptiveCornerCheck_split box_1010011110 false check_10100111100 check_10100111101

private def box_1010011111 : RayRectangle := box_101001111.half true true

private theorem check_1010011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011111 :=
  adaptiveCornerCheck_omitted (r:=box_1010011111) (main:=2) ![⟨(5924903518724,5924903518747),
    (8031758343689,8031758343724),
    (8451144436577,8451144436606)⟩,⟨(3669518874201,3669518874229),
    (7142184228789,7142184228836),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7195706193738,7195706193757),
    (8451144436577,8451144436606),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_101001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001111 :=
  adaptiveCornerCheck_split box_101001111 true check_1010011110 check_1010011111

private theorem check_10100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100111 :=
  adaptiveCornerCheck_split box_10100111 false check_101001110 check_101001111

private theorem check_1010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011 :=
  adaptiveCornerCheck_split box_1010011 true check_10100110 check_10100111

private theorem check_101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001 :=
  adaptiveCornerCheck_split box_101001 false check_1010010 check_1010011

private theorem check_10100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100 :=
  adaptiveCornerCheck_split box_10100 true check_101000 check_101001

private def box_10101 : RayRectangle := box_1010.half false true

private def box_101010 : RayRectangle := box_10101.half true false

private def box_1010100 : RayRectangle := box_101010.half false false

private def pw451 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw452 := cornerPower qLo qHi (14853329/16777216:ℚ) (8244449699989,8244449700003) (by decide +kernel)

private def pw453 := cornerPower qLo qHi (16603951/16777216:ℚ) (9836809734371,9836809734375) (by decide +kernel)

private def pw454 := cornerPower qLo qHi (16950481/16777216:ℚ) (10164179117358,10164179117362) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw451,pw0,![pw452,pw452,pw453,pw454]⟩

private def pw455 := cornerPower qLo qHi (33113837/33554432:ℚ) (9792683203347,9792683203351) (by decide +kernel)

private def pw456 := cornerPower qLo qHi (24725229/33554432:ℚ) (6163378030131,6163378030154) (by decide +kernel)

private def pw457 := cornerPower qLo qHi (29800723/33554432:ℚ) (8285864615445,8285864615458) (by decide +kernel)

private def pw458 := cornerPower qLo qHi (28919533/33554432:ℚ) (7900908176678,7900908176693) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw451,pw184,![pw455,pw456,pw457,pw458]⟩

private def gap53Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw95.cert.values.hi

private theorem gap53 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap53Cap:ℝ) :=
  momentBlendGap_rational_separated pw95 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw459 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def shift_1010100 : Fin 3 → ℚ := ![(32853/524288:ℚ), (761393/4194304:ℚ), (-6398989/8388608:ℚ)]

private def mixed_1010100 : ℚ := (919/131072:ℚ)

private def form_1010100 : CornerBilinear := cornerBilinearOf 2 shift_1010100 mixed_1010100

private theorem check_1010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010100) (cross:=mixed_1010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010100) (ps:=profiles) box_1010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt91 pt92 pt102 pt103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw174,pw80,pw459] (by decide +kernel) (gx:=gap53Cap) (gy:=gap44Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel) hx hy)

private def box_1010101 : RayRectangle := box_101010.half false true

private def box_10101010 : RayRectangle := box_1010101.half true false

private def pw460 := cornerPower qLo qHi (3924711/4194304:ℚ) (9000576136431,9000576136440) (by decide +kernel)

private def pw461 := cornerPower qLo qHi (3400423/4194304:ℚ) (7170793006528,7170793006547) (by decide +kernel)

private def pw462 := cornerPower qLo qHi (3939609/4194304:ℚ) (9054787613640,9054787613649) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw451,pw451,![pw460,pw461,pw462,pw460]⟩

private def pw463 := cornerPower qLo qHi (15843551/16777216:ℚ) (9132425781743,9132425781752) (by decide +kernel)

private def pw464 := cornerPower qLo qHi (17710881/16777216:ℚ) (10896292289012,10896292289021) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw463,pw463,pw464,pw463]⟩

private def pw465 := cornerPower qLo qHi (33377363/33554432:ℚ) (9916489647516,9916489647519) (by decide +kernel)

private def pw466 := cornerPower qLo qHi (29183059/33554432:ℚ) (8015323105005,8015323105020) (by decide +kernel)

private def pw467 := cornerPower qLo qHi (33731501/33554432:ℚ) (10083768538604,10083768538607) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw0,pw451,![pw465,pw466,pw467,pw466]⟩

private def pw468 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def gap54Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw468.cert.values.hi

private theorem gap54 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap54Cap:ℝ) :=
  momentBlendGap_rational_separated pw468 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap55Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw468.cert.values.hi

private theorem gap55 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap55Cap:ℝ) :=
  momentBlendGap_rational_separated pw468 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10101010 : Fin 3 → ℚ := ![(30715/524288:ℚ), (400739/2097152:ℚ), (-6318819/8388608:ℚ)]

private def mixed_10101010 : ℚ := (769/262144:ℚ)

private def form_10101010 : CornerBilinear := cornerBilinearOf 2 shift_10101010 mixed_10101010

private theorem check_10101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101010) (cross:=mixed_10101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101010) (ps:=profiles) box_10101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt102 pt104 pt105 pt106 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw61,pw227,pw70] (by decide +kernel) (gx:=gap54Cap) (gy:=gap55Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap54) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap55) hp (by decide +kernel) hx hy)

private def box_10101011 : RayRectangle := box_1010101.half true true

private def box_101010110 : RayRectangle := box_10101011.half false false

private def box_1010101100 : RayRectangle := box_101010110.half true false

private def pw469 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw470 := cornerPower qLo qHi (16126263/16777216:ℚ) (9392054081737,9392054081744) (by decide +kernel)

private def pw471 := cornerPower qLo qHi (12980535/16777216:ℚ) (6658737622849,6658737622870) (by decide +kernel)

private def pw472 := cornerPower qLo qHi (15331017/16777216:ℚ) (8668628929189,8668628929200) (by decide +kernel)

private def pw473 := cornerPower qLo qHi (15077687/16777216:ℚ) (8442697737161,8442697737173) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw451,pw469,![pw470,pw471,pw472,pw473]⟩

private def pw474 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw475 := cornerPower qLo qHi (32387513/33554432:ℚ) (9454433136122,9454433136128) (by decide +kernel)

private def pw476 := cornerPower qLo qHi (28193209/33554432:ℚ) (7588716114253,7588716114270) (by decide +kernel)

private def pw477 := cornerPower qLo qHi (32624199/33554432:ℚ) (9564175878275,9564175878281) (by decide +kernel)

private def pw478 := cornerPower qLo qHi (30290361/33554432:ℚ) (8502676201145,8502676201157) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw474,pw451,![pw475,pw476,pw477,pw478]⟩

private def pw479 := cornerPower qLo qHi (16620919/16777216:ℚ) (9852747309518,9852747309522) (by decide +kernel)

private def pw480 := cornerPower qLo qHi (13475191/16777216:ℚ) (7065377937328,7065377937347) (by decide +kernel)

private def pw481 := cornerPower qLo qHi (15884937/16777216:ℚ) (9170264605626,9170264605634) (by decide +kernel)

private def pw482 := cornerPower qLo qHi (14523767/16777216:ℚ) (7956406466904,7956406466919) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw474,pw469,![pw479,pw480,pw481,pw482]⟩

private def gap56Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw468.cert.values.hi

private theorem gap56 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap56Cap:ℝ) :=
  momentBlendGap_rational_separated pw468 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap57Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-13/16:ℚ) pw56.cert.values.hi

private theorem gap57 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap57Cap:ℝ) :=
  momentBlendGap_rational_separated pw56 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010101100 : Fin 3 → ℚ := ![(65933/1048576:ℚ), (46639/262144:ℚ), (-6415601/8388608:ℚ)]

private def mixed_1010101100 : ℚ := (513/65536:ℚ)

private def form_1010101100 : CornerBilinear := cornerBilinearOf 2 shift_1010101100 mixed_1010101100

private theorem check_1010101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010101100) (cross:=mixed_1010101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010101100) (ps:=profiles) box_1010101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt104 pt107 pt108 pt109 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw88,pw80,pw77] (by decide +kernel) (gx:=gap56Cap) (gy:=gap57Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) hp (by decide +kernel) hx hy)

private def box_1010101101 : RayRectangle := box_101010110.half true true

private theorem check_1010101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101101 :=
  adaptiveCornerCheck_omitted (r:=box_1010101101) (main:=2) ![⟨(8555388077909,8555388077921),
    (9248618931175,9248618931191),
    (9629511313651,9629511313660)⟩,⟨(6762016379352,6762016379372),
    (8856253776909,8856253776931),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (8856253776909,8856253776931),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010110 :=
  adaptiveCornerCheck_split box_101010110 true check_1010101100 check_1010101101

private def box_101010111 : RayRectangle := box_10101011.half false true

private theorem check_101010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010111 :=
  adaptiveCornerCheck_omitted (r:=box_101010111) (main:=2) ![⟨(9509246078619,9509246078626),
    (9629511313651,9629511313660),
    (10000000000000,10000000000000)⟩,⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101011 :=
  adaptiveCornerCheck_split box_10101011 false check_101010110 check_101010111

private theorem check_1010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101 :=
  adaptiveCornerCheck_split box_1010101 true check_10101010 check_10101011

private theorem check_101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010 :=
  adaptiveCornerCheck_split box_101010 false check_1010100 check_1010101

private def box_101011 : RayRectangle := box_10101.half true true

private def box_1010110 : RayRectangle := box_101011.half false false

private def box_10101100 : RayRectangle := box_1010110.half true false

private def box_101011000 : RayRectangle := box_10101100.half false false

private def box_1010110000 : RayRectangle := box_101011000.half true false

private def pw483 := cornerPower qLo qHi (16003643/16777216:ℚ) (9279116313211,9279116313218) (by decide +kernel)

private def pw484 := cornerPower qLo qHi (10760763/16777216:ℚ) (4946493673157,4946493673184) (by decide +kernel)

private def pw485 := cornerPower qLo qHi (13356485/16777216:ℚ) (6966983546596,6966983546616) (by decide +kernel)

private def pw486 := cornerPower qLo qHi (14955067/16777216:ℚ) (8334132345990,8334132346003) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw184,pw433,![pw483,pw484,pw485,pw486]⟩

private def pw487 := cornerPower qLo qHi (32125387/33554432:ℚ) (9333441163065,9333441163072) (by decide +kernel)

private def pw488 := cornerPower qLo qHi (23736779/33554432:ℚ) (5777441947868,5777441947892) (by decide +kernel)

private def pw489 := cornerPower qLo qHi (28692021/33554432:ℚ) (7802618593066,7802618593082) (by decide +kernel)

private def pw490 := cornerPower qLo qHi (30028235/33554432:ℚ) (8386349787830,8386349787843) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw469,pw184,![pw487,pw488,pw489,pw490]⟩

private def pw491 := cornerPower qLo qHi (32994459/33554432:ℚ) (9736787671836,9736787671841) (by decide +kernel)

private def pw492 := cornerPower qLo qHi (22508699/33554432:ℚ) (5310902126384,5310902126410) (by decide +kernel)

private def pw493 := cornerPower qLo qHi (27822949/33554432:ℚ) (7431363077564,7431363077582) (by decide +kernel)

private def pw494 := cornerPower qLo qHi (28800155/33554432:ℚ) (7849277945549,7849277945565) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw469,pw433,![pw491,pw492,pw493,pw494]⟩

private def gap58Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (13/16:ℚ) pw95.cert.values.hi

private theorem gap58 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((13/16:ℚ):ℝ) (gap58Cap:ℝ) :=
  momentBlendGap_rational_separated pw95 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap59Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-11/16:ℚ) pw31.cert.values.hi

private theorem gap59 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-11/16:ℚ):ℝ) (gap59Cap:ℝ) :=
  momentBlendGap_rational_separated pw31 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010110000 : Fin 3 → ℚ := ![(36999/524288:ℚ), (164619/1048576:ℚ), (-13107521/16777216:ℚ)]

private def mixed_1010110000 : ℚ := (1145/65536:ℚ)

private def form_1010110000 : CornerBilinear := cornerBilinearOf 2 shift_1010110000 mixed_1010110000

private theorem check_1010110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010110000) (cross:=mixed_1010110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010110000) (ps:=profiles) box_1010110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt92 pt110 pt111 pt112 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw18,pw468,pw77] (by decide +kernel) (gx:=gap58Cap) (gy:=gap59Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap58) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap59) hp (by decide +kernel) hx hy)

private def box_1010110001 : RayRectangle := box_101011000.half true true

private theorem check_1010110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110001 :=
  adaptiveCornerCheck_omitted (r:=box_1010110001) (main:=2) ![⟨(6762016379352,6762016379372),
    (8451144436577,8451144436606),
    (8856253776909,8856253776931)⟩,⟨(5129342821721,5129342821747),
    (8031758343689,8031758343724),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (8856253776909,8856253776931),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_101011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011000 :=
  adaptiveCornerCheck_split box_101011000 true check_1010110000 check_1010110001

private def box_101011001 : RayRectangle := box_10101100.half false true

private theorem check_101011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011001 :=
  adaptiveCornerCheck_omitted (r:=box_101011001) (main:=2) ![⟨(7639265736443,7639265736460),
    (8856253776909,8856253776931),
    (9248618931175,9248618931191)⟩,⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101100 :=
  adaptiveCornerCheck_split box_10101100 false check_101011000 check_101011001

private def box_10101101 : RayRectangle := box_1010110.half true true

private theorem check_10101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101101 :=
  adaptiveCornerCheck_omitted (r:=box_10101101) (main:=2) ![⟨(7195706193738,7195706193757),
    (8451144436577,8451144436606),
    (9248618931175,9248618931191)⟩,⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (7596218781107,7596218781148),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110 :=
  adaptiveCornerCheck_split box_1010110 true check_10101100 check_10101101

private def box_1010111 : RayRectangle := box_101011.half false true

private theorem check_1010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010111 :=
  adaptiveCornerCheck_omitted (r:=box_1010111) (main:=2) ![⟨(9027666856548,9027666856557),
    (9248618931175,9248618931191),
    (10000000000000,10000000000000)⟩,⟨(4747636738191,4747636738218),
    (8451144436577,8451144436606),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (6666666666663,6666666666715),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011 :=
  adaptiveCornerCheck_split box_101011 false check_1010110 check_1010111

private theorem check_10101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101 :=
  adaptiveCornerCheck_split box_10101 true check_101010 check_101011

private theorem check_1010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010 :=
  adaptiveCornerCheck_split box_1010 false check_10100 check_10101

private def box_1011 : RayRectangle := box_101.half true true

private def box_10110 : RayRectangle := box_1011.half true false

private def box_101100 : RayRectangle := box_10110.half false false

private def box_1011000 : RayRectangle := box_101100.half true false

private def box_10110000 : RayRectangle := box_1011000.half false false

private def box_101100000 : RayRectangle := box_10110000.half false false

private def box_1011000000 : RayRectangle := box_101100000.half true false

private def pw495 := cornerPower qLo qHi (15831145/16777216:ℚ) (9121094346834,9121094346842) (by decide +kernel)

private def pw496 := cornerPower qLo qHi (6393961/16777216:ℚ) (2167604771062,2167604771087) (by decide +kernel)

private def pw497 := cornerPower qLo qHi (9334679/16777216:ℚ) (3948535464963,3948535464990) (by decide +kernel)

private def pw498 := cornerPower qLo qHi (14782569/16777216:ℚ) (8182285730457,8182285730471) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw7,pw345,![pw495,pw496,pw497,pw498]⟩

private def pw499 := cornerPower qLo qHi (31724313/33554432:ℚ) (9149429467846,9149429467854) (by decide +kernel)

private def pw500 := cornerPower qLo qHi (14947097/33554432:ℚ) (2775697940433,2775697940460) (by decide +kernel)

private def pw501 := cornerPower qLo qHi (20704487/33554432:ℚ) (4652179644516,4652179644543) (by decide +kernel)

private def pw502 := cornerPower qLo qHi (29627161/33554432:ℚ) (8209508531331,8209508531345) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw428,pw7,![pw499,pw500,pw501,pw502]⟩

private def pw503 := cornerPower qLo qHi (16318301/16777216:ℚ) (9569939582919,9569939582925) (by decide +kernel)

private def pw504 := cornerPower qLo qHi (6881117/16777216:ℚ) (2435134215508,2435134215534) (by decide +kernel)

private def pw505 := cornerPower qLo qHi (9896099/16777216:ℚ) (4331497334507,4331497334534) (by decide +kernel)

private def pw506 := cornerPower qLo qHi (14221149/16777216:ℚ) (7695257117529,7695257117545) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw428,pw345,![pw503,pw504,pw505,pw506]⟩

private def gap60Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (9/16:ℚ) pw16.cert.values.hi

private theorem gap60 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((9/16:ℚ):ℝ) (gap60Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap61Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-7/16:ℚ) pw107.cert.values.hi

private theorem gap61 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-7/16:ℚ):ℝ) (gap61Cap:ℝ) :=
  momentBlendGap_rational_separated pw107 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1011000000 : Fin 3 → ℚ := ![(101375/1048576:ℚ), (50715/524288:ℚ), (-1715075/2097152:ℚ)]

private def mixed_1011000000 : ℚ := (3873/65536:ℚ)

private def form_1011000000 : CornerBilinear := cornerBilinearOf 2 shift_1011000000 mixed_1011000000

private theorem check_1011000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1011000000) (cross:=mixed_1011000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1011000000) (ps:=profiles) box_1011000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt113 pt114 pt115 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw32,pw17,pw77] (by decide +kernel) (gx:=gap60Cap) (gy:=gap61Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap60) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap61) hp (by decide +kernel) hx hy)

private def box_1011000001 : RayRectangle := box_101100000.half true true

private def box_10110000010 : RayRectangle := box_1011000001.half false false

private def pw507 := cornerPower qLo qHi (17/32:ℚ) (3669518874201,3669518874229) (by decide +kernel)

private def pw508 := cornerPower qLo qHi (32149251/33554432:ℚ) (9344432486697,9344432486705) (by decide +kernel)

private def pw509 := cornerPower qLo qHi (13274883/33554432:ℚ) (2299880051204,2299880051230) (by decide +kernel)

private def pw510 := cornerPower qLo qHi (19230973/33554432:ℚ) (4138447797271,4138447797299) (by decide +kernel)

private def pw511 := cornerPower qLo qHi (29003523/33554432:ℚ) (7937308137454,7937308137469) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw507,pw345,![pw508,pw509,pw510,pw511]⟩

private def pw512 := cornerPower qLo qHi (8268755/8388608:ℚ) (9774495234240,9774495234245) (by decide +kernel)

private def pw513 := cornerPower qLo qHi (3025875/8388608:ℚ) (1986629694100,1986629694124) (by decide +kernel)

private def pw514 := cornerPower qLo qHi (4576301/8388608:ℚ) (3827163263022,3827163263050) (by decide +kernel)

private def pw515 := cornerPower qLo qHi (6958035/8388608:ℚ) (7435254326679,7435254326697) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw507,pw175,![pw512,pw513,pw514,pw515]⟩

private def gap62Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (17/32:ℚ) pw16.cert.values.hi

private theorem gap62 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((17/32:ℚ):ℝ) (gap62Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap63Cap : ℚ := cornerBlendUpper qHi (-7/16:ℚ) (-3/8:ℚ) pw197.cert.values.hi

private theorem gap63 : MomentBlendGap criticalQ ((-7/16:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap63Cap:ℝ) :=
  momentBlendGap_rational_separated pw197 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10110000010 : Fin 3 → ℚ := ![(54211/524288:ℚ), (81803/1048576:ℚ), (-13861109/16777216:ℚ)]

private def mixed_10110000010 : ℚ := (603/8192:ℚ)

private def form_10110000010 : CornerBilinear := cornerBilinearOf 2 shift_10110000010 mixed_10110000010

private theorem check_10110000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10110000010) (cross:=mixed_10110000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10110000010) (ps:=profiles) box_10110000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt113 pt75 pt116 pt117 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw46,pw89,pw174] (by decide +kernel) (gx:=gap62Cap) (gy:=gap63Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) hp (by decide +kernel) hx hy)

private def box_10110000011 : RayRectangle := box_1011000001.half false true

private theorem check_10110000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110000011 :=
  adaptiveCornerCheck_omitted (r:=box_10110000011) (main:=2) ![⟨(3842044763828,3842044763856),
    (6907329645557,6907329645606),
    (7142184228789,7142184228836)⟩,⟨(2398568731244,2398568731270),
    (6165745954114,6165745954171),
    (5634096291049,5634096291111)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7864698390614,7864698390629),
    (8856253776909,8856253776931),
    (9440428223900,9440428223913)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1011000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011000001 :=
  adaptiveCornerCheck_split box_1011000001 false check_10110000010 check_10110000011

private theorem check_101100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100000 :=
  adaptiveCornerCheck_split box_101100000 true check_1011000000 check_1011000001

private def box_101100001 : RayRectangle := box_10110000.half false true

private def box_1011000010 : RayRectangle := box_101100001.half true false

private def box_10110000100 : RayRectangle := box_1011000010.half false false

private def pw516 := cornerPower qLo qHi (19/32:ℚ) (4376936354876,4376936354903) (by decide +kernel)

private def pw517 := cornerPower qLo qHi (32213815/33554432:ℚ) (9374193412761,9374193412768) (by decide +kernel)

private def pw518 := cornerPower qLo qHi (15436599/33554432:ℚ) (2921146837475,2921146837502) (by decide +kernel)

private def pw519 := cornerPower qLo qHi (21263561/33554432:ℚ) (4852850438013,4852850438040) (by decide +kernel)

private def pw520 := cornerPower qLo qHi (29068087/33554432:ℚ) (7965331128665,7965331128680) (by decide +kernel)

private def pt118 : CornerPoint qLo qHi := ⟨pw516,pw7,![pw517,pw518,pw519,pw520]⟩

private def pw521 := cornerPower qLo qHi (33124317/33554432:ℚ) (9797595817666,9797595817671) (by decide +kernel)

private def pw522 := cornerPower qLo qHi (14249949/33554432:ℚ) (2573323970996,2573323971023) (by decide +kernel)

private def pw523 := cornerPower qLo qHi (20353059/33554432:ℚ) (4527647680003,4527647680030) (by decide +kernel)

private def pw524 := cornerPower qLo qHi (27881437/33554432:ℚ) (7456138321819,7456138321837) (by decide +kernel)

private def pt119 : CornerPoint qLo qHi := ⟨pw516,pw345,![pw521,pw522,pw523,pw524]⟩

private def gap64Cap : ℚ := cornerBlendUpper qHi (9/16:ℚ) (19/32:ℚ) pw33.cert.values.hi

private theorem gap64 : MomentBlendGap criticalQ ((9/16:ℚ):ℝ) ((19/32:ℚ):ℝ) (gap64Cap:ℝ) :=
  momentBlendGap_rational_separated pw33 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10110000100 : Fin 3 → ℚ := ![(24541/262144:ℚ), (104121/1048576:ℚ), (-13691701/16777216:ℚ)]

private def mixed_10110000100 : ℚ := (1787/32768:ℚ)

private def form_10110000100 : CornerBilinear := cornerBilinearOf 2 shift_10110000100 mixed_10110000100

private theorem check_10110000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10110000100) (cross:=mixed_10110000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10110000100) (ps:=profiles) box_10110000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt114 pt115 pt118 pt119 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw32,pw79,pw174] (by decide +kernel) (gx:=gap64Cap) (gy:=gap61Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap64) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap61) hp (by decide +kernel) hx hy)

private def box_10110000101 : RayRectangle := box_1011000010.half false true

private theorem check_10110000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110000101 :=
  adaptiveCornerCheck_omitted (r:=box_10110000101) (main:=2) ![⟨(4560896427484,4560896427511),
    (7371682281898,7371682281942),
    (7596218781107,7596218781148)⟩,⟨(3009222285514,3009222285541),
    (6666666666663,6666666666715),
    (6165745954114,6165745954171)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7864698390614,7864698390629),
    (8856253776909,8856253776931),
    (9440428223900,9440428223913)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1011000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011000010 :=
  adaptiveCornerCheck_split box_1011000010 false check_10110000100 check_10110000101

private def box_1011000011 : RayRectangle := box_101100001.half true true

private theorem check_1011000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011000011 :=
  adaptiveCornerCheck_omitted (r:=box_1011000011) (main:=2) ![⟨(4376936354876,4376936354903),
    (7142184228789,7142184228836),
    (7596218781107,7596218781148)⟩,⟨(2398568731244,2398568731270),
    (6165745954114,6165745954171),
    (5634096291049,5634096291111)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7195706193738,7195706193757),
    (8451144436577,8451144436606),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_101100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100001 :=
  adaptiveCornerCheck_split box_101100001 true check_1011000010 check_1011000011

private theorem check_10110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110000 :=
  adaptiveCornerCheck_split box_10110000 false check_101100000 check_101100001

private def box_10110001 : RayRectangle := box_1011000.half false true

private theorem check_10110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110001 :=
  adaptiveCornerCheck_omitted (r:=box_10110001) (main:=2) ![⟨(5521833861285,5521833861310),
    (7596218781107,7596218781148),
    (8451144436577,8451144436606)⟩,⟨(2697513854924,2697513854951),
    (6666666666663,6666666666715),
    (5634096291049,5634096291111)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (7596218781107,7596218781148),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011000 :=
  adaptiveCornerCheck_split box_1011000 false check_10110000 check_10110001

private def box_1011001 : RayRectangle := box_101100.half true true

private theorem check_1011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011001 :=
  adaptiveCornerCheck_omitted (r:=box_1011001) (main:=2) ![⟨(4747636738191,4747636738218),
    (6666666666663,6666666666715),
    (8451144436577,8451144436606)⟩,⟨(1582545579396,1582545579418),
    (5634096291049,5634096291111),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (6666666666663,6666666666715),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100 :=
  adaptiveCornerCheck_split box_101100 true check_1011000 check_1011001

private def box_101101 : RayRectangle := box_10110.half false true

private theorem check_101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101101 :=
  adaptiveCornerCheck_omitted (r:=box_101101) (main:=2) ![⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3333333333331,3333333333358),
    (4444444444440,4444444444509),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110 :=
  adaptiveCornerCheck_split box_10110 false check_101100 check_101101

private def box_10111 : RayRectangle := box_1011.half true true

private def box_101110 : RayRectangle := box_10111.half true false

private theorem check_101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101110 :=
  adaptiveCornerCheck_omitted (r:=box_101110) (main:=2) ![⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2697513854924,2697513854951),
    (2962962962958,2962962963027),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_101111 : RayRectangle := box_10111.half true true

private theorem check_101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101111 :=
  adaptiveCornerCheck_omitted (r:=box_101111) (main:=2) ![⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(123456790122,123456790128),
    (2962962962958,2962962963027),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1582545579396,1582545579418),
    (0,0),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10111 :=
  adaptiveCornerCheck_split box_10111 true check_101110 check_101111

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

private def box_110000000 : RayRectangle := box_11000000.half false false

private def box_1100000000 : RayRectangle := box_110000000.half true false

private def box_11000000000 : RayRectangle := box_1100000000.half false false

private def box_110000000000 : RayRectangle := box_11000000000.half true false

private def box_1100000000000 : RayRectangle := box_110000000000.half false false

private def pw525 := cornerPower qLo qHi (16253227/16777216:ℚ) (9509523351243,9509523351249) (by decide +kernel)

private def pw526 := cornerPower qLo qHi (523989/16777216:ℚ) (41115072058,41115072062) (by decide +kernel)

private def pw527 := cornerPower qLo qHi (786133/16777216:ℚ) (78204188376,78204188381) (by decide +kernel)

private def pw528 := cornerPower qLo qHi (15991083/16777216:ℚ) (9267576555722,9267576555730) (by decide +kernel)

private def pt120 : CornerPoint qLo qHi := ⟨pw134,pw3,![pw525,pw526,pw527,pw528]⟩

private def pw529 := cornerPower qLo qHi (4139721/4194304:ℚ) (9794525795904,9794525795908) (by decide +kernel)

private def pw530 := cornerPower qLo qHi (185655/4194304:ℚ) (71455368574,71455368580) (by decide +kernel)

private def pw531 := cornerPower qLo qHi (120119/4194304:ℚ) (35836572962,35836572967) (by decide +kernel)

private def pw532 := cornerPower qLo qHi (3943113/4194304:ℚ) (9067555563998,9067555564007) (by decide +kernel)

private def pt121 : CornerPoint qLo qHi := ⟨pw134,pw120,![pw529,pw530,pw531,pw532]⟩

private def gap65Cap : ℚ := 4*(pw159.cert.values.hi)

private theorem gap65 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap65Cap:ℝ) :=
  momentBlendGap_rational_uniform pw159 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000000 : Fin 3 → ℚ := ![(-7345/262144:ℚ), (-44169/524288:ℚ), (-15459749/16777216:ℚ)]

private def mixed_1100000000000 : ℚ := (-42857/8192:ℚ)

private def form_1100000000000 : CornerBilinear := cornerBilinearOf 2 shift_1100000000000 mixed_1100000000000

private theorem check_1100000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000000) (cross:=mixed_1100000000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000000) (ps:=profiles) box_1100000000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt28 pt120 pt121 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw121,pw121,pw61] (by decide +kernel) (gx:=gap65Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap65) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_1100000000001 : RayRectangle := box_110000000000.half false true

private def box_11000000000010 : RayRectangle := box_1100000000001.half true false

private def pw533 := cornerPower qLo qHi (32901663/33554432:ℚ) (9693420070635,9693420070640) (by decide +kernel)

private def pw534 := cornerPower qLo qHi (1177057/33554432:ℚ) (49425948253,49425948258) (by decide +kernel)

private def pw535 := cornerPower qLo qHi (31853087/33554432:ℚ) (9208363204322,9208363204330) (by decide +kernel)

private def pt122 : CornerPoint qLo qHi := ⟨pw134,pw134,![pw533,pw534,pw534,pw535]⟩

private def pw536 := cornerPower qLo qHi (8292413/8388608:ℚ) (9818857566275,9818857566279) (by decide +kernel)

private def pw537 := cornerPower qLo qHi (227267/8388608:ℚ) (32818629130,32818629134) (by decide +kernel)

private def pw538 := cornerPower qLo qHi (358339/8388608:ℚ) (67539675870,67539675875) (by decide +kernel)

private def pw539 := cornerPower qLo qHi (7899197/8388608:ℚ) (9091205081413,9091205081422) (by decide +kernel)

private def pt123 : CornerPoint qLo qHi := ⟨pw120,pw134,![pw536,pw537,pw538,pw539]⟩

private def gap66Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (1/32:ℚ) pw160.cert.values.hi

private theorem gap66 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap66Cap:ℝ) :=
  momentBlendGap_rational_separated pw160 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000010 : Fin 3 → ℚ := ![(-24847/65536:ℚ), (-14163/16384:ℚ), (-7683853/8388608:ℚ)]

private def mixed_11000000000010 : ℚ := (93543/4096:ℚ)

private def form_11000000000010 : CornerBilinear := cornerBilinearOf 2 shift_11000000000010 mixed_11000000000010

private theorem check_11000000000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000010) (cross:=mixed_11000000000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000010) (ps:=profiles) box_11000000000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt120 pt122 pt53 pt123 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw121,pw121,pw61] (by decide +kernel) (gx:=gap66Cap) (gy:=gap65Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap66) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap65) hp (by decide +kernel) hx hy)

private def box_11000000000011 : RayRectangle := box_1100000000001.half true true

private def pw540 := cornerPower qLo qHi (16703921/16777216:ℚ) (9930845917231,9930845917235) (by decide +kernel)

private def pw541 := cornerPower qLo qHi (597583/16777216:ℚ) (50636592995,50636593000) (by decide +kernel)

private def pw542 := cornerPower qLo qHi (15655345/16777216:ℚ) (8961080541297,8961080541307) (by decide +kernel)

private def pt124 : CornerPoint qLo qHi := ⟨pw120,pw120,![pw540,pw541,pw541,pw542]⟩

private def shift_11000000000011 : Fin 3 → ℚ := ![(1015/16384:ℚ), (17031/65536:ℚ), (-7831219/8388608:ℚ)]

private def mixed_11000000000011 : ℚ := (-22085/4096:ℚ)

private def form_11000000000011 : CornerBilinear := cornerBilinearOf 2 shift_11000000000011 mixed_11000000000011

private theorem check_11000000000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000011) (cross:=mixed_11000000000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000011) (ps:=profiles) box_11000000000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt122 pt121 pt123 pt124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw121,pw121,pw61] (by decide +kernel) (gx:=gap66Cap) (gy:=gap66Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap66) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap66) hp (by decide +kernel) hx hy)

private theorem check_1100000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001 :=
  adaptiveCornerCheck_split box_1100000000001 true check_11000000000010 check_11000000000011

private theorem check_110000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000 :=
  adaptiveCornerCheck_split box_110000000000 false check_1100000000000 check_1100000000001

private def box_110000000001 : RayRectangle := box_11000000000.half true true

private def box_1100000000010 : RayRectangle := box_110000000001.half false false

private def box_11000000000100 : RayRectangle := box_1100000000010.half false false

private def pw543 := cornerPower qLo qHi (8241091/8388608:ℚ) (9722715143355,9722715143359) (by decide +kernel)

private def pw544 := cornerPower qLo qHi (409661/8388608:ℚ) (83501389718,83501389723) (by decide +kernel)

private def pw545 := cornerPower qLo qHi (213053/8388608:ℚ) (29625402422,29625402427) (by decide +kernel)

private def pw546 := cornerPower qLo qHi (7913411/8388608:ℚ) (9117147010250,9117147010259) (by decide +kernel)

private def pt125 : CornerPoint qLo qHi := ⟨pw159,pw120,![pw543,pw544,pw545,pw546]⟩

private def pw547 := cornerPower qLo qHi (33311463/33554432:ℚ) (9885475531100,9885475531103) (by decide +kernel)

private def pw548 := cornerPower qLo qHi (2340121/33554432:ℚ) (146883332661,146883332668) (by decide +kernel)

private def pw549 := cornerPower qLo qHi (505113/33554432:ℚ) (12930806249,12930806253) (by decide +kernel)

private def pw550 := cornerPower qLo qHi (30952167/33554432:ℚ) (8798994909987,8798994909998) (by decide +kernel)

private def pt126 : CornerPoint qLo qHi := ⟨pw159,pw105,![pw547,pw548,pw549,pw550]⟩

private def gap67Cap : ℚ := 4*(pw283.cert.values.hi)

private theorem gap67 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap67Cap:ℝ) :=
  momentBlendGap_rational_uniform pw283 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000100 : Fin 3 → ℚ := ![(-1629/32768:ℚ), (198543/524288:ℚ), (-15702461/16777216:ℚ)]

private def mixed_11000000000100 : ℚ := (-10677/2048:ℚ)

private def form_11000000000100 : CornerBilinear := cornerBilinearOf 2 shift_11000000000100 mixed_11000000000100

private theorem check_11000000000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000100) (cross:=mixed_11000000000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000100) (ps:=profiles) box_11000000000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt29 pt125 pt126 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw108,pw122,pw61] (by decide +kernel) (gx:=gap67Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap67) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_11000000000101 : RayRectangle := box_1100000000010.half false true

private def box_110000000001010 : RayRectangle := box_11000000000101.half true false

private def pw551 := cornerPower qLo qHi (3/64:ℚ) (78251337374,78251337380) (by decide +kernel)

private def pw552 := cornerPower qLo qHi (2071759/2097152:ℚ) (9808768367363,9808768367368) (by decide +kernel)

private def pw553 := cornerPower qLo qHi (123697/2097152:ℚ) (112629451886,112629451892) (by decide +kernel)

private def pw554 := cornerPower qLo qHi (41777/2097152:ℚ) (20158857296,20158857300) (by decide +kernel)

private def pw555 := cornerPower qLo qHi (1957071/2097152:ℚ) (8962190107218,8962190107228) (by decide +kernel)

private def pt127 : CornerPoint qLo qHi := ⟨pw159,pw551,![pw552,pw553,pw554,pw555]⟩

private def pw556 := cornerPower qLo qHi (33312265/33554432:ℚ) (9885852755934,9885852755938) (by decide +kernel)

private def pw557 := cornerPower qLo qHi (1815031/33554432:ℚ) (98189521332,98189521338) (by decide +kernel)

private def pw558 := cornerPower qLo qHi (766455/33554432:ℚ) (25041441589,25041441593) (by decide +kernel)

private def pw559 := cornerPower qLo qHi (31215113/33554432:ℚ) (8917764171862,8917764171872) (by decide +kernel)

private def pt128 : CornerPoint qLo qHi := ⟨pw134,pw551,![pw556,pw557,pw558,pw559]⟩

private def gap68Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (1/64:ℚ) pw284.cert.values.hi

private theorem gap68 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap68Cap:ℝ) :=
  momentBlendGap_rational_separated pw284 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap69Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (3/64:ℚ) pw122.cert.values.hi

private theorem gap69 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((3/64:ℚ):ℝ) (gap69Cap:ℝ) :=
  momentBlendGap_rational_separated pw122 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000001010 : Fin 3 → ℚ := ![(-449/65536:ℚ), (89081/262144:ℚ), (-7843809/8388608:ℚ)]

private def mixed_110000000001010 : ℚ := (-10717/2048:ℚ)

private def form_110000000001010 : CornerBilinear := cornerBilinearOf 2 shift_110000000001010 mixed_110000000001010

private theorem check_110000000001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000001010) (cross:=mixed_110000000001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000001010) (ps:=profiles) box_110000000001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt125 pt127 pt121 pt128 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw121,pw122,pw61] (by decide +kernel) (gx:=gap68Cap) (gy:=gap69Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap68) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap69) hp (by decide +kernel) hx hy)

private def box_110000000001011 : RayRectangle := box_11000000000101.half true true

private def pw560 := cornerPower qLo qHi (33486147/33554432:ℚ) (9967764399452,9967764399455) (by decide +kernel)

private def pw561 := cornerPower qLo qHi (2165437/33554432:ℚ) (129888516117,129888516124) (by decide +kernel)

private def pw562 := cornerPower qLo qHi (592573/33554432:ℚ) (16655129178,16655129182) (by decide +kernel)

private def pw563 := cornerPower qLo qHi (30864707/33554432:ℚ) (8759620753812,8759620753823) (by decide +kernel)

private def pt129 : CornerPoint qLo qHi := ⟨pw134,pw105,![pw560,pw561,pw562,pw563]⟩

private def pw564 := cornerPower (2-qHi) (2-qLo) (64/3:ℚ) (35613053098947,35613053100112) (by decide +kernel)

private def gap70Cap : ℚ := cornerBlendUpper qHi (3/64:ℚ) (1/16:ℚ) pw564.cert.values.hi

private theorem gap70 : MomentBlendGap criticalQ ((3/64:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap70Cap:ℝ) :=
  momentBlendGap_rational_separated pw564 (B:=(3/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000001011 : Fin 3 → ℚ := ![(-85/8192:ℚ), (27347/65536:ℚ), (-15748539/16777216:ℚ)]

private def mixed_110000000001011 : ℚ := (-10563/2048:ℚ)

private def form_110000000001011 : CornerBilinear := cornerBilinearOf 2 shift_110000000001011 mixed_110000000001011

private theorem check_110000000001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000001011) (cross:=mixed_110000000001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000001011) (ps:=profiles) box_110000000001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt127 pt126 pt128 pt129 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw108,pw122,pw77] (by decide +kernel) (gx:=gap68Cap) (gy:=gap70Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap68) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap70) hp (by decide +kernel) hx hy)

private theorem check_11000000000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000101 :=
  adaptiveCornerCheck_split box_11000000000101 true check_110000000001010 check_110000000001011

private theorem check_1100000000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000010 :=
  adaptiveCornerCheck_split box_1100000000010 false check_11000000000100 check_11000000000101

private def box_1100000000011 : RayRectangle := box_110000000001.half false true

private def box_11000000000110 : RayRectangle := box_1100000000011.half true false

private def box_110000000001100 : RayRectangle := box_11000000000110.half false false

private def pw565 := cornerPower qLo qHi (3/128:ℚ) (26083779124,26083779128) (by decide +kernel)

private def pw566 := cornerPower qLo qHi (8316403/8388608:ℚ) (9863918112496,9863918112500) (by decide +kernel)

private def pw567 := cornerPower qLo qHi (334349/8388608:ℚ) (60514720712,60514720717) (by decide +kernel)

private def pw568 := cornerPower qLo qHi (268813/8388608:ℚ) (42823899904,42823899909) (by decide +kernel)

private def pw569 := cornerPower qLo qHi (7857651/8388608:ℚ) (9015536143936,9015536143945) (by decide +kernel)

private def pt130 : CornerPoint qLo qHi := ⟨pw565,pw120,![pw566,pw567,pw568,pw569]⟩

private def pw570 := cornerPower qLo qHi (16735459/16777216:ℚ) (9960580418246,9960580418249) (by decide +kernel)

private def pw571 := cornerPower qLo qHi (828189/16777216:ℚ) (84938219300,84938219306) (by decide +kernel)

private def pw572 := cornerPower qLo qHi (434973/16777216:ℚ) (30608439861,30608439865) (by decide +kernel)

private def pw573 := cornerPower qLo qHi (15555811/16777216:ℚ) (8870948515650,8870948515660) (by decide +kernel)

private def pt131 : CornerPoint qLo qHi := ⟨pw565,pw551,![pw570,pw571,pw572,pw573]⟩

private def gap71Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (3/128:ℚ) pw160.cert.values.hi

private theorem gap71 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((3/128:ℚ):ℝ) (gap71Cap:ℝ) :=
  momentBlendGap_rational_separated pw160 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000001100 : Fin 3 → ℚ := ![(2423/65536:ℚ), (89265/262144:ℚ), (-7849553/8388608:ℚ)]

private def mixed_110000000001100 : ℚ := (-10809/2048:ℚ)

private def form_110000000001100 : CornerBilinear := cornerBilinearOf 2 shift_110000000001100 mixed_110000000001100

private theorem check_110000000001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000001100) (cross:=mixed_110000000001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000001100) (ps:=profiles) box_110000000001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt121 pt128 pt130 pt131 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw121,pw121,pw61] (by decide +kernel) (gx:=gap71Cap) (gy:=gap69Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap71) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap69) hp (by decide +kernel) hx hy)

private def box_110000000001101 : RayRectangle := box_11000000000110.half false true

private def box_1100000000011010 : RayRectangle := box_110000000001101.half true false

private def pw574 := cornerPower qLo qHi (5/128:ℚ) (58612799235,58612799240) (by decide +kernel)

private def pw575 := cornerPower qLo qHi (16685471/16777216:ℚ) (9913466194913,9913466194916) (by decide +kernel)

private def pw576 := cornerPower qLo qHi (747105/16777216:ℚ) (72140565637,72140565642) (by decide +kernel)

private def pw577 := cornerPower qLo qHi (484961/16777216:ℚ) (36368214333,36368214337) (by decide +kernel)

private def pw578 := cornerPower qLo qHi (15636895/16777216:ℚ) (8944347944278,8944347944288) (by decide +kernel)

private def pt132 : CornerPoint qLo qHi := ⟨pw565,pw574,![pw575,pw576,pw577,pw578]⟩

private def pw579 := cornerPower qLo qHi (33518723/33554432:ℚ) (9983137903591,9983137903595) (by decide +kernel)

private def pw580 := cornerPower qLo qHi (1346429/33554432:ℚ) (61163815774,61163815779) (by decide +kernel)

private def pw581 := cornerPower qLo qHi (1084285/33554432:ℚ) (43395498974,43395498978) (by decide +kernel)

private def pw582 := cornerPower qLo qHi (31159427/33554432:ℚ) (8892562499015,8892562499025) (by decide +kernel)

private def pt133 : CornerPoint qLo qHi := ⟨pw120,pw574,![pw579,pw580,pw581,pw582]⟩

private def pw583 := cornerPower (2-qHi) (2-qLo) (128/3:ℚ) (47484070798580,47484070800483) (by decide +kernel)

private def gap72Cap : ℚ := cornerBlendUpper qHi (3/128:ℚ) (1/32:ℚ) pw583.cert.values.hi

private theorem gap72 : MomentBlendGap criticalQ ((3/128:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap72Cap:ℝ) :=
  momentBlendGap_rational_separated pw583 (B:=(3/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap73Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (5/128:ℚ) pw122.cert.values.hi

private theorem gap73 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((5/128:ℚ):ℝ) (gap73Cap:ℝ) :=
  momentBlendGap_rational_separated pw122 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000011010 : Fin 3 → ℚ := ![(5523/65536:ℚ), (42395/131072:ℚ), (-7853499/8388608:ℚ)]

private def mixed_1100000000011010 : ℚ := (-5551/1024:ℚ)

private def form_1100000000011010 : CornerBilinear := cornerBilinearOf 2 shift_1100000000011010 mixed_1100000000011010

private theorem check_1100000000011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000011010) (cross:=mixed_1100000000011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000011010) (ps:=profiles) box_1100000000011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt130 pt132 pt124 pt133 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw121,pw121,pw77] (by decide +kernel) (gx:=gap72Cap) (gy:=gap73Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap72) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap73) hp (by decide +kernel) hx hy)

private def box_1100000000011011 : RayRectangle := box_110000000001101.half true true

private theorem check_1100000000011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000011011 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000011011) (main:=2) ![⟨(33302640183,33302640187),
    (1112907909340,1112907909388),
    (1316872427980,1316872428031)⟩,⟨(68170788409,68170788415),
    (1500487660462,1500487660517),
    (1669361864012,1669361864069)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8908720203670,8908720203680),
    (9535302314482,9535302314493),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000001101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000001101 :=
  adaptiveCornerCheck_split box_110000000001101 true check_1100000000011010 check_1100000000011011

private theorem check_11000000000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000110 :=
  adaptiveCornerCheck_split box_11000000000110 false check_110000000001100 check_110000000001101

private def box_11000000000111 : RayRectangle := box_1100000000011.half true true

private theorem check_11000000000111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000111 :=
  adaptiveCornerCheck_omitted (r:=box_11000000000111) (main:=2) ![⟨(26083779124,26083779128),
    (877914951986,877914952028),
    (1316872427980,1316872428031)⟩,⟨(99907920551,99907920557),
    (1669361864012,1669361864069),
    (1975308641971,1975308642033)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8790356821163,8790356821174),
    (9440428223900,9440428223913),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000011 :=
  adaptiveCornerCheck_split box_1100000000011 true check_11000000000110 check_11000000000111

private theorem check_110000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000001 :=
  adaptiveCornerCheck_split box_110000000001 false check_1100000000010 check_1100000000011

private theorem check_11000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000 :=
  adaptiveCornerCheck_split box_11000000000 true check_110000000000 check_110000000001

private def box_11000000001 : RayRectangle := box_1100000000.half false true

private def box_110000000010 : RayRectangle := box_11000000001.half true false

private def box_1100000000100 : RayRectangle := box_110000000010.half true false

private def box_11000000001000 : RayRectangle := box_1100000000100.half true false

private def box_110000000010000 : RayRectangle := box_11000000001000.half false false

private def pw584 := cornerPower qLo qHi (33041265/33554432:ℚ) (9758689245964,9758689245968) (by decide +kernel)

private def pw585 := cornerPower qLo qHi (775311/33554432:ℚ) (25501583877,25501583881) (by decide +kernel)

private def pw586 := cornerPower qLo qHi (1561743/33554432:ℚ) (77376225665,77376225670) (by decide +kernel)

private def pw587 := cornerPower qLo qHi (31730545/33554432:ℚ) (9152278341408,9152278341417) (by decide +kernel)

private def pt134 : CornerPoint qLo qHi := ⟨pw120,pw159,![pw584,pw585,pw586,pw587]⟩

private def pw588 := cornerPower qLo qHi (8280443/8388608:ℚ) (9796402737556,9796402737560) (by decide +kernel)

private def pw589 := cornerPower qLo qHi (108165/8388608:ℚ) (10116956271,10116956274) (by decide +kernel)

private def pw590 := cornerPower qLo qHi (501381/8388608:ℚ) (115017378990,115017378996) (by decide +kernel)

private def pw591 := cornerPower qLo qHi (7887227/8388608:ℚ) (9069379838543,9069379838552) (by decide +kernel)

private def pt135 : CornerPoint qLo qHi := ⟨pw551,pw3,![pw588,pw589,pw590,pw591]⟩

private def pw592 := cornerPower qLo qHi (4158913/4194304:ℚ) (9866593332831,9866593332835) (by decide +kernel)

private def pw593 := cornerPower qLo qHi (68159/4194304:ℚ) (14597733486,14597733489) (by decide +kernel)

private def pw594 := cornerPower qLo qHi (231999/4194304:ℚ) (101724762202,101724762208) (by decide +kernel)

private def pw595 := cornerPower qLo qHi (3929537/4194304:ℚ) (9018124033368,9018124033378) (by decide +kernel)

private def pt136 : CornerPoint qLo qHi := ⟨pw551,pw159,![pw592,pw593,pw594,pw595]⟩

private def shift_110000000010000 : Fin 3 → ℚ := ![(4179/131072:ℚ), (-89701/131072:ℚ), (-7791599/8388608:ℚ)]

private def mixed_110000000010000 : ℚ := (23747/2048:ℚ)

private def form_110000000010000 : CornerBilinear := cornerBilinearOf 2 shift_110000000010000 mixed_110000000010000

private theorem check_110000000010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010000) (cross:=mixed_110000000010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010000) (ps:=profiles) box_110000000010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt53 pt134 pt135 pt136 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw122,pw121,pw61] (by decide +kernel) (gx:=gap69Cap) (gy:=gap67Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap69) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap67) hp (by decide +kernel) hx hy)

private def box_110000000010001 : RayRectangle := box_11000000001000.half false true

private def pw596 := cornerPower qLo qHi (1046021/1048576:ℚ) (9961407735838,9961407735841) (by decide +kernel)

private def pw597 := cornerPower qLo qHi (10747/1048576:ℚ) (7030950245,7030950248) (by decide +kernel)

private def pw598 := cornerPower qLo qHi (68091/1048576:ℚ) (131171916030,131171916036) (by decide +kernel)

private def pw599 := cornerPower qLo qHi (972293/1048576:ℚ) (8871741205226,8871741205236) (by decide +kernel)

private def pt137 : CornerPoint qLo qHi := ⟨pw105,pw159,![pw596,pw597,pw598,pw599]⟩

private def shift_110000000010001 : Fin 3 → ℚ := ![(77723/262144:ℚ), (32381/131072:ℚ), (-15791293/16777216:ℚ)]

private def mixed_110000000010001 : ℚ := (-16947/2048:ℚ)

private def form_110000000010001 : CornerBilinear := cornerBilinearOf 2 shift_110000000010001 mixed_110000000010001

private theorem check_110000000010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010001) (cross:=mixed_110000000010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010001) (ps:=profiles) box_110000000010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt135 pt136 pt54 pt137 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw122,pw108,pw61] (by decide +kernel) (gx:=gap70Cap) (gy:=gap67Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap70) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap67) hp (by decide +kernel) hx hy)

private theorem check_11000000001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001000 :=
  adaptiveCornerCheck_split box_11000000001000 false check_110000000010000 check_110000000010001

private def box_11000000001001 : RayRectangle := box_1100000000100.half true true

private def box_110000000010010 : RayRectangle := box_11000000001001.half false false

private def pw600 := cornerPower qLo qHi (33413129/33554432:ℚ) (9933336988908,9933336988911) (by decide +kernel)

private def pw601 := cornerPower qLo qHi (665591/33554432:ℚ) (20023226482,20023226486) (by decide +kernel)

private def pw602 := cornerPower qLo qHi (1714167/33554432:ℚ) (89682781774,89682781780) (by decide +kernel)

private def pw603 := cornerPower qLo qHi (31315977/33554432:ℚ) (8963478918524,8963478918534) (by decide +kernel)

private def pt138 : CornerPoint qLo qHi := ⟨pw551,pw134,![pw600,pw601,pw602,pw603]⟩

private def shift_110000000010010 : Fin 3 → ℚ := ![(45543/262144:ℚ), (29561/131072:ℚ), (-3925615/4194304:ℚ)]

private def mixed_110000000010010 : ℚ := (-6719/1024:ℚ)

private def form_110000000010010 : CornerBilinear := cornerBilinearOf 2 shift_110000000010010 mixed_110000000010010

private theorem check_110000000010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010010) (cross:=mixed_110000000010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010010) (ps:=profiles) box_110000000010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt134 pt123 pt136 pt138 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw122,pw121,pw61] (by decide +kernel) (gx:=gap69Cap) (gy:=gap68Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap69) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap68) hp (by decide +kernel) hx hy)

private def box_110000000010011 : RayRectangle := box_11000000001001.half false true

private def box_1100000000100110 : RayRectangle := box_110000000010011.half false false

private def pw604 := cornerPower qLo qHi (7/128:ℚ) (99907920551,99907920557) (by decide +kernel)

private def pw605 := cornerPower qLo qHi (8343955/8388608:ℚ) (9915763064928,9915763064931) (by decide +kernel)

private def pw606 := cornerPower qLo qHi (110189/8388608:ℚ) (10418643504,10418643507) (by decide +kernel)

private def pw607 := cornerPower qLo qHi (503405/8388608:ℚ) (115754158058,115754158064) (by decide +kernel)

private def pw608 := cornerPower qLo qHi (7819667/8388608:ℚ) (8946559249895,8946559249905) (by decide +kernel)

private def pt139 : CornerPoint qLo qHi := ⟨pw604,pw159,![pw605,pw606,pw607,pw608]⟩

private def pw609 := cornerPower qLo qHi (33525023/33554432:ℚ) (9986112054632,9986112054635) (by decide +kernel)

private def pw610 := cornerPower qLo qHi (553697/33554432:ℚ) (14956833310,14956833313) (by decide +kernel)

private def pw611 := cornerPower qLo qHi (1864417/33554432:ℚ) (102457612625,102457612631) (by decide +kernel)

private def pw612 := cornerPower qLo qHi (31165727/33554432:ℚ) (8895412353500,8895412353510) (by decide +kernel)

private def pt140 : CornerPoint qLo qHi := ⟨pw604,pw134,![pw609,pw610,pw611,pw612]⟩

private def gap74Cap : ℚ := cornerBlendUpper qHi (3/64:ℚ) (7/128:ℚ) pw564.cert.values.hi

private theorem gap74 : MomentBlendGap criticalQ ((3/64:ℚ):ℝ) ((7/128:ℚ):ℝ) (gap74Cap:ℝ) :=
  momentBlendGap_rational_separated pw564 (B:=(3/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100110 : Fin 3 → ℚ := ![(16967/65536:ℚ), (33515/131072:ℚ), (-15769435/16777216:ℚ)]

private def mixed_1100000000100110 : ℚ := (-3689/512:ℚ)

private def form_1100000000100110 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100110 mixed_1100000000100110

private theorem check_1100000000100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100110) (cross:=mixed_1100000000100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100110) (ps:=profiles) box_1100000000100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt136 pt138 pt139 pt140 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw122,pw121,pw77] (by decide +kernel) (gx:=gap74Cap) (gy:=gap68Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap74) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap68) hp (by decide +kernel) hx hy)

private def box_1100000000100111 : RayRectangle := box_110000000010011.half false true

private def box_11000000001001110 : RayRectangle := box_1100000000100111.half true false

private def box_110000000010011100 : RayRectangle := box_11000000001001110.half false false

private def pw613 := cornerPower qLo qHi (3/256:ℚ) (8694593040,8694593044) (by decide +kernel)

private def pw614 := cornerPower qLo qHi (16725709/16777216:ℚ) (9951384468062,9951384468066) (by decide +kernel)

private def pw615 := cornerPower qLo qHi (248115/16777216:ℚ) (12572239014,12572239017) (by decide +kernel)

private def pw616 := cornerPower qLo qHi (969011/16777216:ℚ) (108942266024,108942266031) (by decide +kernel)

private def pw617 := cornerPower qLo qHi (15611597/16777216:ℚ) (8921423556425,8921423556435) (by decide +kernel)

private def pt141 : CornerPoint qLo qHi := ⟨pw604,pw613,![pw614,pw615,pw616,pw617]⟩

private def pw618 := cornerPower qLo qHi (15/256:ℚ) (111452677240,111452677246) (by decide +kernel)

private def pw619 := cornerPower qLo qHi (33425243/33554432:ℚ) (9939045602278,9939045602281) (by decide +kernel)

private def pw620 := cornerPower qLo qHi (391333/33554432:ℚ) (8628694123,8628694126) (by decide +kernel)

private def pw621 := cornerPower qLo qHi (2095269/33554432:ℚ) (123281143297,123281143304) (by decide +kernel)

private def pw622 := cornerPower qLo qHi (31197019/33554432:ℚ) (8909572529038,8909572529048) (by decide +kernel)

private def pt142 : CornerPoint qLo qHi := ⟨pw618,pw159,![pw619,pw620,pw621,pw622]⟩

private def pw623 := cornerPower qLo qHi (16751419/16777216:ℚ) (9975640245869,9975640245872) (by decide +kernel)

private def pw624 := cornerPower qLo qHi (222405/16777216:ℚ) (10570936864,10570936868) (by decide +kernel)

private def pw625 := cornerPower qLo qHi (1008837/16777216:ℚ) (116123745671,116123745678) (by decide +kernel)

private def pw626 := cornerPower qLo qHi (15571771/16777216:ℚ) (8885378290832,8885378290842) (by decide +kernel)

private def pt143 : CornerPoint qLo qHi := ⟨pw618,pw613,![pw623,pw624,pw625,pw626]⟩

private def pw627 := cornerPower qLo qHi (1/512:ℚ) (508052633,508052636) (by decide +kernel)

private def pw628 := cornerPower (2-qHi) (2-qLo) (128/7:ℚ) (33405946333373,33405946334411) (by decide +kernel)

private def gap75Cap : ℚ := cornerBlendUpper qHi (7/128:ℚ) (15/256:ℚ) pw628.cert.values.hi

private theorem gap75 : MomentBlendGap criticalQ ((7/128:ℚ):ℝ) ((15/256:ℚ):ℝ) (gap75Cap:ℝ) :=
  momentBlendGap_rational_separated pw628 (B:=(7/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap76Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (3/256:ℚ) pw284.cert.values.hi

private theorem gap76 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((3/256:ℚ):ℝ) (gap76Cap:ℝ) :=
  momentBlendGap_rational_separated pw284 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010011100 : Fin 3 → ℚ := ![(20107/65536:ℚ), (2237/8192:ℚ), (-7905701/8388608:ℚ)]

private def mixed_110000000010011100 : ℚ := (-1997/256:ℚ)

private def form_110000000010011100 : CornerBilinear := cornerBilinearOf 2 shift_110000000010011100 mixed_110000000010011100

private theorem check_110000000010011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010011100) (cross:=mixed_110000000010011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010011100) (ps:=profiles) box_110000000010011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt139 pt141 pt142 pt143 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw122,pw121,pw77] (by decide +kernel) (gx:=gap75Cap) (gy:=gap76Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap75) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap76) hp (by decide +kernel) hx hy)

private def box_110000000010011101 : RayRectangle := box_11000000001001110.half false true

private theorem check_110000000010011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010011101 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010011101) (main:=2) ![⟨(117398099734,117398099741),
    (1902125691582,1902125691642),
    (1975308641971,1975308642033)⟩,⟨(6512533247,6512533250),
    (585276634656,585276634690),
    (741938606226,741938606264)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8908720203670,8908720203680),
    (9558916295062,9558916295072),
    (9606020550445,9606020550456)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001110 :=
  adaptiveCornerCheck_split box_11000000001001110 false check_110000000010011100 check_110000000010011101

private def box_11000000001001111 : RayRectangle := box_1100000000100111.half true true

private theorem check_11000000001001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001111 :=
  adaptiveCornerCheck_omitted (r:=box_11000000001001111) (main:=2) ![⟨(111452677240,111452677246),
    (1826887690105,1826887690165),
    (1975308641971,1975308642033)⟩,⟨(11100880060,11100880063),
    (741938606226,741938606264),
    (877914951986,877914952028)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8879074596922,8879074596932),
    (9535302314482,9535302314493),
    (9606020550445,9606020550456)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100111 :=
  adaptiveCornerCheck_split box_1100000000100111 true check_11000000001001110 check_11000000001001111

private theorem check_110000000010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010011 :=
  adaptiveCornerCheck_split box_110000000010011 false check_1100000000100110 check_1100000000100111

private theorem check_11000000001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001 :=
  adaptiveCornerCheck_split box_11000000001001 false check_110000000010010 check_110000000010011

private theorem check_1100000000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100 :=
  adaptiveCornerCheck_split box_1100000000100 true check_11000000001000 check_11000000001001

private def box_1100000000101 : RayRectangle := box_110000000010.half true true

private def box_11000000001010 : RayRectangle := box_1100000000101.half false false

private def box_110000000010100 : RayRectangle := box_11000000001010.half true false

private def box_1100000000101000 : RayRectangle := box_110000000010100.half false false

private def pw629 := cornerPower qLo qHi (33291733/33554432:ℚ) (9876197096979,9876197096983) (by decide +kernel)

private def pw630 := cornerPower qLo qHi (1049131/33554432:ℚ) (41186791499,41186791504) (by decide +kernel)

private def pw631 := cornerPower qLo qHi (1311275/33554432:ℚ) (58652140498,58652140503) (by decide +kernel)

private def pw632 := cornerPower qLo qHi (31456725/33554432:ℚ) (9027414413107,9027414413117) (by decide +kernel)

private def pt144 : CornerPoint qLo qHi := ⟨pw120,pw565,![pw629,pw630,pw631,pw632]⟩

private def pw633 := cornerPower qLo qHi (33294569/33554432:ℚ) (9877530585815,9877530585819) (by decide +kernel)

private def pw634 := cornerPower qLo qHi (784151/33554432:ℚ) (25963971381,25963971385) (by decide +kernel)

private def pw635 := cornerPower qLo qHi (1570583/33554432:ℚ) (78071549422,78071549427) (by decide +kernel)

private def pw636 := cornerPower qLo qHi (31459561/33554432:ℚ) (9028704403701,9028704403710) (by decide +kernel)

private def pt145 : CornerPoint qLo qHi := ⟨pw574,pw134,![pw633,pw634,pw635,pw636]⟩

private def pw637 := cornerPower qLo qHi (33422833/33554432:ℚ) (9937909815037,9937909815041) (by decide +kernel)

private def pw638 := cornerPower qLo qHi (918031/33554432:ℚ) (33332963259,33332963263) (by decide +kernel)

private def pw639 := cornerPower qLo qHi (1442319/33554432:ℚ) (68210286103,68210286108) (by decide +kernel)

private def pw640 := cornerPower qLo qHi (31325681/33554432:ℚ) (8967881625411,8967881625421) (by decide +kernel)

private def pt146 : CornerPoint qLo qHi := ⟨pw574,pw565,![pw637,pw638,pw639,pw640]⟩

private def shift_1100000000101000 : Fin 3 → ℚ := ![(18521/131072:ℚ), (33723/131072:ℚ), (-7849035/8388608:ℚ)]

private def mixed_1100000000101000 : ℚ := (-6183/1024:ℚ)

private def form_1100000000101000 : CornerBilinear := cornerBilinearOf 2 shift_1100000000101000 mixed_1100000000101000

private theorem check_1100000000101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000101000) (cross:=mixed_1100000000101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000101000) (ps:=profiles) box_1100000000101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt123 pt144 pt145 pt146 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw121,pw121,pw61] (by decide +kernel) (gx:=gap73Cap) (gy:=gap71Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap73) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap71) hp (by decide +kernel) hx hy)

private def box_1100000000101001 : RayRectangle := box_110000000010100.half false true

private def box_11000000001010010 : RayRectangle := box_1100000000101001.half true false

private def pw641 := cornerPower qLo qHi (5/256:ℚ) (19537599744,19537599748) (by decide +kernel)

private def pw642 := cornerPower qLo qHi (33359505/33554432:ℚ) (9908081704123,9908081704126) (by decide +kernel)

private def pw643 := cornerPower qLo qHi (850287/33554432:ℚ) (29519408923,29519408927) (by decide +kernel)

private def pw644 := cornerPower qLo qHi (1505647/33554432:ℚ) (73017706143,73017706148) (by decide +kernel)

private def pw645 := cornerPower qLo qHi (31393425/33554432:ℚ) (8998639314395,8998639314405) (by decide +kernel)

private def pt147 : CornerPoint qLo qHi := ⟨pw574,pw641,![pw642,pw643,pw644,pw645]⟩

private def pw646 := cornerPower qLo qHi (4185169/4194304:ℚ) (9965502246330,9965502246333) (by decide +kernel)

private def pw647 := cornerPower qLo qHi (91055/4194304:ℚ) (23101647178,23101647182) (by decide +kernel)

private def pw648 := cornerPower qLo qHi (205743/4194304:ℚ) (84091748600,84091748606) (by decide +kernel)

private def pw649 := cornerPower qLo qHi (3906641/4194304:ℚ) (8934983638618,8934983638628) (by decide +kernel)

private def pt148 : CornerPoint qLo qHi := ⟨pw551,pw641,![pw646,pw647,pw648,pw649]⟩

private def pw650 := cornerPower (2-qHi) (2-qLo) (128/5:ℚ) (38412484107871,38412484109202) (by decide +kernel)

private def gap77Cap : ℚ := cornerBlendUpper qHi (5/128:ℚ) (3/64:ℚ) pw650.cert.values.hi

private theorem gap77 : MomentBlendGap criticalQ ((5/128:ℚ):ℝ) ((3/64:ℚ):ℝ) (gap77Cap:ℝ) :=
  momentBlendGap_rational_separated pw650 (B:=(5/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap78Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (5/256:ℚ) pw160.cert.values.hi

private theorem gap78 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((5/256:ℚ):ℝ) (gap78Cap:ℝ) :=
  momentBlendGap_rational_separated pw160 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001010010 : Fin 3 → ℚ := ![(6415/32768:ℚ), (17035/65536:ℚ), (-15730549/16777216:ℚ)]

private def mixed_11000000001010010 : ℚ := (-3287/512:ℚ)

private def form_11000000001010010 : CornerBilinear := cornerBilinearOf 2 shift_11000000001010010 mixed_11000000001010010

private theorem check_11000000001010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001010010) (cross:=mixed_11000000001010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001010010) (ps:=profiles) box_11000000001010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt145 pt147 pt138 pt148 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw122,pw121,pw61] (by decide +kernel) (gx:=gap77Cap) (gy:=gap78Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap77) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap78) hp (by decide +kernel) hx hy)

private def box_11000000001010011 : RayRectangle := box_1100000000101001.half true true

private def box_110000000010100110 : RayRectangle := box_11000000001010011.half false false

private def pw651 := cornerPower qLo qHi (11/256:ℚ) (68170788409,68170788415) (by decide +kernel)

private def pw652 := cornerPower qLo qHi (33421219/33554432:ℚ) (9937149194268,9937149194271) (by decide +kernel)

private def pw653 := cornerPower qLo qHi (788573/33554432:ℚ) (26196418578,26196418582) (by decide +kernel)

private def pw654 := cornerPower qLo qHi (1575005/33554432:ℚ) (78420229380,78420229385) (by decide +kernel)

private def pw655 := cornerPower qLo qHi (31324067/33554432:ℚ) (8967149297944,8967149297954) (by decide +kernel)

private def pt149 : CornerPoint qLo qHi := ⟨pw651,pw641,![pw652,pw653,pw654,pw655]⟩

private def pw656 := cornerPower qLo qHi (16743061/16777216:ℚ) (9967752604627,9967752604631) (by decide +kernel)

private def pw657 := cornerPower qLo qHi (427371/16777216:ℚ) (29764921278,29764921283) (by decide +kernel)

private def pw658 := cornerPower qLo qHi (755051/16777216:ℚ) (73360432298,73360432304) (by decide +kernel)

private def pw659 := cornerPower qLo qHi (15628949/16777216:ℚ) (8937145147516,8937145147525) (by decide +kernel)

private def pt150 : CornerPoint qLo qHi := ⟨pw651,pw565,![pw656,pw657,pw658,pw659]⟩

private def gap79Cap : ℚ := cornerBlendUpper qHi (5/128:ℚ) (11/256:ℚ) pw650.cert.values.hi

private theorem gap79 : MomentBlendGap criticalQ ((5/128:ℚ):ℝ) ((11/256:ℚ):ℝ) (gap79Cap:ℝ) :=
  momentBlendGap_rational_separated pw650 (B:=(5/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw660 := cornerPower (2-qHi) (2-qLo) (256/5:ℚ) (51216645477145,51216645479297) (by decide +kernel)

private def gap80Cap : ℚ := cornerBlendUpper qHi (5/256:ℚ) (3/128:ℚ) pw660.cert.values.hi

private theorem gap80 : MomentBlendGap criticalQ ((5/256:ℚ):ℝ) ((3/128:ℚ):ℝ) (gap80Cap:ℝ) :=
  momentBlendGap_rational_separated pw660 (B:=(5/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010100110 : Fin 3 → ℚ := ![(11697/65536:ℚ), (8979/32768:ℚ), (-15727259/16777216:ℚ)]

private def mixed_110000000010100110 : ℚ := (-1575/256:ℚ)

private def form_110000000010100110 : CornerBilinear := cornerBilinearOf 2 shift_110000000010100110 mixed_110000000010100110

private theorem check_110000000010100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010100110) (cross:=mixed_110000000010100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010100110) (ps:=profiles) box_110000000010100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt147 pt146 pt149 pt150 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw122,pw121,pw77] (by decide +kernel) (gx:=gap79Cap) (gy:=gap80Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap79) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap80) hp (by decide +kernel) hx hy)

private def box_110000000010100111 : RayRectangle := box_11000000001010011.half false true

private theorem check_110000000010100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100111 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010100111) (main:=2) ![⟨(73146957020,73146957025),
    (1586520166651,1586520166707),
    (1669361864012,1669361864069)⟩,⟨(22723596135,22723596139),
    (1000325106974,1000325107019),
    (1112907909340,1112907909388)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8968120748267,8968120748277),
    (9582488958570,9582488958580),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010011 :=
  adaptiveCornerCheck_split box_11000000001010011 false check_110000000010100110 check_110000000010100111

private theorem check_1100000000101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101001 :=
  adaptiveCornerCheck_split box_1100000000101001 true check_11000000001010010 check_11000000001010011

private theorem check_110000000010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100 :=
  adaptiveCornerCheck_split box_110000000010100 false check_1100000000101000 check_1100000000101001

private def box_110000000010101 : RayRectangle := box_11000000001010.half true true

private def box_1100000000101010 : RayRectangle := box_110000000010101.half false false

private def box_11000000001010100 : RayRectangle := box_1100000000101010.half false false

private def pw661 := cornerPower qLo qHi (9/256:ℚ) (49598501587,49598501592) (by decide +kernel)

private def pw662 := cornerPower qLo qHi (8339507/8388608:ℚ) (9907386417547,9907386417551) (by decide +kernel)

private def pw663 := cornerPower qLo qHi (245709/8388608:ℚ) (37138673829,37138673833) (by decide +kernel)

private def pw664 := cornerPower qLo qHi (344013/8388608:ℚ) (63310343278,63310343283) (by decide +kernel)

private def pw665 := cornerPower qLo qHi (7847987/8388608:ℚ) (8997968300280,8997968300290) (by decide +kernel)

private def pt151 : CornerPoint qLo qHi := ⟨pw661,pw565,![pw662,pw663,pw664,pw665]⟩

private def pw666 := cornerPower qLo qHi (33477063/33554432:ℚ) (9963478971076,9963478971079) (by decide +kernel)

private def pw667 := cornerPower qLo qHi (1125945/33554432:ℚ) (46067689341,46067689346) (by decide +kernel)

private def pw668 := cornerPower qLo qHi (1257017/33554432:ℚ) (54852400169,54852400174) (by decide +kernel)

private def pw669 := cornerPower qLo qHi (31248839/33554432:ℚ) (8933040257960,8933040257970) (by decide +kernel)

private def pt152 : CornerPoint qLo qHi := ⟨pw661,pw120,![pw666,pw667,pw668,pw669]⟩

private def gap81Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (9/256:ℚ) pw122.cert.values.hi

private theorem gap81 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((9/256:ℚ):ℝ) (gap81Cap:ℝ) :=
  momentBlendGap_rational_separated pw122 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001010100 : Fin 3 → ℚ := ![(8019/65536:ℚ), (38371/131072:ℚ), (-7853027/8388608:ℚ)]

private def mixed_11000000001010100 : ℚ := (-1463/256:ℚ)

private def form_11000000001010100 : CornerBilinear := cornerBilinearOf 2 shift_11000000001010100 mixed_11000000001010100

private theorem check_11000000001010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001010100) (cross:=mixed_11000000001010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001010100) (ps:=profiles) box_11000000001010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt144 pt124 pt151 pt152 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw121,pw121,pw77] (by decide +kernel) (gx:=gap81Cap) (gy:=gap72Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap81) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap72) hp (by decide +kernel) hx hy)

private def box_11000000001010101 : RayRectangle := box_1100000000101010.half false true

private def box_110000000010101010 : RayRectangle := box_11000000001010101.half true false

private def pw670 := cornerPower qLo qHi (7/256:ℚ) (33302640183,33302640187) (by decide +kernel)

private def pw671 := cornerPower qLo qHi (33418289/33554432:ℚ) (9935768444434,9935768444437) (by decide +kernel)

private def pw672 := cornerPower qLo qHi (1053647/33554432:ℚ) (41468141726,41468141731) (by decide +kernel)

private def pw673 := cornerPower qLo qHi (1315791/33554432:ℚ) (58972619844,58972619849) (by decide +kernel)

private def pw674 := cornerPower qLo qHi (31321137/33554432:ℚ) (8965819912295,8965819912304) (by decide +kernel)

private def pt153 : CornerPoint qLo qHi := ⟨pw661,pw670,![pw671,pw672,pw673,pw674]⟩

private def pw675 := cornerPower qLo qHi (16742299/16777216:ℚ) (9967033601842,9967033601845) (by decide +kernel)

private def pw676 := cornerPower qLo qHi (493669/16777216:ℚ) (37408665835,37408665839) (by decide +kernel)

private def pw677 := cornerPower qLo qHi (690277/16777216:ℚ) (63638952311,63638952316) (by decide +kernel)

private def pw678 := cornerPower qLo qHi (15628187/16777216:ℚ) (8936454531243,8936454531253) (by decide +kernel)

private def pt154 : CornerPoint qLo qHi := ⟨pw574,pw670,![pw675,pw676,pw677,pw678]⟩

private def pw679 := cornerPower (2-qHi) (2-qLo) (256/9:ℚ) (40129474075564,40129474076999) (by decide +kernel)

private def gap82Cap : ℚ := cornerBlendUpper qHi (9/256:ℚ) (5/128:ℚ) pw679.cert.values.hi

private theorem gap82 : MomentBlendGap criticalQ ((9/256:ℚ):ℝ) ((5/128:ℚ):ℝ) (gap82Cap:ℝ) :=
  momentBlendGap_rational_separated pw679 (B:=(9/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap83Cap : ℚ := cornerBlendUpper qHi (3/128:ℚ) (7/256:ℚ) pw583.cert.values.hi

private theorem gap83 : MomentBlendGap criticalQ ((3/128:ℚ):ℝ) ((7/256:ℚ):ℝ) (gap83Cap:ℝ) :=
  momentBlendGap_rational_separated pw583 (B:=(3/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010101010 : Fin 3 → ℚ := ![(9755/65536:ℚ), (18811/65536:ℚ), (-15717217/16777216:ℚ)]

private def mixed_110000000010101010 : ℚ := (-47/8:ℚ)

private def form_110000000010101010 : CornerBilinear := cornerBilinearOf 2 shift_110000000010101010 mixed_110000000010101010

private theorem check_110000000010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010101010) (cross:=mixed_110000000010101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010101010) (ps:=profiles) box_110000000010101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt151 pt153 pt146 pt154 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw121,pw121,pw77] (by decide +kernel) (gx:=gap82Cap) (gy:=gap83Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap82) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap83) hp (by decide +kernel) hx hy)

private def box_110000000010101011 : RayRectangle := box_11000000001010101.half true true

private theorem check_110000000010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010101011 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010101011) (main:=2) ![⟨(54036251293,54036251298),
    (1410801822968,1410801823021),
    (1500487660462,1500487660517)⟩,⟨(37150892412,37150892417),
    (1217925126736,1217925126785),
    (1316872427980,1316872428031)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8968120748267,8968120748277),
    (9582488958570,9582488958580),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010101 :=
  adaptiveCornerCheck_split box_11000000001010101 true check_110000000010101010 check_110000000010101011

private theorem check_1100000000101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101010 :=
  adaptiveCornerCheck_split box_1100000000101010 false check_11000000001010100 check_11000000001010101

private def box_1100000000101011 : RayRectangle := box_110000000010101.half false true

private theorem check_1100000000101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101011 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000101011) (main:=2) ![⟨(68170788409,68170788415),
    (1500487660462,1500487660517),
    (1669361864012,1669361864069)⟩,⟨(33302640183,33302640187),
    (1112907909340,1112907909388),
    (1316872427980,1316872428031)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8908720203670,8908720203680),
    (9535302314482,9535302314493),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010101 :=
  adaptiveCornerCheck_split box_110000000010101 false check_1100000000101010 check_1100000000101011

private theorem check_11000000001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010 :=
  adaptiveCornerCheck_split box_11000000001010 true check_110000000010100 check_110000000010101

private def box_11000000001011 : RayRectangle := box_1100000000101.half false true

private def box_110000000010110 : RayRectangle := box_11000000001011.half true false

private def box_1100000000101100 : RayRectangle := box_110000000010110.half false false

private def box_11000000001011000 : RayRectangle := box_1100000000101100.half true false

private def box_110000000010110000 : RayRectangle := box_11000000001011000.half false false

private def pw680 := cornerPower qLo qHi (13/256:ℚ) (88835878933,88835878939) (by decide +kernel)

private def pw681 := cornerPower qLo qHi (8367483/8388608:ℚ) (9960115358032,9960115358036) (by decide +kernel)

private def pw682 := cornerPower qLo qHi (152197/8388608:ℚ) (17383229373,17383229377) (by decide +kernel)

private def pw683 := cornerPower qLo qHi (447109/8388608:ℚ) (95918971432,95918971438) (by decide +kernel)

private def pw684 := cornerPower qLo qHi (7810427/8388608:ℚ) (8929809489428,8929809489438) (by decide +kernel)

private def pt155 : CornerPoint qLo qHi := ⟨pw680,pw134,![pw681,pw682,pw683,pw684]⟩

private def pw685 := cornerPower qLo qHi (33539867/33554432:ℚ) (9993121013689,9993121013692) (by decide +kernel)

private def pw686 := cornerPower qLo qHi (669925/33554432:ℚ) (20230269266,20230269270) (by decide +kernel)

private def pw687 := cornerPower qLo qHi (1718501/33554432:ℚ) (90042435667,90042435673) (by decide +kernel)

private def pw688 := cornerPower qLo qHi (31180571/33554432:ℚ) (8902128485944,8902128485954) (by decide +kernel)

private def pt156 : CornerPoint qLo qHi := ⟨pw680,pw641,![pw685,pw686,pw687,pw688]⟩

private def gap84Cap : ℚ := cornerBlendUpper qHi (3/64:ℚ) (13/256:ℚ) pw564.cert.values.hi

private theorem gap84 : MomentBlendGap criticalQ ((3/64:ℚ):ℝ) ((13/256:ℚ):ℝ) (gap84Cap:ℝ) :=
  momentBlendGap_rational_separated pw564 (B:=(3/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010110000 : Fin 3 → ℚ := ![(15581/65536:ℚ), (17857/65536:ℚ), (-15763561/16777216:ℚ)]

private def mixed_110000000010110000 : ℚ := (-107/16:ℚ)

private def form_110000000010110000 : CornerBilinear := cornerBilinearOf 2 shift_110000000010110000 mixed_110000000010110000

private theorem check_110000000010110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010110000) (cross:=mixed_110000000010110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010110000) (ps:=profiles) box_110000000010110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt138 pt148 pt155 pt156 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw122,pw121,pw77] (by decide +kernel) (gx:=gap84Cap) (gy:=gap78Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap84) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap78) hp (by decide +kernel) hx hy)

private def box_110000000010110001 : RayRectangle := box_11000000001011000.half false true

private theorem check_110000000010110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010110001 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010110001) (main:=2) ![⟨(94311922671,94311922676),
    (1749383462102,1749383462160),
    (1826887690105,1826887690165)⟩,⟨(16532833861,16532833865),
    (877914951986,877914952028),
    (1000325106974,1000325107019)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8908720203670,8908720203680),
    (9558916295062,9558916295072),
    (9606020550445,9606020550456)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001011000 :=
  adaptiveCornerCheck_split box_11000000001011000 false check_110000000010110000 check_110000000010110001

private def box_11000000001011001 : RayRectangle := box_1100000000101100.half true true

private theorem check_11000000001011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001011001 :=
  adaptiveCornerCheck_omitted (r:=box_11000000001011001) (main:=2) ![⟨(88835878933,88835878939),
    (1669361864012,1669361864069),
    (1826887690105,1826887690165)⟩,⟨(22723596135,22723596139),
    (1000325106974,1000325107019),
    (1112907909340,1112907909388)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8879074596922,8879074596932),
    (9535302314482,9535302314493),
    (9606020550445,9606020550456)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101100 :=
  adaptiveCornerCheck_split box_1100000000101100 true check_11000000001011000 check_11000000001011001

private def box_1100000000101101 : RayRectangle := box_110000000010110.half false true

private theorem check_1100000000101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101101 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000101101) (main:=2) ![⟨(111452677240,111452677246),
    (1826887690105,1826887690165),
    (1975308641971,1975308642033)⟩,⟨(19537599744,19537599748),
    (877914951986,877914952028),
    (1112907909340,1112907909388)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8790356821163,8790356821174),
    (9487949407744,9487949407756),
    (9582488958570,9582488958580)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010110 :=
  adaptiveCornerCheck_split box_110000000010110 false check_1100000000101100 check_1100000000101101

private def box_110000000010111 : RayRectangle := box_11000000001011.half true true

private theorem check_110000000010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010111 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010111) (main:=2) ![⟨(99907920551,99907920557),
    (1669361864012,1669361864069),
    (1975308641971,1975308642033)⟩,⟨(33302640183,33302640187),
    (1112907909340,1112907909388),
    (1316872427980,1316872428031)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8731394494868,8731394494879),
    (9440428223900,9440428223913),
    (9582488958570,9582488958580)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001011 :=
  adaptiveCornerCheck_split box_11000000001011 true check_110000000010110 check_110000000010111

private theorem check_1100000000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101 :=
  adaptiveCornerCheck_split box_1100000000101 false check_11000000001010 check_11000000001011

private theorem check_110000000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010 :=
  adaptiveCornerCheck_split box_110000000010 true check_1100000000100 check_1100000000101

private def box_110000000011 : RayRectangle := box_11000000001.half true true

private theorem check_110000000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000011 :=
  adaptiveCornerCheck_omitted (r:=box_110000000011) (main:=2) ![⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9248618931175,9248618931191),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001 :=
  adaptiveCornerCheck_split box_11000000001 true check_110000000010 check_110000000011

private theorem check_1100000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000 :=
  adaptiveCornerCheck_split box_1100000000 false check_11000000000 check_11000000001

private def box_1100000001 : RayRectangle := box_110000000.half true true

private theorem check_1100000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000001 :=
  adaptiveCornerCheck_omitted (r:=box_1100000001) (main:=2) ![⟨(41152263373,41152263377),
    (0,0),
    (1975308641971,1975308642033)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (8856253776909,8856253776931),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000 :=
  adaptiveCornerCheck_split box_110000000 true check_1100000000 check_1100000001

private def box_110000001 : RayRectangle := box_11000000.half false true

private def box_1100000010 : RayRectangle := box_110000001.half true false

private def box_11000000100 : RayRectangle := box_1100000010.half true false

private def box_110000001000 : RayRectangle := box_11000000100.half true false

private def box_1100000010000 : RayRectangle := box_110000001000.half false false

private def box_11000000100000 : RayRectangle := box_1100000010000.half true false

private def box_110000001000000 : RayRectangle := box_11000000100000.half false false

private def box_1100000010000000 : RayRectangle := box_110000001000000.half true false

private def box_11000000100000000 : RayRectangle := box_1100000010000000.half false false

private def pw689 := cornerPower qLo qHi (33390671/33554432:ℚ) (9922757061244,9922757061248) (by decide +kernel)

private def pw690 := cornerPower qLo qHi (294833/33554432:ℚ) (5508604998,5508605001) (by decide +kernel)

private def pw691 := cornerPower qLo qHi (2260913/33554432:ℚ) (139081784655,139081784662) (by decide +kernel)

private def pw692 := cornerPower qLo qHi (31162447/33554432:ℚ) (8893928577681,8893928577691) (by decide +kernel)

private def pt157 : CornerPoint qLo qHi := ⟨pw105,pw283,![pw689,pw690,pw691,pw692]⟩

private def pw693 := cornerPower qLo qHi (9/128:ℚ) (148795504765,148795504772) (by decide +kernel)

private def pw694 := cornerPower qLo qHi (33384721/33554432:ℚ) (9919954723130,9919954723134) (by decide +kernel)

private def pw695 := cornerPower qLo qHi (169711/33554432:ℚ) (2295423690,2295423693) (by decide +kernel)

private def pw696 := cornerPower qLo qHi (2529007/33554432:ℚ) (166113269327,166113269335) (by decide +kernel)

private def pw697 := cornerPower qLo qHi (31025425/33554432:ℚ) (8832025512321,8832025512331) (by decide +kernel)

private def pt158 : CornerPoint qLo qHi := ⟨pw693,pw3,![pw694,pw695,pw696,pw697]⟩

private def pw698 := cornerPower qLo qHi (33474359/33554432:ℚ) (9962203475144,9962203475148) (by decide +kernel)

private def pw699 := cornerPower qLo qHi (211145/33554432:ℚ) (3245110835,3245110838) (by decide +kernel)

private def pw700 := cornerPower qLo qHi (2439369/33554432:ℚ) (156878689175,156878689183) (by decide +kernel)

private def pw701 := cornerPower qLo qHi (30983991/33554432:ℚ) (8813338118981,8813338118991) (by decide +kernel)

private def pt159 : CornerPoint qLo qHi := ⟨pw693,pw283,![pw698,pw699,pw700,pw701]⟩

private def gap85Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (9/128:ℚ) pw121.cert.values.hi

private theorem gap85 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((9/128:ℚ):ℝ) (gap85Cap:ℝ) :=
  momentBlendGap_rational_separated pw121 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap86Cap : ℚ := 4*(pw627.cert.values.hi)

private theorem gap86 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/256:ℚ):ℝ) (gap86Cap:ℝ) :=
  momentBlendGap_rational_uniform pw627 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000100000000 : Fin 3 → ℚ := ![(821/2048:ℚ), (11169/32768:ℚ), (-15900753/16777216:ℚ)]

private def mixed_11000000100000000 : ℚ := (-645/64:ℚ)

private def form_11000000100000000 : CornerBilinear := cornerBilinearOf 2 shift_11000000100000000 mixed_11000000100000000

private theorem check_11000000100000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000100000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000100000000) (cross:=mixed_11000000100000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000100000000) (ps:=profiles) box_11000000100000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt54 pt157 pt158 pt159 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw122,pw108,pw77] (by decide +kernel) (gx:=gap85Cap) (gy:=gap86Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap85) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap86) hp (by decide +kernel) hx hy)

private def box_11000000100000001 : RayRectangle := box_1100000010000000.half false true

private theorem check_11000000100000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000100000001 :=
  adaptiveCornerCheck_omitted (r:=box_11000000100000001) (main:=2) ![⟨(162108753883,162108753890),
    (2116202734453,2116202734516),
    (2250731490695,2250731490759)⟩,⟨(508052633,508052636),
    (0,0),
    (390184423104,390184423130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8819892873693,8819892873704),
    (9511646768878,9511646768889),
    (9582488958570,9582488958580)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000010000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000010000000 :=
  adaptiveCornerCheck_split box_1100000010000000 false check_11000000100000000 check_11000000100000001

private def box_1100000010000001 : RayRectangle := box_110000001000000.half true true

private theorem check_1100000010000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000010000001 :=
  adaptiveCornerCheck_omitted (r:=box_1100000010000001) (main:=2) ![⟨(148795504765,148795504772),
    (1975308641971,1975308642033),
    (2250731490695,2250731490759)⟩,⟨(2898197679,2898197682),
    (390184423104,390184423130),
    (585276634656,585276634690)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8819892873693,8819892873704),
    (9487949407744,9487949407756),
    (9606020550445,9606020550456)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000001000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000001000000 :=
  adaptiveCornerCheck_split box_110000001000000 true check_1100000010000000 check_1100000010000001

private def box_110000001000001 : RayRectangle := box_11000000100000.half false true

private theorem check_110000001000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000001000001 :=
  adaptiveCornerCheck_omitted (r:=box_110000001000001) (main:=2) ![⟨(204512365231,204512365239),
    (2250731490695,2250731490759),
    (2504042796019,2504042796085)⟩,⟨(1524157901,1524157904),
    (0,0),
    (585276634656,585276634690)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8613909862781,8613909862792),
    (9392736706477,9392736706490),
    (9535302314482,9535302314493)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000100000 :=
  adaptiveCornerCheck_split box_11000000100000 false check_110000001000000 check_110000001000001

private def box_11000000100001 : RayRectangle := box_1100000010000.half true true

private theorem check_11000000100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000100001 :=
  adaptiveCornerCheck_omitted (r:=box_11000000100001) (main:=2) ![⟨(175838397709,175838397717),
    (1975308641971,1975308642033),
    (2504042796019,2504042796085)⟩,⟨(8694593040,8694593044),
    (585276634656,585276634690),
    (877914951986,877914952028)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8613909862781,8613909862792),
    (9344872755736,9344872755750),
    (9582488958570,9582488958580)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000010000 :=
  adaptiveCornerCheck_split box_1100000010000 true check_11000000100000 check_11000000100001

private def box_1100000010001 : RayRectangle := box_110000001000.half false true

private theorem check_1100000010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000010001 :=
  adaptiveCornerCheck_omitted (r:=box_1100000010001) (main:=2) ![⟨(299723761657,299723761667),
    (2504042796019,2504042796085),
    (2962962962958,2962962963027)⟩,⟨(4572473707,4572473710),
    (0,0),
    (877914951986,877914952028)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8207361466354,8207361466368),
    (9151649036351,9151649036368),
    (9440428223900,9440428223913)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000001000 :=
  adaptiveCornerCheck_split box_110000001000 false check_1100000010000 check_1100000010001

private def box_110000001001 : RayRectangle := box_11000000100.half true true

private theorem check_110000001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000001001 :=
  adaptiveCornerCheck_omitted (r:=box_110000001001) (main:=2) ![⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(26083779124,26083779128),
    (877914951986,877914952028),
    (1316872427980,1316872428031)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8207361466354,8207361466368),
    (9053944576526,9053944576545),
    (9535302314482,9535302314493)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000100 :=
  adaptiveCornerCheck_split box_11000000100 true check_110000001000 check_110000001001

private def box_11000000101 : RayRectangle := box_1100000010.half true true

private theorem check_11000000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000101 :=
  adaptiveCornerCheck_omitted (r:=box_11000000101) (main:=2) ![⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7864698390614,7864698390629),
    (8856253776909,8856253776931),
    (9440428223900,9440428223913)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000010 :=
  adaptiveCornerCheck_split box_1100000010 true check_11000000100 check_11000000101

private def box_1100000011 : RayRectangle := box_110000001.half true true

private theorem check_1100000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000011 :=
  adaptiveCornerCheck_omitted (r:=box_1100000011) (main:=2) ![⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7195706193738,7195706193757),
    (8451144436577,8451144436606),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000001 :=
  adaptiveCornerCheck_split box_110000001 true check_1100000010 check_1100000011

private theorem check_11000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000 :=
  adaptiveCornerCheck_split box_11000000 false check_110000000 check_110000001

private def box_11000001 : RayRectangle := box_1100000.half true true

private theorem check_11000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000001 :=
  adaptiveCornerCheck_omitted (r:=box_11000001) (main:=2) ![⟨(123456790122,123456790128),
    (0,0),
    (2962962962958,2962962963027)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (7596218781107,7596218781148),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000 :=
  adaptiveCornerCheck_split box_1100000 true check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half false true

private theorem check_1100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100001 :=
  adaptiveCornerCheck_omitted (r:=box_1100001) (main:=2) ![⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(370370370368,370370370380),
    (0,0),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (6666666666663,6666666666715),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000 :=
  adaptiveCornerCheck_split box_110000 false check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half true true

private theorem check_110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110001 :=
  adaptiveCornerCheck_omitted (r:=box_110001) (main:=2) ![⟨(370370370368,370370370380),
    (0,0),
    (4444444444440,4444444444509)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3333333333331,3333333333358),
    (4444444444440,4444444444509),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000 :=
  adaptiveCornerCheck_split box_11000 true check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half false true

private theorem check_11001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11001 :=
  adaptiveCornerCheck_omitted (r:=box_11001) (main:=2) ![⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(1111111111109,1111111111128),
    (0,0),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (0,0),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100 :=
  adaptiveCornerCheck_split box_1100 false check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half true true

private theorem check_1101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1101 :=
  adaptiveCornerCheck_omitted (r:=box_1101) (main:=2) ![⟨(1111111111109,1111111111128),
    (0,0),
    (6666666666663,6666666666715)⟩,⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(0,0),
    (6666666666663,6666666666715),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110 :=
  adaptiveCornerCheck_split box_110 true check_1100 check_1101

private def box_111 : RayRectangle := box_11.half false true

private def pw702 := cornerPower qLo qHi (18927727/16777216:ℚ) (12106484915317,12106484915336) (by decide +kernel)

private def pw703 := cornerPower qLo qHi (2150511/16777216:ℚ) (385417087561,385417087572) (by decide +kernel)

private def pw704 := cornerPower qLo qHi (6238097/16777216:ℚ) (2084455812123,2084455812148) (by decide +kernel)

private def pw705 := cornerPower qLo qHi (10539119/16777216:ℚ) (4785985353859,4785985353885) (by decide +kernel)

private def pt160 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw702,pw703,pw704,pw705]⟩

private def pw706 := cornerPower qLo qHi (51443683/33554432:ℚ) (19685242413543,19685242413636) (by decide +kernel)

private def pw707 := cornerPower qLo qHi (15665181/33554432:ℚ) (2990001893796,2990001893823) (by decide +kernel)

private def pw708 := cornerPower qLo qHi (1112035/33554432:ℚ) (45168915181,45168915185) (by decide +kernel)

private def pt161 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw706,pw707,pw708,pw708]⟩

private def pw709 := cornerPower qLo qHi (5619291/4194304:ℚ) (15897341436798,15897341436851) (by decide +kernel)

private def pw710 := cornerPower qLo qHi (1424987/4194304:ℚ) (1806724412971,1806724412994) (by decide +kernel)

private def pw711 := cornerPower qLo qHi (2769317/4194304:ℚ) (5179066607539,5179066607565) (by decide +kernel)

private def pt162 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw709,pw710,pw711,pw710]⟩

private def pw712 := cornerPower qLo qHi (64319673/33554432:ℚ) (28047928510561,28047928510759) (by decide +kernel)

private def pw713 := cornerPower qLo qHi (2789191/33554432:ℚ) (194003678955,194003678963) (by decide +kernel)

private def pt163 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw712,pw713,pw713,pw713]⟩

private def gap87Cap : ℚ := 4*(pw7.cert.values.hi)

private theorem gap87 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap87Cap:ℝ) :=
  momentBlendGap_rational_uniform pw7 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw714 := cornerPower (2-qHi) (2-qLo) (16/31:ℚ) (7599480737076,7599480737133) (by decide +kernel)

private def shift_111 : Fin 3 → ℚ := ![(644867/4194304:ℚ), (8966103/16777216:ℚ), (-3494841/4194304:ℚ)]

private def mixed_111 : ℚ := (-1444279/2097152:ℚ)

private def form_111 : CornerBilinear := cornerBilinearOf 2 shift_111 mixed_111

private theorem check_111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111) (cross:=mixed_111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111) (ps:=profiles) box_111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt160 pt161 pt162 pt163 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw714,pw32,pw31,pw79] (by decide +kernel) (gx:=gap6Cap) (gy:=gap87Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap87) hp (by decide +kernel) hx hy)

private theorem check_11 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11 :=
  adaptiveCornerCheck_split box_11 false check_110 check_111

private theorem check_1 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_split box_1 true check_10 check_11

private theorem check_root : AdaptiveCornerCheck 2 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 10 → Fin 4 → ℚ := ![![(2179/15840:ℚ), (2059/5280:ℚ), (1871/3960:ℚ), (0:ℚ)], ![(2179/16000:ℚ), (6177/16000:ℚ), (1871/4000:ℚ), (1/100:ℚ)], ![(133/990:ℚ), (173/440:ℚ), (1871/3960:ℚ), (0:ℚ)], ![(133/1000:ℚ), (1557/4000:ℚ), (1871/4000:ℚ), (1/100:ℚ)], ![(247/1980:ℚ), (173/440:ℚ), (1909/3960:ℚ), (0:ℚ)], ![(247/2000:ℚ), (1557/4000:ℚ), (1909/4000:ℚ), (1/100:ℚ)], ![(2179/15840:ℚ), (5999/15840:ℚ), (1277/2640:ℚ), (0:ℚ)], ![(2179/16000:ℚ), (5999/16000:ℚ), (3831/8000:ℚ), (1/100:ℚ)], ![(247/1980:ℚ), (3101/7920:ℚ), (1277/2640:ℚ), (0:ℚ)], ![(247/2000:ℚ), (3101/8000:ℚ), (3831/8000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 10 → Fin 3 → ℚ := ![![(1871/3960:ℚ), (2059/5280:ℚ), (2179/15840:ℚ)], ![(1937395441/4194304000:ℚ), (3295396141/8388608000:ℚ), (1218420977/8388608000:ℚ)], ![(1871/3960:ℚ), (173/440:ℚ), (133/990:ℚ)], ![(3876110747/8388608000:ℚ), (3320356039/8388608000:ℚ), (596070607/4194304000:ℚ)], ![(1909/3960:ℚ), (173/440:ℚ), (247/1980:ℚ)], ![(1980851259/4194304000:ℚ), (414196993/1048576000:ℚ), (556664769/4194304000:ℚ)], ![(1277/2640:ℚ), (5999/15840:ℚ), (2179/15840:ℚ)], ![(992209529/2097152000:ℚ), (1600554811/4194304000:ℚ), (609330131/4194304000:ℚ)], ![(1277/2640:ℚ), (3101/7920:ℚ), (247/1980:ℚ)], ![(994005829/2097152000:ℚ), (3299242381/8388608000:ℚ), (1113342303/8388608000:ℚ)]]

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


end HlawkaExplicitHighZeroBox11001100Ray2
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![x, y, 1]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 10 → Fin 4 → ℚ := ![![(2179/15840:ℚ), (2059/5280:ℚ), (1871/3960:ℚ), (0:ℚ)], ![(2179/16000:ℚ), (6177/16000:ℚ), (1871/4000:ℚ), (1/100:ℚ)], ![(133/990:ℚ), (173/440:ℚ), (1871/3960:ℚ), (0:ℚ)], ![(133/1000:ℚ), (1557/4000:ℚ), (1871/4000:ℚ), (1/100:ℚ)], ![(247/1980:ℚ), (173/440:ℚ), (1909/3960:ℚ), (0:ℚ)], ![(247/2000:ℚ), (1557/4000:ℚ), (1909/4000:ℚ), (1/100:ℚ)], ![(2179/15840:ℚ), (5999/15840:ℚ), (1277/2640:ℚ), (0:ℚ)], ![(2179/16000:ℚ), (5999/16000:ℚ), (3831/8000:ℚ), (1/100:ℚ)], ![(247/1980:ℚ), (3101/7920:ℚ), (1277/2640:ℚ), (0:ℚ)], ![(247/2000:ℚ), (3101/8000:ℚ), (3831/8000:ℚ), (1/100:ℚ)]]
      let A : Fin 10 → Fin 3 → ℚ := ![![(1871/3960:ℚ), (2059/5280:ℚ), (2179/15840:ℚ)], ![(1937395441/4194304000:ℚ), (3295396141/8388608000:ℚ), (1218420977/8388608000:ℚ)], ![(1871/3960:ℚ), (173/440:ℚ), (133/990:ℚ)], ![(3876110747/8388608000:ℚ), (3320356039/8388608000:ℚ), (596070607/4194304000:ℚ)], ![(1909/3960:ℚ), (173/440:ℚ), (247/1980:ℚ)], ![(1980851259/4194304000:ℚ), (414196993/1048576000:ℚ), (556664769/4194304000:ℚ)], ![(1277/2640:ℚ), (5999/15840:ℚ), (2179/15840:ℚ)], ![(992209529/2097152000:ℚ), (1600554811/4194304000:ℚ), (609330131/4194304000:ℚ)], ![(1277/2640:ℚ), (3101/7920:ℚ), (247/1980:ℚ)], ![(994005829/2097152000:ℚ), (3299242381/8388608000:ℚ), (1113342303/8388608000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 10,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox11001100Ray2.verified x y hx hy
  refine ⟨h,?_⟩
  intro j
  have Hj := H j
  fin_cases j <;> exact Hj


#print axioms solution

