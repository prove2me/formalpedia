-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g0_packKeep75_1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:10:00.225291+00:00
-- url     : https://prove2.me/submissions/a9c92123-0913-4dbc-95dc-1ee5890a816c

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
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 16000
set_option maxHeartbeats 45000000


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

namespace HlawkaExplicitZeroBox01010Ray2PackedKeep75_1P0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(31/240:ℚ), (209/480:ℚ), (209/480:ℚ), (0:ℚ)],![(209/480:ℚ), (209/480:ℚ), (31/240:ℚ)]⟩,
  ⟨![(1023/8000:ℚ), (6897/16000:ℚ), (6897/16000:ℚ), (1/100:ℚ)],![(1802234943/4194304000:ℚ), (454174677/1048576000:ℚ), (575370349/4194304000:ℚ)]⟩,
  ⟨![(1/10:ℚ), (9/20:ℚ), (9/20:ℚ), (0:ℚ)],![(9/20:ℚ), (9/20:ℚ), (1/10:ℚ)]⟩,
  ⟨![(99/1000:ℚ), (891/2000:ℚ), (891/2000:ℚ), (1/100:ℚ)],![(232685229/524288000:ℚ), (3756390879/8388608000:ℚ), (909253457/8388608000:ℚ)]⟩,
  ⟨![(31/240:ℚ), (499/1200:ℚ), (91/200:ℚ), (0:ℚ)],![(91/200:ℚ), (499/1200:ℚ), (31/240:ℚ)]⟩,
  ⟨![(1023/8000:ℚ), (16467/40000:ℚ), (9009/20000:ℚ), (1/100:ℚ)],![(18780999393/41943040000:ℚ), (2175908999/5242880000:ℚ), (1150953723/8388608000:ℚ)]⟩,
  ⟨![(137/1200:ℚ), (499/1200:ℚ), (47/100:ℚ), (0:ℚ)],![(47/100:ℚ), (499/1200:ℚ), (137/1200:ℚ)]⟩,
  ⟨![(4521/40000:ℚ), (16467/40000:ℚ), (4653/10000:ℚ), (1/100:ℚ)],![(9705881931/20971520000:ℚ), (4349371773/10485760000:ℚ), (2566894523/20971520000:ℚ)]⟩,
  ⟨![(1/10:ℚ), (43/100:ℚ), (47/100:ℚ), (0:ℚ)],![(47/100:ℚ), (43/100:ℚ), (1/10:ℚ)]⟩,
  ⟨![(99/1000:ℚ), (4257/10000:ℚ), (4653/10000:ℚ), (1/100:ℚ)],![(2427809839/5242880000:ℚ), (17972295103/41943040000:ℚ), (909653237/8388608000:ℚ)]⟩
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

private def box_0 : RayRectangle := ⟨⟨(-1:ℚ),(1:ℚ)⟩,⟨(-1:ℚ),(0:ℚ)⟩⟩

private def box_00 : RayRectangle := box_0.half false false

private def box_000 : RayRectangle := box_00.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw1,pw2]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (204021/1048576:ℚ) (746810591472,746810591489) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (320267/1048576:ℚ) (1526178308640,1526178308662) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (1776885/1048576:ℚ) (23070158163446,23070158163579) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw4,pw6]⟩

private def pw7 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (14527789/33554432:ℚ) (2653299648944,2653299648971) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (19026643/33554432:ℚ) (4068971986210,4068971986238) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (48082221/33554432:ℚ) (17685853683624,17685853683695) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (5644883/8388608:ℚ) (5337415922058,5337415922083) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (1450579/8388608:ℚ) (619474144718,619474144733) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (2743725/8388608:ℚ) (1701137930942,1701137930965) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (9839187/8388608:ℚ) (12876246015993,12876246016018) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw11,pw12,pw13,pw14]⟩

private def gap0Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap1Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw17 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def pw18 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def pw19 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def pw20 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def shift_000 : Fin 3 → ℚ := ![(-385355/8388608:ℚ), (336865/8388608:ℚ), (-13854059/16777216:ℚ)]

private def mixed_000 : ℚ := (-748533/4194304:ℚ)

private def form_000 : CornerBilinear := cornerBilinearOf 2 shift_000 mixed_000

private theorem check_000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000) (cross:=mixed_000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000) (ps:=profiles) box_000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw18,pw19,pw20] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half false false

private def pw21 := cornerPower qLo qHi (13407871/33554432:ℚ) (2336504815294,2336504815320) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (20146561/33554432:ℚ) (4455056260630,4455056260658) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (46962303/33554432:ℚ) (17037415864488,17037415864552) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw21,pw22,pw21,pw23]⟩

private def pw24 := cornerPower qLo qHi (1016389/2097152:ℚ) (3172622654508,3172622654535) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (32187/2097152:ℚ) (13333931159,13333931162) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (3113541/2097152:ℚ) (18707626134663,18707626134745) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw24,pw25,pw25,pw26]⟩

private def pw27 := cornerPower qLo qHi (11007989/16777216:ℚ) (5127822539922,5127822539948) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (5769227/16777216:ℚ) (1841652933120,1841652933144) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (2619381/16777216:ℚ) (526858638911,526858638925) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (19396597/16777216:ℚ) (12585242474534,12585242474557) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw27,pw28,pw29,pw30]⟩

private def gap2Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw31 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def pw32 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def pw33 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def pw34 := cornerPower (2-qHi) (2-qLo) (32/55:ℚ) (7986893704408,7986893704457) (by decide +kernel)

private def shift_0010 : Fin 3 → ℚ := ![(-219499/8388608:ℚ), (3760299/8388608:ℚ), (-13846869/16777216:ℚ)]

private def mixed_0010 : ℚ := (1125445/4194304:ℚ)

private def form_0010 : CornerBilinear := cornerBilinearOf 2 shift_0010 mixed_0010

private theorem check_0010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010) (cross:=mixed_0010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010) (ps:=profiles) box_0010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw31,pw32,pw33,pw34] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_0011 : RayRectangle := box_001.half false true

private def box_00110 : RayRectangle := box_0011.half true false

private def pw35 := cornerPower qLo qHi (9400805/16777216:ℚ) (3992960308788,3992960308816) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (3182107/16777216:ℚ) (717214339919,717214339935) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (1012197/16777216:ℚ) (116737339469,116737339476) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (21983717/16777216:ℚ) (15347754575988,15347754576035) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw35,pw36,pw37,pw38]⟩

private def pw39 := cornerPower qLo qHi (27088175/33554432:ℚ) (7122718919157,7122718919176) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (1922351/33554432:ℚ) (107549353272,107549353279) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (6466257/33554432:ℚ) (735526258036,735526258052) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (35476783/33554432:ℚ) (10923130482138,10923130482147) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw39,pw40,pw41,pw42]⟩

private def pw43 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw44 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw44.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw45 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw46 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def pw47 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def pw48 := cornerPower (2-qHi) (2-qLo) (2/3:ℚ) (8451144436543,8451144436583) (by decide +kernel)

private def shift_00110 : Fin 3 → ℚ := ![(-933607/4194304:ℚ), (-314339/4194304:ℚ), (-7409801/8388608:ℚ)]

private def mixed_00110 : ℚ := (-1969257/2097152:ℚ)

private def form_00110 : CornerBilinear := cornerBilinearOf 2 shift_00110 mixed_00110

private theorem check_00110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110) (cross:=mixed_00110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110) (ps:=profiles) box_00110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt7 pt3 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw46,pw47,pw48] (by decide +kernel) (gx:=gap2Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_00111 : RayRectangle := box_0011.half true true

private def box_001110 : RayRectangle := box_00111.half false false

private def pw49 := cornerPower qLo qHi (24453863/33554432:ℚ) (6056508371456,6056508371480) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (711961/33554432:ℚ) (22278823508,22278823512) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (41231079/33554432:ℚ) (13861627260402,13861627260435) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw49,pw50,pw50,pw51]⟩

private def pw52 := cornerPower qLo qHi (26829159/33554432:ℚ) (7015073950228,7015073950248) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (6725273/33554432:ℚ) (782767559043,782767559059) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (1663335/33554432:ℚ) (85504351125,85504351131) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (35217767/33554432:ℚ) (10797000264207,10797000264216) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw52,pw53,pw54,pw55]⟩

private def gap4Cap : ℚ := 4*(pw43.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw43 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw56 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def pw57 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def pw58 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (by decide +kernel)

private def shift_001110 : Fin 3 → ℚ := ![(-618877/4194304:ℚ), (83065/131072:ℚ), (-3716281/4194304:ℚ)]

private def mixed_001110 : ℚ := (26221/32768:ℚ)

private def form_001110 : CornerBilinear := cornerBilinearOf 2 shift_001110 mixed_001110

private theorem check_001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001110) (cross:=mixed_001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001110) (ps:=profiles) box_001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt6 pt9 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw56,pw57,pw58] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_001111 : RayRectangle := box_00111.half false true

private def box_0011110 : RayRectangle := box_001111.half true false

private def pw59 := cornerPower qLo qHi (12754125/16777216:ℚ) (6475595915347,6475595915369) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (1925939/16777216:ℚ) (323603062860,323603062871) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (171213/16777216:ℚ) (6983117682,6983117686) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (19045581/16777216:ℚ) (12226178930215,12226178930235) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw15,pw43,![pw59,pw60,pw61,pw62]⟩

private def pw63 := cornerPower qLo qHi (14849833/16777216:ℚ) (8241374322804,8241374322818) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (169769/16777216:ℚ) (6890001551,6890001554) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (1927383/16777216:ℚ) (323987700249,323987700259) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (16946985/16777216:ℚ) (10160856697614,10160856697618) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw7,pw43,![pw63,pw64,pw65,pw66]⟩

private def pw67 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw68 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw68.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw68 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw69 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw70 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (by decide +kernel)

private def shift_0011110 : Fin 3 → ℚ := ![(-194277/524288:ℚ), (-514339/2097152:ℚ), (-15533941/16777216:ℚ)]

private def mixed_0011110 : ℚ := (-97319/32768:ℚ)

private def form_0011110 : CornerBilinear := cornerBilinearOf 2 shift_0011110 mixed_0011110

private theorem check_0011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011110) (cross:=mixed_0011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011110) (ps:=profiles) box_0011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt11 pt8 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw69,pw68,pw46,pw70] (by decide +kernel) (gx:=gap4Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_0011111 : RayRectangle := box_001111.half true true

private def box_00111110 : RayRectangle := box_0011111.half false false

private def pw71 := cornerPower qLo qHi (28553257/33554432:ℚ) (7742893082902,7742893082919) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (806871/33554432:ℚ) (27166371796,27166371800) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (36941865/33554432:ℚ) (11646680996930,11646680996945) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw43,pw43,![pw71,pw72,pw72,pw73]⟩

private def pw74 := cornerPower qLo qHi (29609111/33554432:ℚ) (8201582680068,8201582680082) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (3945321/33554432:ℚ) (336133501169,336133501180) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (248983/33554432:ℚ) (4214006942,4214006945) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (33803415/33554432:ℚ) (10117863506165,10117863506169) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw43,pw7,![pw74,pw75,pw76,pw77]⟩

private def gap6Cap : ℚ := 4*(pw67.cert.values.hi)

private theorem gap6 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_uniform pw67 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw78 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def pw79 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private def shift_00111110 : Fin 3 → ℚ := ![(-42675/131072:ℚ), (1306353/2097152:ℚ), (-15611847/16777216:ℚ)]

private def mixed_00111110 : ℚ := (265055/262144:ℚ)

private def form_00111110 : CornerBilinear := cornerBilinearOf 2 shift_00111110 mixed_00111110

private theorem check_00111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111110) (cross:=mixed_00111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111110) (ps:=profiles) box_00111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt10 pt13 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw69,pw46,pw78,pw79] (by decide +kernel) (gx:=gap5Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_00111111 : RayRectangle := box_0011111.half false true

private def pw80 := cornerPower qLo qHi (16327363/16777216:ℚ) (9578364154678,9578364154684) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (449853/16777216:ℚ) (32284557261,32284557266) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw80,pw81,pw81,pw80]⟩

private def pw82 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw83 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def shift_00111111 : Fin 3 → ℚ := ![(-948463/2097152:ℚ), (-214477/524288:ℚ), (-7938755/8388608:ℚ)]

private def mixed_00111111 : ℚ := (-949603/131072:ℚ)

private def form_00111111 : CornerBilinear := cornerBilinearOf 2 shift_00111111 mixed_00111111

private theorem check_00111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111111) (cross:=mixed_00111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111111) (ps:=profiles) box_00111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt14 pt12 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw68,pw68,pw83] (by decide +kernel) (gx:=gap6Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_0011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0011111 :=
  adaptiveCornerCheck_split box_0011111 false check_00111110 check_00111111

private theorem check_001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_001111 :=
  adaptiveCornerCheck_split box_001111 true check_0011110 check_0011111

private theorem check_00111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00111 :=
  adaptiveCornerCheck_split box_00111 false check_001110 check_001111

private theorem check_0011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0011 :=
  adaptiveCornerCheck_split box_0011 true check_00110 check_00111

private theorem check_001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_split box_001 false check_0010 check_0011

private theorem check_00 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 true check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half false false

private def box_0100 : RayRectangle := box_010.half true false

private def box_01000 : RayRectangle := box_0100.half false false

private def pw84 := cornerPower qLo qHi (18274731/33554432:ℚ) (3817070151742,3817070151770) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (23668309/33554432:ℚ) (5751050305486,5751050305511) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (43440555/33554432:ℚ) (15057274584760,15057274584804) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw84,pw84,pw85,pw86]⟩

private def pw87 := cornerPower qLo qHi (26219927/33554432:ℚ) (6764276187302,6764276187323) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (9442711/33554432:ℚ) (1340402833736,1340402833757) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (15723113/33554432:ℚ) (3007546467273,3007546467301) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (34608535/33554432:ℚ) (10502466743948,10502466743955) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw87,pw88,pw89,pw90]⟩

private def gap7Cap : ℚ := 4*(pw43.cert.values.hi)

private theorem gap7 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_uniform pw43 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw91 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def pw92 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def pw93 := cornerPower (2-qHi) (2-qLo) (16/23:ℚ) (8601750288023,8601750288059) (by decide +kernel)

private def shift_01000 : Fin 3 → ℚ := ![(82557/524288:ℚ), (336865/8388608:ℚ), (-13854059/16777216:ℚ)]

private def mixed_01000 : ℚ := (106547/2097152:ℚ)

private def form_01000 : CornerBilinear := cornerBilinearOf 2 shift_01000 mixed_01000

private theorem check_01000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01000) (cross:=mixed_01000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01000) (ps:=profiles) box_01000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt3 pt16 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw91,pw92,pw93] (by decide +kernel) (gx:=gap7Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_01001 : RayRectangle := box_0100.half false true

private def pw94 := cornerPower qLo qHi (22034301/33554432:ℚ) (5134588294944,5134588294970) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (28297347/33554432:ℚ) (7633191601609,7633191601626) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (38811517/33554432:ℚ) (12594665310052,12594665310074) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw94,pw94,pw95,pw96]⟩

private def pw97 := cornerPower qLo qHi (30329431/33554432:ℚ) (8520065311935,8520065311947) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (13552215/33554432:ℚ) (2376498175528,2376498175554) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (20002217/33554432:ℚ) (4404571761134,4404571761161) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw97,pw98,pw99,pw97]⟩

private def gap8Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw44.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw100 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def shift_01001 : Fin 3 → ℚ := ![(-132567/2097152:ℚ), (396673/4194304:ℚ), (-12928469/16777216:ℚ)]

private def mixed_01001 : ℚ := (-174967/1048576:ℚ)

private def form_01001 : CornerBilinear := cornerBilinearOf 2 shift_01001 mixed_01001

private theorem check_01001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01001) (cross:=mixed_01001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01001) (ps:=profiles) box_01001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt17 pt18 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw69,pw17,pw100,pw58] (by decide +kernel) (gx:=gap8Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private theorem check_0100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0100 :=
  adaptiveCornerCheck_split box_0100 false check_01000 check_01001

private def box_0101 : RayRectangle := box_010.half true true

private def box_01010 : RayRectangle := box_0101.half false false

private def box_010100 : RayRectangle := box_01010.half true false

private def pw101 := cornerPower qLo qHi (15401701/16777216:ℚ) (8732060349045,8732060349056) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (2818789/16777216:ℚ) (591830284147,591830284161) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (5569819/16777216:ℚ) (1741786972753,1741786972776) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw101,pw102,pw103,pw101]⟩

private def pw104 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw105 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def pw106 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def pw107 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private def shift_010100 : Fin 3 → ℚ := ![(404245/4194304:ℚ), (-314339/4194304:ℚ), (-7409801/8388608:ℚ)]

private def mixed_010100 : ℚ := (-4677/65536:ℚ)

private def form_010100 : CornerBilinear := cornerBilinearOf 2 shift_010100 mixed_010100

private theorem check_010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010100) (cross:=mixed_010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010100) (ps:=profiles) box_010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt8 pt17 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw104,pw105,pw106,pw107] (by decide +kernel) (gx:=gap7Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_010101 : RayRectangle := box_01010.half true true

private def box_0101010 : RayRectangle := box_010101.half false false

private def box_01010100 : RayRectangle := box_0101010.half true false

private def pw108 := cornerPower qLo qHi (28752339/33554432:ℚ) (7828632886704,7828632886720) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (3586515/33554432:ℚ) (288987454227,288987454237) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (8996397/33554432:ℚ) (1241385332151,1241385332172) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (32946643/33554432:ℚ) (9714432255478,9714432255483) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw43,pw15,![pw108,pw109,pw110,pw111]⟩

private def pw112 := cornerPower qLo qHi (979553/1048576:ℚ) (8976964955072,8976964955081) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (62049/1048576:ℚ) (113208703924,113208703930) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (200095/1048576:ℚ) (724161693704,724161693720) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw43,pw43,![pw112,pw113,pw114,pw112]⟩

private def gap9Cap : ℚ := 4*(pw67.cert.values.hi)

private theorem gap9 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_uniform pw67 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw115 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def pw116 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def shift_01010100 : Fin 3 → ℚ := ![(58657/262144:ℚ), (-514339/2097152:ℚ), (-15533941/16777216:ℚ)]

private def mixed_01010100 : ℚ := (9067/131072:ℚ)

private def form_01010100 : CornerBilinear := cornerBilinearOf 2 shift_01010100 mixed_01010100

private theorem check_01010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01010100) (cross:=mixed_01010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01010100) (ps:=profiles) box_01010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt12 pt21 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw104,pw68,pw115,pw116] (by decide +kernel) (gx:=gap9Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_01010101 : RayRectangle := box_0101010.half true true

private def box_010101010 : RayRectangle := box_01010101.half false false

private def box_0101010100 : RayRectangle := box_010101010.half true false

private def pw117 := cornerPower qLo qHi (31387331/33554432:ℚ) (8995870875591,8995870875601) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (69949/33554432:ℚ) (563333591,563333594) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (2167101/33554432:ℚ) (130046748404,130046748410) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (33484483/33554432:ℚ) (9966979347159,9966979347163) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw7,pw67,![pw117,pw118,pw119,pw120]⟩

private def pw121 := cornerPower qLo qHi (30364691/33554432:ℚ) (8535769937440,8535769937452) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (1004563/33554432:ℚ) (38448321912,38448321916) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (5286893/33554432:ℚ) (534551241458,534551241472) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (32461843/33554432:ℚ) (9488846913814,9488846913821) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw67,pw43,![pw121,pw122,pw123,pw124]⟩

private def pw125 := cornerPower qLo qHi (15943945/16777216:ℚ) (9224314843942,9224314843950) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (215305/16777216:ℚ) (10041085707,10041085710) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (1881847/16777216:ℚ) (311939755441,311939755452) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw67,pw67,![pw125,pw126,pw127,pw125]⟩

private def pw128 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def gap10Cap : ℚ := 4*(pw128.cert.values.hi)

private theorem gap10 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_uniform pw128 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap11Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw78.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw78 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw129 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw130 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def pw131 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def pw132 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def shift_0101010100 : Fin 3 → ℚ := ![(712483/1048576:ℚ), (-639089/1048576:ℚ), (-4074445/4194304:ℚ)]

private def mixed_0101010100 : ℚ := (82233/32768:ℚ)

private def form_0101010100 : CornerBilinear := cornerBilinearOf 2 shift_0101010100 mixed_0101010100

private theorem check_0101010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101010100) (cross:=mixed_0101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101010100) (ps:=profiles) box_0101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt23 pt24 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw129,pw130,pw131,pw132] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_0101010101 : RayRectangle := box_010101010.half true true

private def box_01010101010 : RayRectangle := box_0101010101.half false false

private def pw133 := cornerPower qLo qHi (31512799/33554432:ℚ) (9052933005568,9052933005577) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (55519/33554432:ℚ) (390598624,390598627) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (3090209/33554432:ℚ) (228221212942,228221212951) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (32561375/33554432:ℚ) (9535001102185,9535001102191) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw128,pw67,![pw133,pw134,pw135,pw136]⟩

private def pw137 := cornerPower qLo qHi (33248183/33554432:ℚ) (9855728207946,9855728207950) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (306249/33554432:ℚ) (5850476978,5850476981) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (1354825/33554432:ℚ) (61769426026,61769426031) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (32199607/33554432:ℚ) (9367641205017,9367641205024) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw128,pw7,![pw137,pw138,pw139,pw140]⟩

private def pw141 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def gap12Cap : ℚ := 4*(pw141.cert.values.hi)

private theorem gap12 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_uniform pw141 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap13Cap : ℚ := 4*(pw128.cert.values.hi)

private theorem gap13 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_uniform pw128 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw142 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def shift_01010101010 : Fin 3 → ℚ := ![(-69169/524288:ℚ), (-218819/1048576:ℚ), (-7938755/8388608:ℚ)]

private def mixed_01010101010 : ℚ := (-467989/32768:ℚ)

private def form_01010101010 : CornerBilinear := cornerBilinearOf 2 shift_01010101010 mixed_01010101010

private theorem check_01010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01010101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01010101010) (cross:=mixed_01010101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01010101010) (ps:=profiles) box_01010101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt15 pt26 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw130,pw142,pw82] (by decide +kernel) (gx:=gap12Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_01010101011 : RayRectangle := box_0101010101.half false true

private def box_010101010110 : RayRectangle := box_01010101011.half true false

private def pw143 := cornerPower qLo qHi (16211007/16777216:ℚ) (9470400890376,9470400890382) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (41921/16777216:ℚ) (750707384,750707387) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (1090497/16777216:ℚ) (131370627176,131370627183) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw128,pw128,![pw143,pw144,pw145,pw143]⟩

private def pw146 := cornerPower qLo qHi (16316587/16777216:ℚ) (9568346454726,9568346454732) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (63659/16777216:ℚ) (1455551403,1455551406) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (1509205/16777216:ℚ) (219874133596,219874133605) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (15792299/16777216:ℚ) (9085646650591,9085646650600) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw67,pw128,![pw146,pw147,pw148,pw149]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw130.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw130 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap15Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw130.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw130 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_010101010110 : Fin 3 → ℚ := ![(477059/524288:ℚ), (-274429/262144:ℚ), (-515837/524288:ℚ)]

private def mixed_010101010110 : ℚ := (163931/16384:ℚ)

private def form_010101010110 : CornerBilinear := cornerBilinearOf 2 shift_010101010110 mixed_010101010110

private theorem check_010101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010101010110) (cross:=mixed_010101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010101010110) (ps:=profiles) box_010101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt28 pt25 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw130,pw68,pw82] (by decide +kernel) (gx:=gap14Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_010101010111 : RayRectangle := box_01010101011.half true true

private def box_0101010101110 : RayRectangle := box_010101010111.half true false

private def pw150 := cornerPower qLo qHi (16418929/16777216:ℚ) (9663642694880,9663642694885) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (96143/16777216:ℚ) (2797870034,2797870037) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (882575/16777216:ℚ) (93947071131,93947071136) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (16156785/16777216:ℚ) (9420244343690,9420244343697) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw128,pw141,![pw150,pw151,pw152,pw153]⟩

private def pw154 := cornerPower qLo qHi (16526725/16777216:ℚ) (9764393858951,9764393858956) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (11653/16777216:ℚ) (98682745,98682748) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (1299067/16777216:ℚ) (173367081263,173367081271) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (15740293/16777216:ℚ) (9038270013217,9038270013226) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw67,pw141,![pw154,pw155,pw156,pw157]⟩

private def pw158 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def pw159 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap16Cap : ℚ := cornerBlendUpper qHi (-1/32:ℚ) (-1/64:ℚ) pw159.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw159 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0101010101110 : Fin 3 → ℚ := ![(38033/65536:ℚ), (-37317/65536:ℚ), (-8128231/8388608:ℚ)]

private def mixed_0101010101110 : ℚ := (-277/512:ℚ)

private def form_0101010101110 : CornerBilinear := cornerBilinearOf 2 shift_0101010101110 mixed_0101010101110

private theorem check_0101010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101010101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101010101110) (cross:=mixed_0101010101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101010101110) (ps:=profiles) box_0101010101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt30 pt29 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw130,pw142,pw129] (by decide +kernel) (gx:=gap14Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_0101010101111 : RayRectangle := box_010101010111.half true true

private def box_01010101011110 : RayRectangle := box_0101010101111.half true false

private def pw160 := cornerPower qLo qHi (33080759/33554432:ℚ) (9777183495536,9777183495540) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (211529/33554432:ℚ) (3254469843,3254469846) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (1522249/33554432:ℚ) (74297914523,74297914528) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (32294327/33554432:ℚ) (9411354516034,9411354516041) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw128,pw158,![pw160,pw161,pw162,pw163]⟩

private def pw164 := cornerPower qLo qHi (16646137/16777216:ℚ) (9876451470363,9876451470366) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (7/16777216:ℚ) (772,775) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (1179655/16777216:ℚ) (148796904208,148796904215) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (15728633/16777216:ℚ) (9027660488573,9027660488582) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw67,pw158,![pw164,pw165,pw166,pw167]⟩

private def pw168 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def pw169 := cornerPower (2-qHi) (2-qLo) (128:ℚ) (74915409236218,74915409240096) (by decide +kernel)

private def gap17Cap : ℚ := cornerBlendUpper qHi (-1/64:ℚ) (-1/128:ℚ) pw169.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((-1/128:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw169 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01010101011110 : Fin 3 → ℚ := ![(158425/262144:ℚ), (-57953/65536:ℚ), (-8169503/8388608:ℚ)]

private def mixed_01010101011110 : ℚ := (4077/4096:ℚ)

private def form_01010101011110 : CornerBilinear := cornerBilinearOf 2 shift_01010101011110 mixed_01010101011110

private theorem check_01010101011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01010101011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01010101011110) (cross:=mixed_01010101011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01010101011110) (ps:=profiles) box_01010101011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt32 pt31 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw130,pw142,pw129] (by decide +kernel) (gx:=gap14Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_01010101011111 : RayRectangle := box_0101010101111.half true true

private def box_010101010111110 : RayRectangle := box_01010101011111.half false false

private def pw170 := cornerPower qLo qHi (3/64:ℚ) (78251337374,78251337380) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (33222049/33554432:ℚ) (9843452520719,9843452520723) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (70239/33554432:ℚ) (567039776,567039779) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (1905247/33554432:ℚ) (106036632596,106036632602) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (31911329/33554432:ℚ) (9235063638274,9235063638282) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw170,pw158,![pw171,pw172,pw173,pw174]⟩

private def pw175 := cornerPower qLo qHi (33415931/33554432:ℚ) (9934657298553,9934657298557) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (138501/33554432:ℚ) (1663331039,1663331042) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (1711365/33554432:ℚ) (89450542678,89450542684) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (31843067/33554432:ℚ) (9203772517512,9203772517520) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw170,pw7,![pw175,pw176,pw177,pw178]⟩

private def gap18Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (3/64:ℚ) pw130.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((3/64:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw130 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap19Cap : ℚ := 4*(pw168.cert.values.hi)

private theorem gap19 : MomentBlendGap criticalQ ((-1/128:ℚ):ℝ) ((0:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_uniform pw168 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_010101010111110 : Fin 3 → ℚ := ![(23599/65536:ℚ), (4141/32768:ℚ), (-16135471/16777216:ℚ)]

private def mixed_010101010111110 : ℚ := (-13229/1024:ℚ)

private def form_010101010111110 : CornerBilinear := cornerBilinearOf 2 shift_010101010111110 mixed_010101010111110

private theorem check_010101010111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010101010111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010101010111110) (cross:=mixed_010101010111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010101010111110) (ps:=profiles) box_010101010111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt27 pt34 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw130,pw78,pw129] (by decide +kernel) (gx:=gap18Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_010101010111111 : RayRectangle := box_01010101011111.half false true

private def box_0101010101111110 : RayRectangle := box_010101010111111.half true false

private def pw179 := cornerPower qLo qHi (33321013/33554432:ℚ) (9889967767833,9889967767837) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (102347/33554432:ℚ) (1029792721,1029792724) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (1806283/33554432:ℚ) (97440497216,97440497222) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (31879221/33554432:ℚ) (9220340533442,9220340533450) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw170,pw168,![pw179,pw180,pw181,pw182]⟩

private def pw183 := cornerPower qLo qHi (8353749/8388608:ℚ) (9934216716936,9934216716939) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (2091/8388608:ℚ) (19446782,19446785) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (559147/8388608:ℚ) (136717567252,136717567258) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (7862229/8388608:ℚ) (9023862741911,9023862741921) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw67,pw168,![pw183,pw184,pw185,pw186]⟩

private def pw187 := cornerPower (2-qHi) (2-qLo) (64/3:ℚ) (35613053098947,35613053100112) (by decide +kernel)

private def gap20Cap : ℚ := cornerBlendUpper qHi (3/64:ℚ) (1/16:ℚ) pw187.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((3/64:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw187 (B:=(3/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw188 := cornerPower qLo qHi (1/512:ℚ) (508052633,508052636) (by decide +kernel)

private def pw189 := cornerPower (2-qHi) (2-qLo) (256:ℚ) (99887212314924,99887212320832) (by decide +kernel)

private def gap21Cap : ℚ := cornerBlendUpper qHi (-1/128:ℚ) (-1/256:ℚ) pw189.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((-1/128:ℚ):ℝ) ((-1/256:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw189 (B:=(1/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0101010101111110 : Fin 3 → ℚ := ![(144403/262144:ℚ), (18923/32768:ℚ), (-8144769/8388608:ℚ)]

private def mixed_0101010101111110 : ℚ := (-11879/512:ℚ)

private def form_0101010101111110 : CornerBilinear := cornerBilinearOf 2 shift_0101010101111110 mixed_0101010101111110

private theorem check_0101010101111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101010101111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101010101111110) (cross:=mixed_0101010101111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101010101111110) (ps:=profiles) box_0101010101111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt36 pt33 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw130,pw142,pw129] (by decide +kernel) (gx:=gap20Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_0101010101111111 : RayRectangle := box_010101010111111.half true true

private def box_01010101011111110 : RayRectangle := box_0101010101111111.half false false

private def pw190 := cornerPower qLo qHi (7/128:ℚ) (99907920551,99907920557) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (33377499/33554432:ℚ) (9916553689438,9916553689441) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (45861/33554432:ℚ) (288523910,288523913) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (2011941/33554432:ℚ) (115601217443,115601217449) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (31673563/33554432:ℚ) (9126241988941,9126241988949) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw190,pw168,![pw191,pw192,pw193,pw194]⟩

private def pw195 := cornerPower qLo qHi (16740259/16777216:ℚ) (9965108806719,9965108806722) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (36957/16777216:ℚ) (614777388,614777391) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (954461/16777216:ℚ) (106360991522,106360991529) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (15822755/16777216:ℚ) (9113434003316,9113434003325) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw190,pw7,![pw195,pw196,pw197,pw198]⟩

private def gap22Cap : ℚ := cornerBlendUpper qHi (3/64:ℚ) (7/128:ℚ) pw187.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((3/64:ℚ):ℝ) ((7/128:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw187 (B:=(3/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap23Cap : ℚ := 4*(pw188.cert.values.hi)

private theorem gap23 : MomentBlendGap criticalQ ((-1/256:ℚ):ℝ) ((0:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_uniform pw188 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01010101011111110 : Fin 3 → ℚ := ![(66485/131072:ℚ), (2403/8192:ℚ), (-16251193/16777216:ℚ)]

private def mixed_01010101011111110 : ℚ := (-8101/512:ℚ)

private def form_01010101011111110 : CornerBilinear := cornerBilinearOf 2 shift_01010101011111110 mixed_01010101011111110

private theorem check_01010101011111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01010101011111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01010101011111110) (cross:=mixed_01010101011111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01010101011111110) (ps:=profiles) box_01010101011111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt35 pt38 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw130,pw78,pw129] (by decide +kernel) (gx:=gap22Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private def box_01010101011111111 : RayRectangle := box_0101010101111111.half false true

private theorem check_01010101011111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01010101011111111 :=
  adaptiveCornerCheck_omitted (r:=box_01010101011111111) (main:=2) ![⟨(111452677240,111452677246),
    (1826887690105,1826887690165),
    (1975308641971,1975308642033)⟩,⟨(508052633,508052636),
    (390184423104,390184423130),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9117258399952,9117258399961),
    (9629511313651,9629511313660),
    (9699741024425,9699741024433)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0101010101111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101010101111111 :=
  adaptiveCornerCheck_split box_0101010101111111 false check_01010101011111110 check_01010101011111111

private theorem check_010101010111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010101010111111 :=
  adaptiveCornerCheck_split box_010101010111111 true check_0101010101111110 check_0101010101111111

private theorem check_01010101011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01010101011111 :=
  adaptiveCornerCheck_split box_01010101011111 false check_010101010111110 check_010101010111111

private theorem check_0101010101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101010101111 :=
  adaptiveCornerCheck_split box_0101010101111 true check_01010101011110 check_01010101011111

private theorem check_010101010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010101010111 :=
  adaptiveCornerCheck_split box_010101010111 true check_0101010101110 check_0101010101111

private theorem check_01010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01010101011 :=
  adaptiveCornerCheck_split box_01010101011 true check_010101010110 check_010101010111

private theorem check_0101010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101010101 :=
  adaptiveCornerCheck_split box_0101010101 false check_01010101010 check_01010101011

private theorem check_010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010101010 :=
  adaptiveCornerCheck_split box_010101010 true check_0101010100 check_0101010101

private def box_010101011 : RayRectangle := box_01010101.half false true

private def box_0101010110 : RayRectangle := box_010101011.half true false

private def pw199 := cornerPower qLo qHi (32582681/33554432:ℚ) (9544891688236,9544891688242) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (1125401/33554432:ℚ) (46032416880,46032416885) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (5166055/33554432:ℚ) (515316381872,515316381885) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (30485529/33554432:ℚ) (8589671490534,8589671490546) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw43,pw67,![pw199,pw200,pw201,pw202]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw78.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw78 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0101010110 : Fin 3 → ℚ := ![(639999/1048576:ℚ), (-760837/1048576:ℚ), (-1014081/1048576:ℚ)]

private def mixed_0101010110 : ℚ := (143107/32768:ℚ)

private def form_0101010110 : CornerBilinear := cornerBilinearOf 2 shift_0101010110 mixed_0101010110

private theorem check_0101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101010110) (cross:=mixed_0101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101010110) (ps:=profiles) box_0101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt25 pt22 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw78,pw46,pw129] (by decide +kernel) (gx:=gap24Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_0101010111 : RayRectangle := box_010101011.half true true

private def box_01010101110 : RayRectangle := box_0101010111.half true false

private def pw203 := cornerPower qLo qHi (33237489/33554432:ℚ) (9850704329606,9850704329610) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (731633/33554432:ℚ) (23262349874,23262349878) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (4511247/33554432:ℚ) (415699231475,415699231487) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (30091761/33554432:ℚ) (8414487075399,8414487075411) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw43,pw128,![pw203,pw204,pw205,pw206]⟩

private def shift_01010101110 : Fin 3 → ℚ := ![(534737/1048576:ℚ), (-19467/32768:ℚ), (-16087403/16777216:ℚ)]

private def mixed_01010101110 : ℚ := (22619/8192:ℚ)

private def form_01010101110 : CornerBilinear := cornerBilinearOf 2 shift_01010101110 mixed_01010101110

private theorem check_01010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01010101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01010101110) (cross:=mixed_01010101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01010101110) (ps:=profiles) box_01010101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt29 pt40 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw78,pw57,pw129] (by decide +kernel) (gx:=gap24Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_01010101111 : RayRectangle := box_0101010111.half true true

private def box_010101011110 : RayRectangle := box_01010101111.half true false

private def box_0101010111100 : RayRectangle := box_010101011110.half false false

private def pw207 := cornerPower qLo qHi (3/32:ℚ) (234754012125,234754012134) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (32909339/33554432:ℚ) (9697004687751,9697004687756) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (403483/33554432:ℚ) (9057147175,9057147179) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (3790821/33554432:ℚ) (315510763509,315510763520) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (30812187/33554432:ℚ) (8736007784393,8736007784404) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw207,pw128,![pw208,pw209,pw210,pw211]⟩

private def pw212 := cornerPower qLo qHi (33275035/33554432:ℚ) (9868347035206,9868347035210) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (244891/33554432:ℚ) (4104766680,4104766683) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (3425125/33554432:ℚ) (268649304822,268649304831) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (30653595/33554432:ℚ) (8664847774302,8664847774314) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw207,pw141,![pw212,pw213,pw214,pw215]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (3/32:ℚ) pw78.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((3/32:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw78 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0101010111100 : Fin 3 → ℚ := ![(357283/524288:ℚ), (-66823/65536:ℚ), (-4090625/4194304:ℚ)]

private def mixed_0101010111100 : ℚ := (13645/2048:ℚ)

private def form_0101010111100 : CornerBilinear := cornerBilinearOf 2 shift_0101010111100 mixed_0101010111100

private theorem check_0101010111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101010111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101010111100) (cross:=mixed_0101010111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101010111100) (ps:=profiles) box_0101010111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt31 pt42 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw130,pw68,pw129] (by decide +kernel) (gx:=gap25Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_0101010111101 : RayRectangle := box_010101011110.half false true

private theorem check_0101010111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101010111101 :=
  adaptiveCornerCheck_omitted (r:=box_0101010111101) (main:=2) ![⟨(299723761657,299723761667),
    (2504042796019,2504042796085),
    (2962962962958,2962962963027)⟩,⟨(26083779124,26083779128),
    (1316872427980,1316872428031),
    (877914951986,877914952028)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8672578755516,8672578755527),
    (9344872755736,9344872755750),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_010101011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010101011110 :=
  adaptiveCornerCheck_split box_010101011110 false check_0101010111100 check_0101010111101

private def box_010101011111 : RayRectangle := box_01010101111.half true true

private theorem check_010101011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010101011111 :=
  adaptiveCornerCheck_omitted (r:=box_010101011111) (main:=2) ![⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(4572473707,4572473710),
    (877914951986,877914952028),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8672578755516,8672578755527),
    (9248618931175,9248618931191),
    (9723070854223,9723070854231)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01010101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01010101111 :=
  adaptiveCornerCheck_split box_01010101111 true check_010101011110 check_010101011111

private theorem check_0101010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101010111 :=
  adaptiveCornerCheck_split box_0101010111 true check_01010101110 check_01010101111

private theorem check_010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010101011 :=
  adaptiveCornerCheck_split box_010101011 true check_0101010110 check_0101010111

private theorem check_01010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01010101 :=
  adaptiveCornerCheck_split box_01010101 false check_010101010 check_010101011

private theorem check_0101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101010 :=
  adaptiveCornerCheck_split box_0101010 true check_01010100 check_01010101

private def box_0101011 : RayRectangle := box_010101.half false true

private def box_01010110 : RayRectangle := box_0101011.half true false

private def pw216 := cornerPower qLo qHi (33016113/33554432:ℚ) (9746917805140,9746917805145) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (3655985/33554432:ℚ) (297909605460,297909605470) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (8926927/33554432:ℚ) (1226226307597,1226226307617) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (28821809/33554432:ℚ) (7858633886911,7858633886926) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw15,pw43,![pw216,pw217,pw218,pw219]⟩

private def gap26Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw68.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw68 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01010110 : Fin 3 → ℚ := ![(807381/2097152:ℚ), (-876851/2097152:ℚ), (-7936033/8388608:ℚ)]

private def mixed_01010110 : ℚ := (190323/131072:ℚ)

private def form_01010110 : CornerBilinear := cornerBilinearOf 2 shift_01010110 mixed_01010110

private theorem check_01010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01010110) (cross:=mixed_01010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01010110) (ps:=profiles) box_01010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt22 pt20 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw131,pw47,pw82] (by decide +kernel) (gx:=gap26Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_01010111 : RayRectangle := box_0101011.half true true

private def box_010101110 : RayRectangle := box_01010111.half true false

private def box_0101011100 : RayRectangle := box_010101110.half false false

private def pw220 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (16084455/16777216:ℚ) (9353490649989,9353490649996) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (1404391/16777216:ℚ) (196167880612,196167880621) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (3838489/16777216:ℚ) (965466171992,965466172010) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (15035879/16777216:ℚ) (8405623484193,8405623484206) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw220,pw43,![pw221,pw222,pw223,pw224]⟩

private def pw225 := cornerPower qLo qHi (16677731/16777216:ℚ) (9906178535280,9906178535283) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (949091/16777216:ℚ) (105414096874,105414096881) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (3245213/16777216:ℚ) (739888373572,739888373588) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (14580579/16777216:ℚ) (8005791241600,8005791241614) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw220,pw67,![pw225,pw226,pw227,pw228]⟩

private def gap27Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (3/16:ℚ) pw68.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw68 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0101011100 : Fin 3 → ℚ := ![(81557/262144:ℚ), (-289275/1048576:ℚ), (-7798877/8388608:ℚ)]

private def mixed_0101011100 : ℚ := (50433/65536:ℚ)

private def form_0101011100 : CornerBilinear := cornerBilinearOf 2 shift_0101011100 mixed_0101011100

private theorem check_0101011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101011100) (cross:=mixed_0101011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101011100) (ps:=profiles) box_0101011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt40 pt45 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw142,pw44,pw104] (by decide +kernel) (gx:=gap27Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_0101011101 : RayRectangle := box_010101110.half false true

private theorem check_0101011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101011101 :=
  adaptiveCornerCheck_omitted (r:=box_0101011101) (main:=2) ![⟨(899171284973,899171284991),
    (3756064194031,3756064194101),
    (4444444444440,4444444444509)⟩,⟨(234754012125,234754012134),
    (2962962962958,2962962963027),
    (1975308641971,1975308642033)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (8856253776909,8856253776931),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010101110 :=
  adaptiveCornerCheck_split box_010101110 false check_0101011100 check_0101011101

private def box_010101111 : RayRectangle := box_01010111.half true true

private theorem check_010101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010101111 :=
  adaptiveCornerCheck_omitted (r:=box_010101111) (main:=2) ![⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(41152263373,41152263377),
    (1975308641971,1975308642033),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01010111 :=
  adaptiveCornerCheck_split box_01010111 true check_010101110 check_010101111

private theorem check_0101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101011 :=
  adaptiveCornerCheck_split box_0101011 true check_01010110 check_01010111

private theorem check_010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010101 :=
  adaptiveCornerCheck_split box_010101 false check_0101010 check_0101011

private theorem check_01010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01010 :=
  adaptiveCornerCheck_split box_01010 true check_010100 check_010101

private def box_01011 : RayRectangle := box_0101.half false true

private def box_010110 : RayRectangle := box_01011.half true false

private def box_0101100 : RayRectangle := box_010110.half false false

private def pw229 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (3558901/4194304:ℚ) (7707658057650,7707658057667) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (1461749/4194304:ℚ) (1881155143861,1881155143885) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (2208267/4194304:ℚ) (3617564282041,3617564282068) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (4083189/4194304:ℚ) (9583379105286,9583379105292) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw229,pw3,![pw230,pw231,pw232,pw233]⟩

private def pw234 := cornerPower qLo qHi (16299515/16777216:ℚ) (9552483721471,9552483721477) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (3716603/16777216:ℚ) (917329152231,917329152249) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (6769157/16777216:ℚ) (2372635734097,2372635734123) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (14202363/16777216:ℚ) (7679151629149,7679151629165) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw229,pw15,![pw234,pw235,pw236,pw237]⟩

private def gap28Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw44.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw238 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def shift_0101100 : Fin 3 → ℚ := ![(757177/2097152:ℚ), (-1300477/4194304:ℚ), (-15929711/16777216:ℚ)]

private def mixed_0101100 : ℚ := (455653/524288:ℚ)

private def form_0101100 : CornerBilinear := cornerBilinearOf 2 shift_0101100 mixed_0101100

private theorem check_0101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101100) (cross:=mixed_0101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101100) (ps:=profiles) box_0101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt20 pt47 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw56,pw238,pw116] (by decide +kernel) (gx:=gap28Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_0101101 : RayRectangle := box_010110.half false true

private def box_01011010 : RayRectangle := box_0101101.half true false

private def pw239 := cornerPower qLo qHi (3813619/4194304:ℚ) (8600134145500,8600134145512) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (1192179/4194304:ℚ) (1361776275692,1361776275714) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (1953549/4194304:ℚ) (2978880108339,2978880108366) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw229,pw229,![pw239,pw240,pw241,pw239]⟩

private def pw242 := cornerPower qLo qHi (32349951/33554432:ℚ) (9437059999759,9437059999765) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (11378431/33554432:ℚ) (1801335494582,1801335494606) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (17981697/33554432:ℚ) (3720516213566,3720516213594) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (28155647/33554432:ℚ) (7572697601257,7572697601274) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw3,pw229,![pw242,pw243,pw244,pw245]⟩

private def gap29Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw56.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw56 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap30Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-3/8:ℚ) pw56.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw56 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01011010 : Fin 3 → ℚ := ![(307825/2097152:ℚ), (967/262144:ℚ), (-14476987/16777216:ℚ)]

private def mixed_01011010 : ℚ := (2153/32768:ℚ)

private def form_01011010 : CornerBilinear := cornerBilinearOf 2 shift_01011010 mixed_01011010

private theorem check_01011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01011010) (cross:=mixed_01011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01011010) (ps:=profiles) box_01011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt49 pt19 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw129,pw33,pw32,pw82] (by decide +kernel) (gx:=gap29Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private def box_01011011 : RayRectangle := box_0101101.half true true

private def box_010110110 : RayRectangle := box_01011011.half true false

private def pw246 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (31546733/33554432:ℚ) (9068388863414,9068388863423) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (8478061/33554432:ℚ) (1129948986745,1129948986764) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (14590611/33554432:ℚ) (2671507811931,2671507811958) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (29449581/33554432:ℚ) (8131655144781,8131655144795) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw229,pw246,![pw247,pw248,pw249,pw250]⟩

private def pw251 := cornerPower qLo qHi (33376275/33554432:ℚ) (9915977317634,9915977317637) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (10307603/33554432:ℚ) (1540141316472,1540141316494) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (16955373/33554432:ℚ) (3389609632360,3389609632387) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (27084819/33554432:ℚ) (7121320326428,7121320326448) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw3,pw246,![pw251,pw252,pw253,pw254]⟩

private def gap31Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-5/16:ℚ) pw105.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-5/16:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw105 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_010110110 : Fin 3 → ℚ := ![(324895/2097152:ℚ), (-2947/131072:ℚ), (-14641651/16777216:ℚ)]

private def mixed_010110110 : ℚ := (11457/131072:ℚ)

private def form_010110110 : CornerBilinear := cornerBilinearOf 2 shift_010110110 mixed_010110110

private theorem check_010110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010110110) (cross:=mixed_010110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010110110) (ps:=profiles) box_010110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt51 pt50 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw47,pw91,pw104] (by decide +kernel) (gx:=gap29Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private def box_010110111 : RayRectangle := box_01011011.half true true

private theorem check_010110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010110111 :=
  adaptiveCornerCheck_omitted (r:=box_010110111) (main:=2) ![⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(1339159542896,1339159542917),
    (5064145854069,5064145854135),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01011011 :=
  adaptiveCornerCheck_split box_01011011 true check_010110110 check_010110111

private theorem check_0101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101101 :=
  adaptiveCornerCheck_split box_0101101 true check_01011010 check_01011011

private theorem check_010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010110 :=
  adaptiveCornerCheck_split box_010110 false check_0101100 check_0101101

private def box_010111 : RayRectangle := box_01011.half true true

private def box_0101110 : RayRectangle := box_010111.half true false

private def box_01011100 : RayRectangle := box_0101110.half false false

private def box_010111000 : RayRectangle := box_01011100.half true false

private def box_0101110000 : RayRectangle := box_010111000.half false false

private def pw255 := cornerPower qLo qHi (31896551/33554432:ℚ) (9228286118034,9228286118042) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (4633575/33554432:ℚ) (433706406309,433706406321) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (10046489/33554432:ℚ) (1478763586126,1478763586148) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (29799399/33554432:ℚ) (8285281153728,8285281153742) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw15,pw220,![pw255,pw256,pw257,pw258]⟩

private def pw259 := cornerPower qLo qHi (31698153/33554432:ℚ) (9137474353058,9137474353067) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (6532329/33554432:ℚ) (747473724579,747473724595) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (12342039/33554432:ℚ) (2049042514638,2049042514663) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (29601001/33554432:ℚ) (8198022455847,8198022455861) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw246,pw15,![pw259,pw260,pw261,pw262]⟩

private def pw263 := cornerPower qLo qHi (32777919/33554432:ℚ) (9635700369078,9635700369083) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (5514943/33554432:ℚ) (571555434716,571555434730) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (11262273/33554432:ℚ) (1772276550327,1772276550350) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (28583615/33554432:ℚ) (7755945013837,7755945013853) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw246,pw220,![pw263,pw264,pw265,pw266]⟩

private def gap32Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (5/16:ℚ) pw44.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((5/16:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap33Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-3/16:ℚ) pw131.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-3/16:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw131 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0101110000 : Fin 3 → ℚ := ![(207357/1048576:ℚ), (-98105/1048576:ℚ), (-7516953/8388608:ℚ)]

private def mixed_0101110000 : ℚ := (13383/65536:ℚ)

private def form_0101110000 : CornerBilinear := cornerBilinearOf 2 shift_0101110000 mixed_0101110000

private theorem check_0101110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101110000) (cross:=mixed_0101110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101110000) (ps:=profiles) box_0101110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt53 pt54 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw46,pw56,pw104] (by decide +kernel) (gx:=gap32Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private def box_0101110001 : RayRectangle := box_010111000.half false true

private theorem check_0101110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101110001 :=
  adaptiveCornerCheck_omitted (r:=box_0101110001) (main:=2) ![⟨(1840611287094,1840611287117),
    (5064145854069,5064145854135),
    (5634096291049,5634096291111)⟩,⟨(899171284973,899171284991),
    (4444444444440,4444444444509),
    (3756064194031,3756064194101)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (8856253776909,8856253776931),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_010111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010111000 :=
  adaptiveCornerCheck_split box_010111000 false check_0101110000 check_0101110001

private def box_010111001 : RayRectangle := box_01011100.half true true

private theorem check_010111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010111001 :=
  adaptiveCornerCheck_omitted (r:=box_010111001) (main:=2) ![⟨(1582545579396,1582545579418),
    (4444444444440,4444444444509),
    (5634096291049,5634096291111)⟩,⟨(527515193131,527515193144),
    (3756064194031,3756064194101),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01011100 :=
  adaptiveCornerCheck_split box_01011100 true check_010111000 check_010111001

private def box_01011101 : RayRectangle := box_0101110.half false true

private theorem check_01011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01011101 :=
  adaptiveCornerCheck_omitted (r:=box_01011101) (main:=2) ![⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(704262036380,704262036395),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (7596218781107,7596218781148),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101110 :=
  adaptiveCornerCheck_split box_0101110 false check_01011100 check_01011101

private def box_0101111 : RayRectangle := box_010111.half true true

private theorem check_0101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101111 :=
  adaptiveCornerCheck_omitted (r:=box_0101111) (main:=2) ![⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(123456790122,123456790128),
    (2962962962958,2962962963027),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (6666666666663,6666666666715),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010111 :=
  adaptiveCornerCheck_split box_010111 true check_0101110 check_0101111

private theorem check_01011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01011 :=
  adaptiveCornerCheck_split box_01011 true check_010110 check_010111

private theorem check_0101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101 :=
  adaptiveCornerCheck_split box_0101 false check_01010 check_01011

private theorem check_010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_split box_010 true check_0100 check_0101

private def box_011 : RayRectangle := box_01.half false true

private def box_0110 : RayRectangle := box_011.half true false

private def box_01100 : RayRectangle := box_0110.half false false

private def box_011000 : RayRectangle := box_01100.half true false

private def pw267 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (12956331/16777216:ℚ) (6639069248389,6639069248410) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (8762027/16777216:ℚ) (3571558883506,3571558883534) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (12209493/16777216:ℚ) (6042823153408,6042823153431) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (17150635/16777216:ℚ) (10355062639750,10355062639755) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw3,pw267,![pw268,pw269,pw270,pw271]⟩

private def pw272 := cornerPower qLo qHi (26355573/33554432:ℚ) (6819824645740,6819824645760) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (32364683/33554432:ℚ) (9443872423109,9443872423116) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (34744181/33554432:ℚ) (10567784519591,10567784519598) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw267,pw0,![pw272,pw272,pw273,pw274]⟩

private def pw275 := cornerPower qLo qHi (15077389/16777216:ℚ) (8442433265427,8442433265439) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (10883085/16777216:ℚ) (5035910083202,5035910083228) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (14282739/16777216:ℚ) (7748146328483,7748146328499) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw267,pw267,![pw275,pw276,pw277,pw275]⟩

private def gap34Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw16.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw278 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap35Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw278.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw278 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011000 : Fin 3 → ℚ := ![(23707/524288:ℚ), (157631/4194304:ℚ), (-12761233/16777216:ℚ)]

private def mixed_011000 : ℚ := (19789/262144:ℚ)

private def form_011000 : CornerBilinear := cornerBilinearOf 2 shift_011000 mixed_011000

private theorem check_011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011000) (cross:=mixed_011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011000) (ps:=profiles) box_011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt56 pt57 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw69,pw45,pw129,pw107] (by decide +kernel) (gx:=gap34Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private def box_011001 : RayRectangle := box_01100.half true true

private def box_0110010 : RayRectangle := box_011001.half false false

private def pw279 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (883627/1048576:ℚ) (7624094213498,7624094213514) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (621483/1048576:ℚ) (4364585675226,4364585675253) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (820309/1048576:ℚ) (6776531100771,6776531100792) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (1014699/1048576:ℚ) (9492796822012,9492796822019) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw279,pw267,![pw280,pw281,pw282,pw283]⟩

private def pw284 := cornerPower qLo qHi (32191897/33554432:ℚ) (9364086343969,9364086343976) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (15414681/33554432:ℚ) (2914575689450,2914575689477) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (22334055/33554432:ℚ) (5245738864354,5245738864380) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (27997593/33554432:ℚ) (7505431634207,7505431634224) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw279,pw3,![pw284,pw285,pw286,pw287]⟩

private def gap36Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw16.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap37Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110010 : Fin 3 → ℚ := ![(618279/1048576:ℚ), (-2226209/4194304:ℚ), (-18943377/16777216:ℚ)]

private def mixed_0110010 : ℚ := (62617/65536:ℚ)

private def form_0110010 : CornerBilinear := cornerBilinearOf 2 shift_0110010 mixed_0110010

private theorem check_0110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110010) (cross:=mixed_0110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110010) (ps:=profiles) box_0110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt56 pt19 pt59 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw129,pw19,pw45,pw132] (by decide +kernel) (gx:=gap36Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private def box_0110011 : RayRectangle := box_011001.half false true

private def box_01100110 : RayRectangle := box_0110011.half true false

private def pw288 := cornerPower qLo qHi (7554697/8388608:ℚ) (8470854817486,8470854817499) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (4408969/8388608:ℚ) (3607748047618,3607748047646) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (6076791/8388608:ℚ) (5999022955865,5999022955889) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw279,pw279,![pw288,pw289,pw290,pw288]⟩

private def pw291 := cornerPower qLo qHi (16046167/16777216:ℚ) (9318225440813,9318225440820) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (9754711/16777216:ℚ) (4233822354442,4233822354469) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (13313961/16777216:ℚ) (6931859792657,6931859792677) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (13949015/16777216:ℚ) (7463172579760,7463172579778) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw267,pw279,![pw291,pw292,pw293,pw294]⟩

private def gap38Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw32.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap39Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-5/8:ℚ) pw32.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw295 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def shift_01100110 : Fin 3 → ℚ := ![(124723/1048576:ℚ), (32147/524288:ℚ), (-6958331/8388608:ℚ)]

private def mixed_01100110 : ℚ := (323/16384:ℚ)

private def form_01100110 : CornerBilinear := cornerBilinearOf 2 shift_01100110 mixed_01100110

private theorem check_01100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100110) (cross:=mixed_01100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100110) (ps:=profiles) box_01100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt59 pt61 pt58 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw129,pw31,pw295,pw129] (by decide +kernel) (gx:=gap38Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel) hx hy)

private def box_01100111 : RayRectangle := box_0110011.half true true

private def box_011001110 : RayRectangle := box_01100111.half true false

private def pw296 := cornerPower qLo qHi (9/16:ℚ) (4017478628693,4017478628721) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (31201365/33554432:ℚ) (8911539827164,8911539827174) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (16521301/33554432:ℚ) (3253105041643,3253105041671) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (23324587/33554432:ℚ) (5619238623612,5619238623636) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (29104213/33554432:ℚ) (7981026950545,7981026950561) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw279,pw296,![pw297,pw298,pw299,pw300]⟩

private def pw301 := cornerPower qLo qHi (16535673/16777216:ℚ) (9772774403098,9772774403103) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (9195641/16777216:ℚ) (3855726675250,3855726675278) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (12824455/16777216:ℚ) (6532283509508,6532283509530) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (13389945/16777216:ℚ) (6994666697323,6994666697342) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw267,pw296,![pw301,pw302,pw303,pw304]⟩

private def gap40Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-9/16:ℚ) pw91.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-9/16:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw91 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011001110 : Fin 3 → ℚ := ![(32407/262144:ℚ), (24087/524288:ℚ), (-7038931/8388608:ℚ)]

private def mixed_011001110 : ℚ := (3565/131072:ℚ)

private def form_011001110 : CornerBilinear := cornerBilinearOf 2 shift_011001110 mixed_011001110

private theorem check_011001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011001110) (cross:=mixed_011001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011001110) (ps:=profiles) box_011001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt61 pt63 pt62 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw19,pw45,pw69] (by decide +kernel) (gx:=gap38Cap) (gy:=gap40Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel) hx hy)

private def box_011001111 : RayRectangle := box_01100111.half true true

private theorem check_011001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011001111 :=
  adaptiveCornerCheck_omitted (r:=box_011001111) (main:=2) ![⟨(5521833861285,5521833861310),
    (7596218781107,7596218781148),
    (8451144436577,8451144436606)⟩,⟨(3669518874201,3669518874229),
    (7142184228789,7142184228836),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01100111 :=
  adaptiveCornerCheck_split box_01100111 true check_011001110 check_011001111

private theorem check_0110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110011 :=
  adaptiveCornerCheck_split box_0110011 true check_01100110 check_01100111

private theorem check_011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011001 :=
  adaptiveCornerCheck_split box_011001 false check_0110010 check_0110011

private theorem check_01100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_split box_01100 true check_011000 check_011001

private def box_01101 : RayRectangle := box_0110.half false true

private def box_011010 : RayRectangle := box_01101.half true false

private def box_0110100 : RayRectangle := box_011010.half false false

private def pw305 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (14119057/16777216:ℚ) (7607882477442,7607882477459) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (17338223/16777216:ℚ) (10535149323701,10535149323708) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (16216209/16777216:ℚ) (9475218021483,9475218021489) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw305,pw0,![pw306,pw306,pw307,pw308]⟩

private def pw309 := cornerPower qLo qHi (8008505/8388608:ℚ) (9291403339112,9291403339119) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (5911353/8388608:ℚ) (5742234650315,5742234650339) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (7720135/8388608:ℚ) (8766743877727,8766743877738) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (6959929/8388608:ℚ) (7438462388724,7438462388741) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw305,pw267,![pw309,pw310,pw311,pw312]⟩

private def gap41Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw278.cert.values.hi

private theorem gap41 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_separated pw278 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110100 : Fin 3 → ℚ := ![(227807/2097152:ℚ), (375305/4194304:ℚ), (-13559107/16777216:ℚ)]

private def mixed_0110100 : ℚ := (3299/524288:ℚ)

private def form_0110100 : CornerBilinear := cornerBilinearOf 2 shift_0110100 mixed_0110100

private theorem check_0110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110100) (cross:=mixed_0110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110100) (ps:=profiles) box_0110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt57 pt58 pt65 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw129,pw100,pw116,pw116] (by decide +kernel) (gx:=gap41Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private def box_0110101 : RayRectangle := box_011010.half false true

private def box_01101010 : RayRectangle := box_0110101.half true false

private def pw313 := cornerPower qLo qHi (30124729/33554432:ℚ) (8429103150224,8429103150237) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (25930425/33554432:ℚ) (6646283936016,6646283936038) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (32789831/33554432:ℚ) (9641251120037,9641251120042) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw305,pw305,![pw313,pw314,pw315,pw313]⟩

private def pw316 := cornerPower qLo qHi (30120655/33554432:ℚ) (8427296470972,8427296470985) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (36988209/33554432:ℚ) (11669847216345,11669847216360) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw316,pw316,pw317,pw316]⟩

private def pw318 := cornerPower qLo qHi (8001643/8388608:ℚ) (9278788238966,9278788238973) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (6953067/8388608:ℚ) (7426841942733,7426841942751) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (8775573/8388608:ℚ) (10740943067529,10740943067537) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw0,pw305,![pw318,pw319,pw320,pw319]⟩

private def gap42Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw295.cert.values.hi

private theorem gap42 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_separated pw295 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap43Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw295.cert.values.hi

private theorem gap43 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_separated pw295 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01101010 : Fin 3 → ℚ := ![(220195/2097152:ℚ), (205651/2097152:ℚ), (-13415119/16777216:ℚ)]

private def mixed_01101010 : ℚ := (349/131072:ℚ)

private def form_01101010 : CornerBilinear := cornerBilinearOf 2 shift_01101010 mixed_01101010

private theorem check_01101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101010) (cross:=mixed_01101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101010) (ps:=profiles) box_01101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt65 pt67 pt68 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw129,pw69,pw83,pw129] (by decide +kernel) (gx:=gap42Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel) hx hy)

private def box_01101011 : RayRectangle := box_0110101.half true true

private def box_011010110 : RayRectangle := box_01101011.half false false

private def pw321 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (31065639/33554432:ℚ) (8850176632088,8850176632098) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (26871335/33554432:ℚ) (7032560702916,7032560702935) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (33946073/33554432:ℚ) (10185624346706,10185624346711) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (28968487/33554432:ℚ) (7922116573008,7922116573023) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw321,pw305,![pw322,pw323,pw324,pw325]⟩

private def pw326 := cornerPower qLo qHi (16486903/16777216:ℚ) (9727129447257,9727129447262) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (12292599/16777216:ℚ) (6108144715090,6108144715113) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (16018953/16777216:ℚ) (9293189855757,9293189855765) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (13341175/16777216:ℚ) (6954330324312,6954330324332) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw321,pw267,![pw326,pw327,pw328,pw329]⟩

private def gap44Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw295.cert.values.hi

private theorem gap44 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_separated pw295 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap45Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw278.cert.values.hi

private theorem gap45 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_separated pw278 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011010110 : Fin 3 → ℚ := ![(57767/524288:ℚ), (172125/2097152:ℚ), (-6824981/8388608:ℚ)]

private def mixed_011010110 : ℚ := (281/32768:ℚ)

private def form_011010110 : CornerBilinear := cornerBilinearOf 2 shift_011010110 mixed_011010110

private theorem check_011010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010110) (cross:=mixed_011010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010110) (ps:=profiles) box_011010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt67 pt66 pt70 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw45,pw132,pw69] (by decide +kernel) (gx:=gap44Cap) (gy:=gap45Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel) hx hy)

private def box_011010111 : RayRectangle := box_01101011.half false true

private theorem check_011010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010111 :=
  adaptiveCornerCheck_omitted (r:=box_011010111) (main:=2) ![⟨(9509246078619,9509246078626),
    (9629511313651,9629511313660),
    (10000000000000,10000000000000)⟩,⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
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

private def box_0110110 : RayRectangle := box_011011.half true false

private def box_01101100 : RayRectangle := box_0110110.half false false

private def box_011011000 : RayRectangle := box_01101100.half false false

private def pw330 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (7773585/8388608:ℚ) (8863139616266,8863139616276) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (5676433/8388608:ℚ) (5384775004419,5384775004445) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (7430767/8388608:ℚ) (8251669174801,8251669174815) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (7249297/8388608:ℚ) (7934560494159,7934560494174) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw330,pw267,![pw331,pw332,pw333,pw334]⟩

private def pw335 := cornerPower qLo qHi (33029603/33554432:ℚ) (9753230636630,9753230636634) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (20446691/33554432:ℚ) (4560705165533,4560705165560) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (27787805/33554432:ℚ) (7416490885062,7416490885080) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (26738147/33554432:ℚ) (6977393895066,6977393895086) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw330,pw279,![pw335,pw336,pw337,pw338]⟩

private def gap46Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (13/16:ℚ) pw278.cert.values.hi

private theorem gap46 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((13/16:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentBlendGap_rational_separated pw278 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011011000 : Fin 3 → ℚ := ![(30693/262144:ℚ), (8255/131072:ℚ), (-6946625/8388608:ℚ)]

private def mixed_011011000 : ℚ := (2293/131072:ℚ)

private def form_011011000 : CornerBilinear := cornerBilinearOf 2 shift_011011000 mixed_011011000

private theorem check_011011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011011000) (cross:=mixed_011011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011011000) (ps:=profiles) box_011011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt58 pt62 pt72 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw17,pw69,pw69] (by decide +kernel) (gx:=gap46Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel) hx hy)

private def box_011011001 : RayRectangle := box_01101100.half false true

private theorem check_011011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011011001 :=
  adaptiveCornerCheck_omitted (r:=box_011011001) (main:=2) ![⟨(7639265736443,7639265736460),
    (8856253776909,8856253776931),
    (9248618931175,9248618931191)⟩,⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101100 :=
  adaptiveCornerCheck_split box_01101100 false check_011011000 check_011011001

private def box_01101101 : RayRectangle := box_0110110.half false true

private theorem check_01101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101101 :=
  adaptiveCornerCheck_omitted (r:=box_01101101) (main:=2) ![⟨(9027666856548,9027666856557),
    (9248618931175,9248618931191),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (7596218781107,7596218781148),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110110 :=
  adaptiveCornerCheck_split box_0110110 false check_01101100 check_01101101

private def box_0110111 : RayRectangle := box_011011.half true true

private theorem check_0110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110111 :=
  adaptiveCornerCheck_omitted (r:=box_0110111) (main:=2) ![⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (6666666666663,6666666666715),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011011 :=
  adaptiveCornerCheck_split box_011011 true check_0110110 check_0110111

private theorem check_01101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101 :=
  adaptiveCornerCheck_split box_01101 true check_011010 check_011011

private theorem check_0110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_split box_0110 false check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half true true

private def box_01110 : RayRectangle := box_0111.half true false

private def box_011100 : RayRectangle := box_01110.half false false

private def box_0111000 : RayRectangle := box_011100.half true false

private def box_01110000 : RayRectangle := box_0111000.half false false

private def box_011100000 : RayRectangle := box_01110000.half true false

private def pw339 := cornerPower qLo qHi (7/16:ℚ) (2697513854924,2697513854951) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (3916827/4194304:ℚ) (8971936142377,8971936142387) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (1557531/4194304:ℚ) (2080234777484,2080234777509) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (2374629/4194304:ℚ) (4058939771376,4058939771403) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (3654683/4194304:ℚ) (8039019632344,8039019632359) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw3,pw339,![pw340,pw341,pw342,pw343]⟩

private def pw344 := cornerPower qLo qHi (16595411/16777216:ℚ) (9828791950439,9828791950443) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (7158227/16777216:ℚ) (2592385006034,2592385006060) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (10667565/16777216:ℚ) (4878764290109,4878764290135) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (13449683/16777216:ℚ) (7044191628973,7044191628992) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw279,pw339,![pw344,pw345,pw346,pw347]⟩

private def gap47Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-7/16:ℚ) pw18.cert.values.hi

private theorem gap47 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-7/16:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011100000 : Fin 3 → ℚ := ![(142383/1048576:ℚ), (18351/1048576:ℚ), (-14344151/16777216:ℚ)]

private def mixed_011100000 : ℚ := (1565/32768:ℚ)

private def form_011100000 : CornerBilinear := cornerBilinearOf 2 shift_011100000 mixed_011100000

private theorem check_011100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011100000) (cross:=mixed_011100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011100000) (ps:=profiles) box_011100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt74 pt60 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw106,pw17,pw69] (by decide +kernel) (gx:=gap36Cap) (gy:=gap47Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel) hx hy)

private def box_011100001 : RayRectangle := box_01110000.half true true

private theorem check_011100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011100001 :=
  adaptiveCornerCheck_omitted (r:=box_011100001) (main:=2) ![⟨(4017478628693,4017478628721),
    (6666666666663,6666666666715),
    (7596218781107,7596218781148)⟩,⟨(2398568731244,2398568731270),
    (6165745954114,6165745954171),
    (5634096291049,5634096291111)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01110000 :=
  adaptiveCornerCheck_split box_01110000 true check_011100000 check_011100001

private def box_01110001 : RayRectangle := box_0111000.half false true

private theorem check_01110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01110001 :=
  adaptiveCornerCheck_omitted (r:=box_01110001) (main:=2) ![⟨(5521833861285,5521833861310),
    (7596218781107,7596218781148),
    (8451144436577,8451144436606)⟩,⟨(2697513854924,2697513854951),
    (6666666666663,6666666666715),
    (5634096291049,5634096291111)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (7596218781107,7596218781148),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0111000 :=
  adaptiveCornerCheck_split box_0111000 false check_01110000 check_01110001

private def box_0111001 : RayRectangle := box_011100.half true true

private theorem check_0111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0111001 :=
  adaptiveCornerCheck_omitted (r:=box_0111001) (main:=2) ![⟨(4747636738191,4747636738218),
    (6666666666663,6666666666715),
    (8451144436577,8451144436606)⟩,⟨(1582545579396,1582545579418),
    (5634096291049,5634096291111),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (6666666666663,6666666666715),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011100 :=
  adaptiveCornerCheck_split box_011100 true check_0111000 check_0111001

private def box_011101 : RayRectangle := box_01110.half false true

private theorem check_011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011101 :=
  adaptiveCornerCheck_omitted (r:=box_011101) (main:=2) ![⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3333333333331,3333333333358),
    (4444444444440,4444444444509),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01110 :=
  adaptiveCornerCheck_split box_01110 false check_011100 check_011101

private def box_01111 : RayRectangle := box_0111.half true true

private theorem check_01111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01111 :=
  adaptiveCornerCheck_omitted (r:=box_01111) (main:=2) ![⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(370370370368,370370370380),
    (4444444444440,4444444444509),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (0,0),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_split box_0111 true check_01110 check_01111

private theorem check_011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 true check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 false check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

def weights : Fin 10 → Fin 4 → ℚ := ![![(31/240:ℚ), (209/480:ℚ), (209/480:ℚ), (0:ℚ)], ![(1023/8000:ℚ), (6897/16000:ℚ), (6897/16000:ℚ), (1/100:ℚ)], ![(1/10:ℚ), (9/20:ℚ), (9/20:ℚ), (0:ℚ)], ![(99/1000:ℚ), (891/2000:ℚ), (891/2000:ℚ), (1/100:ℚ)], ![(31/240:ℚ), (499/1200:ℚ), (91/200:ℚ), (0:ℚ)], ![(1023/8000:ℚ), (16467/40000:ℚ), (9009/20000:ℚ), (1/100:ℚ)], ![(137/1200:ℚ), (499/1200:ℚ), (47/100:ℚ), (0:ℚ)], ![(4521/40000:ℚ), (16467/40000:ℚ), (4653/10000:ℚ), (1/100:ℚ)], ![(1/10:ℚ), (43/100:ℚ), (47/100:ℚ), (0:ℚ)], ![(99/1000:ℚ), (4257/10000:ℚ), (4653/10000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 10 → Fin 3 → ℚ := ![![(209/480:ℚ), (209/480:ℚ), (31/240:ℚ)], ![(1802234943/4194304000:ℚ), (454174677/1048576000:ℚ), (575370349/4194304000:ℚ)], ![(9/20:ℚ), (9/20:ℚ), (1/10:ℚ)], ![(232685229/524288000:ℚ), (3756390879/8388608000:ℚ), (909253457/8388608000:ℚ)], ![(91/200:ℚ), (499/1200:ℚ), (31/240:ℚ)], ![(18780999393/41943040000:ℚ), (2175908999/5242880000:ℚ), (1150953723/8388608000:ℚ)], ![(47/100:ℚ), (499/1200:ℚ), (137/1200:ℚ)], ![(9705881931/20971520000:ℚ), (4349371773/10485760000:ℚ), (2566894523/20971520000:ℚ)], ![(47/100:ℚ), (43/100:ℚ), (1/10:ℚ)], ![(2427809839/5242880000:ℚ), (17972295103/41943040000:ℚ), (909653237/8388608000:ℚ)]]

theorem verified (x y : ℝ) (hx : ((-1:ℚ):ℝ)≤x ∧ x≤((1:ℚ):ℝ)) (hy : ((-1:ℚ):ℝ)≤y ∧ y≤((0:ℚ):ℝ)) :
    ∃ h, ∀ j : Fin 10, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 2 x y) h := by
  have hX : box_0.horizontal.Contains x := hx
  have hY : box_0.vertical.Contains y := hy
  obtain ⟨h,H⟩ := check_0 x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaExplicitZeroBox01010Ray2PackedKeep75_1P0
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaExplicitZeroBox01010Ray2PackedKeep75_1P1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(31/240:ℚ), (209/480:ℚ), (209/480:ℚ), (0:ℚ)],![(209/480:ℚ), (209/480:ℚ), (31/240:ℚ)]⟩,
  ⟨![(1023/8000:ℚ), (6897/16000:ℚ), (6897/16000:ℚ), (1/100:ℚ)],![(1802234943/4194304000:ℚ), (454174677/1048576000:ℚ), (575370349/4194304000:ℚ)]⟩,
  ⟨![(1/10:ℚ), (9/20:ℚ), (9/20:ℚ), (0:ℚ)],![(9/20:ℚ), (9/20:ℚ), (1/10:ℚ)]⟩,
  ⟨![(99/1000:ℚ), (891/2000:ℚ), (891/2000:ℚ), (1/100:ℚ)],![(232685229/524288000:ℚ), (3756390879/8388608000:ℚ), (909253457/8388608000:ℚ)]⟩,
  ⟨![(31/240:ℚ), (499/1200:ℚ), (91/200:ℚ), (0:ℚ)],![(91/200:ℚ), (499/1200:ℚ), (31/240:ℚ)]⟩,
  ⟨![(1023/8000:ℚ), (16467/40000:ℚ), (9009/20000:ℚ), (1/100:ℚ)],![(18780999393/41943040000:ℚ), (2175908999/5242880000:ℚ), (1150953723/8388608000:ℚ)]⟩,
  ⟨![(137/1200:ℚ), (499/1200:ℚ), (47/100:ℚ), (0:ℚ)],![(47/100:ℚ), (499/1200:ℚ), (137/1200:ℚ)]⟩,
  ⟨![(4521/40000:ℚ), (16467/40000:ℚ), (4653/10000:ℚ), (1/100:ℚ)],![(9705881931/20971520000:ℚ), (4349371773/10485760000:ℚ), (2566894523/20971520000:ℚ)]⟩,
  ⟨![(1/10:ℚ), (43/100:ℚ), (47/100:ℚ), (0:ℚ)],![(47/100:ℚ), (43/100:ℚ), (1/10:ℚ)]⟩,
  ⟨![(99/1000:ℚ), (4257/10000:ℚ), (4653/10000:ℚ), (1/100:ℚ)],![(2427809839/5242880000:ℚ), (17972295103/41943040000:ℚ), (909653237/8388608000:ℚ)]⟩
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

private def box_10 : RayRectangle := ⟨⟨(-1:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(1:ℚ)⟩⟩

private def box_100 : RayRectangle := box_10.half false false

private def box_1000 : RayRectangle := box_100.half true false

private def box_10000 : RayRectangle := box_1000.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (13407871/33554432:ℚ) (2336504815294,2336504815320) (by decide +kernel)

private def pw3 := cornerPower qLo qHi (20146561/33554432:ℚ) (4455056260630,4455056260658) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (46962303/33554432:ℚ) (17037415864488,17037415864552) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw1,![pw2,pw3,pw2,pw4]⟩

private def pw5 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (8437409/16777216:ℚ) (3364120824327,3364120824355) (by decide +kernel)

private def pw7 := cornerPower qLo qHi (12534111/16777216:ℚ) (6299440359463,6299440359485) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (21020321/16777216:ℚ) (14295477061625,14295477061663) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw5,![pw6,pw7,pw6,pw8]⟩

private def pw9 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (11007989/16777216:ℚ) (5127822539922,5127822539948) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (5769227/16777216:ℚ) (1841652933120,1841652933144) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (2619381/16777216:ℚ) (526858638911,526858638925) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (19396597/16777216:ℚ) (12585242474534,12585242474557) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw9,pw1,![pw10,pw11,pw12,pw13]⟩

private def pw14 := cornerPower qLo qHi (25369123/33554432:ℚ) (6419705723339,6419705723361) (by decide +kernel)

private def pw15 := cornerPower qLo qHi (16573917/33554432:ℚ) (3269540992427,3269540992455) (by decide +kernel)

private def pw16 := cornerPower qLo qHi (8591907/33554432:ℚ) (1154092378928,1154092378948) (by decide +kernel)

private def pw17 := cornerPower qLo qHi (33757731/33554432:ℚ) (10096199457590,10096199457593) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw9,pw5,![pw14,pw15,pw16,pw17]⟩

private def pw18 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw18.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw19 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def gap1Cap : ℚ := 4*(pw19.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw19 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw20 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def pw21 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def pw22 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def pw23 := cornerPower (2-qHi) (2-qLo) (32/45:ℚ) (8680575036273,8680575036307) (by decide +kernel)

private def shift_10000 : Fin 3 → ℚ := ![(-219499/8388608:ℚ), (954961/4194304:ℚ), (-13846869/16777216:ℚ)]

private def mixed_10000 : ℚ := (56901/1048576:ℚ)

private def form_10000 : CornerBilinear := cornerBilinearOf 2 shift_10000 mixed_10000

private theorem check_10000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10000) (cross:=mixed_10000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10000) (ps:=profiles) box_10000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw20,pw21,pw22,pw23] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_10001 : RayRectangle := box_1000.half true true

private def pw24 := cornerPower qLo qHi (10177433/16777216:ℚ) (4528284814843,4528284814871) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (14988391/16777216:ℚ) (8363585445850,8363585445864) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (18566041/16777216:ℚ) (11741873945538,11741873945554) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw9,![pw24,pw25,pw24,pw26]⟩

private def pw27 := cornerPower qLo qHi (29179375/33554432:ℚ) (8013719443153,8013719443168) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (21152273/33554432:ℚ) (4812656325804,4812656325831) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (12402159/33554432:ℚ) (2064884875856,2064884875881) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw9,pw9,![pw27,pw28,pw29,pw27]⟩

private def pw30 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap2Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw30.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw30 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw31 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw32 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw33 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def pw34 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (by decide +kernel)

private def shift_10001 : Fin 3 → ℚ := ![(224507/8388608:ℚ), (6731/524288:ℚ), (-3236439/4194304:ℚ)]

private def mixed_10001 : ℚ := (-82551/524288:ℚ)

private def form_10001 : CornerBilinear := cornerBilinearOf 2 shift_10001 mixed_10001

private theorem check_10001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10001) (cross:=mixed_10001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10001) (ps:=profiles) box_10001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt3 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw31,pw32,pw33,pw34] (by decide +kernel) (gx:=gap0Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private theorem check_1000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1000 :=
  adaptiveCornerCheck_split box_1000 true check_10000 check_10001

private def box_1001 : RayRectangle := box_100.half true true

private def box_10010 : RayRectangle := box_1001.half true false

private def pw35 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (23846541/33554432:ℚ) (5819842489752,5819842489776) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (34873715/33554432:ℚ) (10630298579826,10630298579833) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (32235149/33554432:ℚ) (9384035045141,9384035045148) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw0,pw35,![pw36,pw37,pw36,pw38]⟩

private def pw39 := cornerPower qLo qHi (32621317/33554432:ℚ) (9562836789274,9562836789280) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (26098939/33554432:ℚ) (6714871945060,6714871945081) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (15844101/33554432:ℚ) (3044309420940,3044309420967) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (24232709/33554432:ℚ) (5969924518329,5969924518352) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw9,pw35,![pw39,pw40,pw41,pw42]⟩

private def gap3Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw18.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw43 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw44 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def pw45 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def pw46 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def shift_10010 : Fin 3 → ℚ := ![(-535367/8388608:ℚ), (802095/4194304:ℚ), (-7221125/8388608:ℚ)]

private def mixed_10010 : ℚ := (49733/2097152:ℚ)

private def form_10010 : CornerBilinear := cornerBilinearOf 2 shift_10010 mixed_10010

private theorem check_10010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010) (cross:=mixed_10010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010) (ps:=profiles) box_10010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt6 pt5 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw43,pw44,pw45,pw46] (by decide +kernel) (gx:=gap0Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_10011 : RayRectangle := box_1001.half true true

private def box_100110 : RayRectangle := box_10011.half false false

private def pw47 := cornerPower qLo qHi (13927407/16777216:ℚ) (7444857169484,7444857169502) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (19627025/16777216:ℚ) (12823032820985,12823032821010) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw47,pw48,pw47,pw47]⟩

private def pw49 := cornerPower qLo qHi (28440711/33554432:ℚ) (7694576587515,7694576587532) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (30279545/33554432:ℚ) (8497864579169,8497864579181) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (20052103/33554432:ℚ) (4421995437798,4421995437825) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw35,pw35,![pw49,pw50,pw51,pw49]⟩

private def pw52 := cornerPower qLo qHi (31915783/33554432:ℚ) (9237106702097,9237106702105) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (35193081/33554432:ℚ) (10785007426478,10785007426487) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (23527175/33554432:ℚ) (5696791297179,5696791297203) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw35,pw0,![pw52,pw53,pw54,pw54]⟩

private def gap4Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw21.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw21 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap5Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw21.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw21 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw55 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw56 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private def pw57 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def shift_100110 : Fin 3 → ℚ := ![(-1999469/4194304:ℚ), (2318835/4194304:ℚ), (-9909799/8388608:ℚ)]

private def mixed_100110 : ℚ := (533201/1048576:ℚ)

private def form_100110 : CornerBilinear := cornerBilinearOf 2 shift_100110 mixed_100110

private theorem check_100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100110) (cross:=mixed_100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100110) (ps:=profiles) box_100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt8 pt9 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw55,pw56,pw57,pw55] (by decide +kernel) (gx:=gap4Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_100111 : RayRectangle := box_10011.half false true

private def box_1001110 : RayRectangle := box_100111.half false false

private def box_10011100 : RayRectangle := box_1001110.half true false

private def pw58 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (30178015/33554432:ℚ) (8452746820967,8452746820979) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (32736545/33554432:ℚ) (9616430089390,9616430089395) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (21789407/33554432:ℚ) (5044433830487,5044433830513) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (25983711/33554432:ℚ) (6667944125055,6667944125077) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw35,pw58,![pw59,pw60,pw61,pw62]⟩

private def pw63 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (15258041/16777216:ℚ) (8603319928136,8603319928148) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (14102087/16777216:ℚ) (7593394551624,7593394551641) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (8966585/16777216:ℚ) (3704614940261,3704614940289) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (13160889/16777216:ℚ) (6805969558963,6805969558983) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw63,pw35,![pw64,pw65,pw66,pw67]⟩

private def pw68 := cornerPower qLo qHi (2015537/2097152:ℚ) (9390238420994,9390238421001) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (1916623/2097152:ℚ) (8670391794353,8670391794364) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (1229105/2097152:ℚ) (4287694533597,4287694533625) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (1491249/2097152:ℚ) (5825043319340,5825043319364) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw63,pw58,![pw68,pw69,pw70,pw71]⟩

private def pw72 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def gap6Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-5/8:ℚ) pw33.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw33 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap7Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw21.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw21 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw73 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def shift_10011100 : Fin 3 → ℚ := ![(-6983/2097152:ℚ), (97153/524288:ℚ), (-13864481/16777216:ℚ)]

private def mixed_10011100 : ℚ := (2397/131072:ℚ)

private def form_10011100 : CornerBilinear := cornerBilinearOf 2 shift_10011100 mixed_10011100

private theorem check_10011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011100) (cross:=mixed_10011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011100) (ps:=profiles) box_10011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt11 pt12 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw55,pw43,pw73,pw31] (by decide +kernel) (gx:=gap6Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_10011101 : RayRectangle := box_1001110.half true true

private theorem check_10011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011101 :=
  adaptiveCornerCheck_omitted (r:=box_10011101) (main:=2) ![⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(9027666856548,9027666856557),
    (9248618931175,9248618931191),
    (10000000000000,10000000000000)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (7596218781107,7596218781148),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001110 :=
  adaptiveCornerCheck_split box_1001110 true check_10011100 check_10011101

private def box_1001111 : RayRectangle := box_100111.half false true

private theorem check_1001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001111 :=
  adaptiveCornerCheck_omitted (r:=box_1001111) (main:=2) ![⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (6666666666663,6666666666715),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111 :=
  adaptiveCornerCheck_split box_100111 false check_1001110 check_1001111

private theorem check_10011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011 :=
  adaptiveCornerCheck_split box_10011 false check_100110 check_100111

private theorem check_1001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001 :=
  adaptiveCornerCheck_split box_1001 true check_10010 check_10011

private theorem check_100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100 :=
  adaptiveCornerCheck_split box_100 true check_1000 check_1001

private def box_101 : RayRectangle := box_10.half false true

private def box_1010 : RayRectangle := box_101.half true false

private def box_10100 : RayRectangle := box_1010.half false false

private def box_101000 : RayRectangle := box_10100.half true false

private def pw74 := cornerPower qLo qHi (26829159/33554432:ℚ) (7015073950228,7015073950248) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (6725273/33554432:ℚ) (782767559043,782767559059) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (1663335/33554432:ℚ) (85504351125,85504351131) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (35217767/33554432:ℚ) (10797000264207,10797000264216) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw5,pw1,![pw74,pw75,pw76,pw77]⟩

private def pw78 := cornerPower qLo qHi (3779459/4194304:ℚ) (8478357481379,8478357481392) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (1463421/4194304:ℚ) (1884566698410,1884566698434) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (633731/4194304:ℚ) (500189047231,500189047244) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw5,pw5,![pw78,pw79,pw80,pw78]⟩

private def gap8Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw30.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw30 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw81 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def pw82 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private def shift_101000 : Fin 3 → ℚ := ![(-618877/4194304:ℚ), (734423/4194304:ℚ), (-3716281/4194304:ℚ)]

private def mixed_101000 : ℚ := (-6671/131072:ℚ)

private def form_101000 : CornerBilinear := cornerBilinearOf 2 shift_101000 mixed_101000

private theorem check_101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101000) (cross:=mixed_101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101000) (ps:=profiles) box_101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt3 pt14 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw32,pw18,pw81,pw82] (by decide +kernel) (gx:=gap8Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_101001 : RayRectangle := box_10100.half true true

private def box_1010010 : RayRectangle := box_101001.half true false

private def pw83 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (27427431/33554432:ℚ) (7264623952802,7264623952820) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (18709913/33554432:ℚ) (3962138813180,3962138813208) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (10650215/33554432:ℚ) (1622064560350,1622064560372) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (31621735/33554432:ℚ) (9102584396018,9102584396027) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw9,pw83,![pw84,pw85,pw86,pw87]⟩

private def pw88 := cornerPower qLo qHi (31884615/33554432:ℚ) (9222813343085,9222813343093) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (14252729/33554432:ℚ) (2574119708308,2574119708334) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (6718791/33554432:ℚ) (781572117190,781572117207) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (27690311/33554432:ℚ) (7375291095544,7375291095562) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw5,pw83,![pw88,pw89,pw90,pw91]⟩

private def gap9Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw30.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw30 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw92 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def pw93 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def pw94 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def shift_1010010 : Fin 3 → ℚ := ![(-1490975/4194304:ℚ), (428787/1048576:ℚ), (-15845849/16777216:ℚ)]

private def mixed_1010010 : ℚ := (409365/524288:ℚ)

private def form_1010010 : CornerBilinear := cornerBilinearOf 2 shift_1010010 mixed_1010010

private theorem check_1010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010010) (cross:=mixed_1010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010010) (ps:=profiles) box_1010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt16 pt15 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw55,pw92,pw93,pw94] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_1010011 : RayRectangle := box_101001.half true true

private def box_10100110 : RayRectangle := box_1010011.half false false

private def pw95 := cornerPower qLo qHi (14823537/16777216:ℚ) (8218255713366,8218255713379) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (8245135/16777216:ℚ) (3243426054825,3243426054853) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (4337777/16777216:ℚ) (1171951233217,1171951233237) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw83,pw83,![pw95,pw96,pw97,pw95]⟩

private def pw98 := cornerPower qLo qHi (15671795/16777216:ℚ) (8976009037519,8976009037528) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (9494029/16777216:ℚ) (4055901182825,4055901182852) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (5186035/16777216:ℚ) (1555436418275,1555436418297) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (13574643/16777216:ℚ) (7148204282061,7148204282080) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw83,pw9,![pw98,pw99,pw100,pw101]⟩

private def pw102 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def gap10Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-3/8:ℚ) pw102.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw102 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap11Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw102.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw102 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw103 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def shift_10100110 : Fin 3 → ℚ := ![(-288775/2097152:ℚ), (70865/262144:ℚ), (-14938091/16777216:ℚ)]

private def mixed_10100110 : ℚ := (13857/65536:ℚ)

private def form_10100110 : CornerBilinear := cornerBilinearOf 2 shift_10100110 mixed_10100110

private theorem check_10100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10100110) (cross:=mixed_10100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10100110) (ps:=profiles) box_10100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt5 pt18 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw73,pw102,pw55] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_10100111 : RayRectangle := box_1010011.half false true

private def box_101001110 : RayRectangle := box_10100111.half false false

private def pw104 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (30758229/33554432:ℚ) (8711772798550,8711772798561) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (15379115/33554432:ℚ) (2903924415820,2903924415847) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (7689557/33554432:ℚ) (967974705513,967974705531) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (28661077/33554432:ℚ) (7789285293174,7789285293190) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw104,pw83,![pw105,pw106,pw107,pw108]⟩

private def pw109 := cornerPower qLo qHi (32442685/33554432:ℚ) (9479972606792,9479972606798) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (17888963/33554432:ℚ) (3690151130546,3690151130573) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (9374013/33554432:ℚ) (1324979591402,1324979591423) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (26151229/33554432:ℚ) (6736207643547,6736207643567) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw104,pw9,![pw109,pw110,pw111,pw112]⟩

private def pw113 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw114 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def gap12Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-5/16:ℚ) pw114.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-5/16:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw114 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw115 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def shift_101001110 : Fin 3 → ℚ := ![(-98759/1048576:ℚ), (118249/524288:ℚ), (-114565/131072:ℚ)]

private def mixed_101001110 : ℚ := (3015/32768:ℚ)

private def form_101001110 : CornerBilinear := cornerBilinearOf 2 shift_101001110 mixed_101001110

private theorem check_101001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101001110) (cross:=mixed_101001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101001110) (ps:=profiles) box_101001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt19 pt20 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw55,pw115,pw114,pw32] (by decide +kernel) (gx:=gap12Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_101001111 : RayRectangle := box_10100111.half false true

private theorem check_101001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001111 :=
  adaptiveCornerCheck_omitted (r:=box_101001111) (main:=2) ![⟨(1339159542896,1339159542917),
    (5064145854069,5064145854135),
    (4444444444440,4444444444509)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100111 :=
  adaptiveCornerCheck_split box_10100111 false check_101001110 check_101001111

private theorem check_1010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011 :=
  adaptiveCornerCheck_split box_1010011 false check_10100110 check_10100111

private theorem check_101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001 :=
  adaptiveCornerCheck_split box_101001 true check_1010010 check_1010011

private theorem check_10100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100 :=
  adaptiveCornerCheck_split box_10100 true check_101000 check_101001

private def box_10101 : RayRectangle := box_1010.half false true

private def box_101010 : RayRectangle := box_10101.half true false

private def box_1010100 : RayRectangle := box_101010.half false false

private def box_10101000 : RayRectangle := box_1010100.half true false

private def pw116 := cornerPower qLo qHi (28342697/33554432:ℚ) (7652589746709,7652589746726) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (9406039/33554432:ℚ) (1332161483513,1332161483534) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (3176873/33554432:ℚ) (238448491730,238448491739) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (32537001/33554432:ℚ) (9523690943301,9523690943307) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw5,pw19,![pw116,pw117,pw118,pw119]⟩

private def pw120 := cornerPower qLo qHi (29609111/33554432:ℚ) (8201582680068,8201582680082) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (3945321/33554432:ℚ) (336133501169,336133501180) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (248983/33554432:ℚ) (4214006942,4214006945) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (33803415/33554432:ℚ) (10117863506165,10117863506169) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw19,pw1,![pw120,pw121,pw122,pw123]⟩

private def pw124 := cornerPower qLo qHi (15541251/16777216:ℚ) (8857792061879,8857792061889) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (3333117/16777216:ℚ) (771904228491,771904228507) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (861187/16777216:ℚ) (90364283080,90364283086) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw19,pw19,![pw124,pw125,pw126,pw124]⟩

private def pw127 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap13Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw127.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw127 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap14Cap : ℚ := 4*(pw72.cert.values.hi)

private theorem gap14 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_uniform pw72 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_10101000 : Fin 3 → ℚ := ![(-42675/131072:ℚ), (165977/524288:ℚ), (-15611847/16777216:ℚ)]

private def mixed_10101000 : ℚ := (40147/262144:ℚ)

private def form_10101000 : CornerBilinear := cornerBilinearOf 2 shift_10101000 mixed_10101000

private theorem check_10101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101000) (cross:=mixed_10101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101000) (ps:=profiles) box_10101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt22 pt23 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw81,pw127,pw44] (by decide +kernel) (gx:=gap13Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_10101001 : RayRectangle := box_1010100.half true true

private def pw128 := cornerPower qLo qHi (32601227/33554432:ℚ) (9553504118622,9553504118628) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (9341813/33554432:ℚ) (1317773135292,1317773135313) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (3241099/33554432:ℚ) (246134094436,246134094445) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (28406923/33554432:ℚ) (7680093045011,7680093045028) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw19,pw5,![pw128,pw129,pw130,pw131]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw127.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw127 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw132 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def shift_10101001 : Fin 3 → ℚ := ![(-1016903/2097152:ℚ), (952677/2097152:ℚ), (-1987577/2097152:ℚ)]

private def mixed_10101001 : ℚ := (187125/131072:ℚ)

private def form_10101001 : CornerBilinear := cornerBilinearOf 2 shift_10101001 mixed_10101001

private theorem check_10101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101001) (cross:=mixed_10101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101001) (ps:=profiles) box_10101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt15 pt24 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw43,pw102,pw132,pw43] (by decide +kernel) (gx:=gap13Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_1010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010100 :=
  adaptiveCornerCheck_split box_1010100 true check_10101000 check_10101001

private def box_1010101 : RayRectangle := box_101010.half false true

private def box_10101010 : RayRectangle := box_1010101.half true false

private def box_101010100 : RayRectangle := box_10101010.half true false

private def box_1010101000 : RayRectangle := box_101010100.half false false

private def pw133 := cornerPower qLo qHi (30190663/33554432:ℚ) (8458362486973,8458362486986) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (5460921/33554432:ℚ) (562707147010,562707147024) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (830535/33554432:ℚ) (28439960813,28439960817) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (32287815/33554432:ℚ) (9408346821940,9408346821947) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw19,pw72,![pw133,pw134,pw135,pw136]⟩

private def pw137 := cornerPower qLo qHi (7839611/8388608:ℚ) (8982752099377,8982752099386) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (548997/8388608:ℚ) (132804966352,132804966359) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (24709/8388608:ℚ) (974365404,974365407) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (8363899/8388608:ℚ) (9953354495454,9953354495457) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw72,pw1,![pw137,pw138,pw139,pw140]⟩

private def pw141 := cornerPower qLo qHi (7947069/8388608:ℚ) (9178684835654,9178684835662) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (965827/8388608:ℚ) (325126350542,325126350553) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (82749/8388608:ℚ) (6617298019,6617298022) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw72,pw72,![pw141,pw142,pw143,pw141]⟩

private def pw144 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap16Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw144.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw144 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap17Cap : ℚ := 4*(pw113.cert.values.hi)

private theorem gap17 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_uniform pw113 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw145 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def pw146 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def shift_1010101000 : Fin 3 → ℚ := ![(-700757/1048576:ℚ), (24077/32768:ℚ), (-16330561/16777216:ℚ)]

private def mixed_1010101000 : ℚ := (18965/8192:ℚ)

private def form_1010101000 : CornerBilinear := cornerBilinearOf 2 shift_1010101000 mixed_1010101000

private theorem check_1010101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010101000) (cross:=mixed_1010101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010101000) (ps:=profiles) box_1010101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt26 pt27 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw55,pw145,pw146,pw94] (by decide +kernel) (gx:=gap16Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_1010101001 : RayRectangle := box_101010100.half false true

private def box_10101010010 : RayRectangle := box_1010101001.half true false

private def pw147 := cornerPower qLo qHi (31478145/33554432:ℚ) (9037159255281,9037159255290) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (3124863/33554432:ℚ) (232290894667,232290894676) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (20865/33554432:ℚ) (82810383,82810386) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (32526721/33554432:ℚ) (9518922246145,9518922246151) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw72,pw113,![pw147,pw148,pw149,pw150]⟩

private def pw151 := cornerPower qLo qHi (16327363/16777216:ℚ) (9578364154678,9578364154684) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (449853/16777216:ℚ) (32284557261,32284557266) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw1,pw1,![pw151,pw152,pw152,pw151]⟩

private def pw153 := cornerPower qLo qHi (33227447/33554432:ℚ) (9845987611677,9845987611681) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (1375561/33554432:ℚ) (63274542293,63274542298) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (326985/33554432:ℚ) (6490653906,6490653909) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (32178871/33554432:ℚ) (9358081558427,9358081558434) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw1,pw113,![pw153,pw154,pw155,pw156]⟩

private def gap18Cap : ℚ := 4*(pw113.cert.values.hi)

private theorem gap18 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_uniform pw113 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw157 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def gap19Cap : ℚ := 4*(pw157.cert.values.hi)

private theorem gap19 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_uniform pw157 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw158 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def shift_10101010010 : Fin 3 → ℚ := ![(-123853/524288:ℚ), (-48433/524288:ℚ), (-7938755/8388608:ℚ)]

private def mixed_10101010010 : ℚ := (-113255/8192:ℚ)

private def form_10101010010 : CornerBilinear := cornerBilinearOf 2 shift_10101010010 mixed_10101010010

private theorem check_10101010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101010010) (cross:=mixed_10101010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101010010) (ps:=profiles) box_10101010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt29 pt30 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw43,pw158,pw146,pw43] (by decide +kernel) (gx:=gap18Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_10101010011 : RayRectangle := box_1010101001.half true true

private def box_101010100110 : RayRectangle := box_10101010011.half false false

private def pw159 := cornerPower qLo qHi (32391975/33554432:ℚ) (9456497679209,9456497679216) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (2211033/33554432:ℚ) (134249953872,134249953879) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (113881/33554432:ℚ) (1219703540,1219703543) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw113,pw113,![pw159,pw160,pw161,pw159]⟩

private def pw162 := cornerPower qLo qHi (32582039/33554432:ℚ) (9544593606268,9544593606274) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (3069545/33554432:ℚ) (225807139232,225807139240) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (76183/33554432:ℚ) (644956772,644956775) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (31533463/33554432:ℚ) (9062343641874,9062343641883) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw113,pw72,![pw162,pw163,pw164,pw165]⟩

private def gap20Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw146.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw146 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap21Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw146.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw146 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101010100110 : Fin 3 → ℚ := ![(-509609/524288:ℚ), (454291/524288:ℚ), (-514331/524288:ℚ)]

private def mixed_101010100110 : ℚ := (120067/16384:ℚ)

private def form_101010100110 : CornerBilinear := cornerBilinearOf 2 shift_101010100110 mixed_101010100110

private theorem check_101010100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101010100110) (cross:=mixed_101010100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101010100110) (ps:=profiles) box_101010100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt28 pt32 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw43,pw127,pw146,pw43] (by decide +kernel) (gx:=gap20Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_101010100111 : RayRectangle := box_10101010011.half false true

private def box_1010101001110 : RayRectangle := box_101010100111.half false false

private def pw166 := cornerPower qLo qHi (16384327/16777216:ℚ) (9631383882278,9631383882284) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (917177/16777216:ℚ) (99851490113,99851490119) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (130745/16777216:ℚ) (4554406504,4554406508) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (16122183/16777216:ℚ) (9388288137705,9388288137712) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw157,pw113,![pw166,pw167,pw168,pw169]⟩

private def pw170 := cornerPower qLo qHi (33033659/33554432:ℚ) (9755128992703,9755128992708) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (2617925/33554432:ℚ) (175464848578,175464848586) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (3515/33554432:ℚ) (4921836,4921839) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (31460795/33554432:ℚ) (9029265725503,9029265725512) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw157,pw72,![pw170,pw171,pw172,pw173]⟩

private def pw174 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def pw175 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap22Cap : ℚ := cornerBlendUpper qHi (-1/32:ℚ) (-1/64:ℚ) pw175.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw175 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010101001110 : Fin 3 → ℚ := ![(-19797/131072:ℚ), (92171/262144:ℚ), (-16028171/16777216:ℚ)]

private def mixed_1010101001110 : ℚ := (-74941/8192:ℚ)

private def form_1010101001110 : CornerBilinear := cornerBilinearOf 2 shift_1010101001110 mixed_1010101001110

private theorem check_1010101001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010101001110) (cross:=mixed_1010101001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010101001110) (ps:=profiles) box_1010101001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt33 pt34 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw43,pw158,pw146,pw55] (by decide +kernel) (gx:=gap22Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_1010101001111 : RayRectangle := box_101010100111.half false true

private def box_10101010011110 : RayRectangle := box_1010101001111.half false false

private def pw176 := cornerPower qLo qHi (33039215/33554432:ℚ) (9757729624852,9757729624856) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (1563793/33554432:ℚ) (77537267051,77537267056) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (253073/33554432:ℚ) (4324248348,4324248352) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (32252783/33554432:ℚ) (9392172699568,9392172699575) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw174,pw113,![pw176,pw177,pw178,pw179]⟩

private def pw180 := cornerPower qLo qHi (4160205/4194304:ℚ) (9871451901613,9871451901617) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (296243/4194304:ℚ) (149861283278,149861283285) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (1331/4194304:ℚ) (28512640,28512643) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (3930829/4194304:ℚ) (9022824035850,9022824035859) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw174,pw72,![pw180,pw181,pw182,pw183]⟩

private def pw184 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def pw185 := cornerPower (2-qHi) (2-qLo) (128:ℚ) (74915409236218,74915409240096) (by decide +kernel)

private def gap23Cap : ℚ := cornerBlendUpper qHi (-1/64:ℚ) (-1/128:ℚ) pw185.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((-1/128:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw185 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10101010011110 : Fin 3 → ℚ := ![(-162069/131072:ℚ), (304443/524288:ℚ), (-16312715/16777216:ℚ)]

private def mixed_10101010011110 : ℚ := (5645/1024:ℚ)

private def form_10101010011110 : CornerBilinear := cornerBilinearOf 2 shift_10101010011110 mixed_10101010011110

private theorem check_10101010011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101010011110) (cross:=mixed_10101010011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101010011110) (ps:=profiles) box_10101010011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt35 pt36 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw43,pw158,pw146,pw55] (by decide +kernel) (gx:=gap23Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_10101010011111 : RayRectangle := box_1010101001111.half false true

private def box_101010100111110 : RayRectangle := box_10101010011111.half true false

private def pw186 := cornerPower qLo qHi (3/64:ℚ) (78251337374,78251337380) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (16597969/16777216:ℚ) (9831193277084,9831193277088) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (965679/16777216:ℚ) (108349129760,108349129766) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (48175/16777216:ℚ) (935807917,935807920) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (15942609/16777216:ℚ) (9223089795857,9223089795865) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw174,pw186,![pw187,pw188,pw189,pw190]⟩

private def pw191 := cornerPower qLo qHi (16694779/16777216:ℚ) (9922232836962,9922232836965) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (868869/16777216:ℚ) (91645205559,91645205565) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (82437/16777216:ℚ) (2192598884,2192598887) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (15908347/16777216:ℚ) (9191693703777,9191693703786) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw1,pw186,![pw191,pw192,pw193,pw194]⟩

private def gap24Cap : ℚ := 4*(pw184.cert.values.hi)

private theorem gap24 : MomentBlendGap criticalQ ((-1/128:ℚ):ℝ) ((0:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_uniform pw184 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap25Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (3/64:ℚ) pw146.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((3/64:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw146 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101010100111110 : Fin 3 → ℚ := ![(-2899/8192:ℚ), (100033/262144:ℚ), (-16126009/16777216:ℚ)]

private def mixed_101010100111110 : ℚ := (-1347/512:ℚ)

private def form_101010100111110 : CornerBilinear := cornerBilinearOf 2 shift_101010100111110 mixed_101010100111110

private theorem check_101010100111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010100111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101010100111110) (cross:=mixed_101010100111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101010100111110) (ps:=profiles) box_101010100111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt38 pt31 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw43,pw144,pw146,pw55] (by decide +kernel) (gx:=gap24Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private def box_101010100111111 : RayRectangle := box_10101010011111.half true true

private def pw195 := cornerPower qLo qHi (16752917/16777216:ℚ) (9977054187041,9977054187044) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (1072875/16777216:ℚ) (128021853155,128021853162) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (24299/16777216:ℚ) (316288239,316288243) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (15704341/16777216:ℚ) (9005571784521,9005571784530) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw1,pw72,![pw195,pw196,pw197,pw198]⟩

private def pw199 := cornerPower (2-qHi) (2-qLo) (64/3:ℚ) (35613053098947,35613053100112) (by decide +kernel)

private def gap26Cap : ℚ := cornerBlendUpper qHi (3/64:ℚ) (1/16:ℚ) pw199.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((3/64:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw199 (B:=(3/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101010100111111 : Fin 3 → ℚ := ![(14587/65536:ℚ), (36467/65536:ℚ), (-8131757/8388608:ℚ)]

private def mixed_101010100111111 : ℚ := (-15287/1024:ℚ)

private def form_101010100111111 : CornerBilinear := cornerBilinearOf 2 shift_101010100111111 mixed_101010100111111

private theorem check_101010100111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010100111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101010100111111) (cross:=mixed_101010100111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101010100111111) (ps:=profiles) box_101010100111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt37 pt39 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw43,pw158,pw146,pw55] (by decide +kernel) (gx:=gap24Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private theorem check_10101010011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010011111 :=
  adaptiveCornerCheck_split box_10101010011111 true check_101010100111110 check_101010100111111

private theorem check_1010101001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101001111 :=
  adaptiveCornerCheck_split box_1010101001111 false check_10101010011110 check_10101010011111

private theorem check_101010100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010100111 :=
  adaptiveCornerCheck_split box_101010100111 false check_1010101001110 check_1010101001111

private theorem check_10101010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010011 :=
  adaptiveCornerCheck_split box_10101010011 false check_101010100110 check_101010100111

private theorem check_1010101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101001 :=
  adaptiveCornerCheck_split box_1010101001 true check_10101010010 check_10101010011

private theorem check_101010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010100 :=
  adaptiveCornerCheck_split box_101010100 false check_1010101000 check_1010101001

private def box_101010101 : RayRectangle := box_10101010.half true true

private def box_1010101010 : RayRectangle := box_101010101.half false false

private def pw200 := cornerPower qLo qHi (32401047/33554432:ℚ) (9460695757149,9460695757155) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (5347689/33554432:ℚ) (544326736229,544326736243) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (943767/33554432:ℚ) (34826134042,34826134047) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (30303895/33554432:ℚ) (8508698372417,8508698372429) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw72,pw19,![pw200,pw201,pw202,pw203]⟩

private def gap27Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw144.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw144 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw204 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def shift_1010101010 : Fin 3 → ℚ := ![(-828105/1048576:ℚ), (714873/1048576:ℚ), (-8137485/8388608:ℚ)]

private def mixed_1010101010 : ℚ := (69767/16384:ℚ)

private def form_1010101010 : CornerBilinear := cornerBilinearOf 2 shift_1010101010 mixed_1010101010

private theorem check_1010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010101010) (cross:=mixed_1010101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010101010) (ps:=profiles) box_1010101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt24 pt28 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw55,pw204,pw144,pw55] (by decide +kernel) (gx:=gap16Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private def box_1010101011 : RayRectangle := box_101010101.half false true

private def box_10101010110 : RayRectangle := box_1010101011.half false false

private def pw205 := cornerPower qLo qHi (33098245/33554432:ℚ) (9785375966268,9785375966273) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (4650491/33554432:ℚ) (436218637224,436218637236) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (592389/33554432:ℚ) (16646933149,16646933152) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (29952517/33554432:ℚ) (8352857812246,8352857812259) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw113,pw19,![pw205,pw206,pw207,pw208]⟩

private def shift_10101010110 : Fin 3 → ℚ := ![(-45755/65536:ℚ), (628935/1048576:ℚ), (-16178945/16777216:ℚ)]

private def mixed_10101010110 : ℚ := (96565/32768:ℚ)

private def form_10101010110 : CornerBilinear := cornerBilinearOf 2 shift_10101010110 mixed_10101010110

private theorem check_10101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101010110) (cross:=mixed_10101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101010110) (ps:=profiles) box_10101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt41 pt33 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw43,pw145,pw146,pw55] (by decide +kernel) (gx:=gap20Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private def box_10101010111 : RayRectangle := box_1010101011.half false true

private def box_101010101110 : RayRectangle := box_10101010111.half false false

private def box_1010101011100 : RayRectangle := box_101010101110.half true false

private def pw209 := cornerPower qLo qHi (3/32:ℚ) (234754012125,234754012134) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (32812153/33554432:ℚ) (9651655896812,9651655896817) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (3888007/33554432:ℚ) (328427018297,328427018308) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (306297/33554432:ℚ) (5851930416,5851930420) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (30715001/33554432:ℚ) (8692375075351,8692375075363) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw113,pw209,![pw210,pw211,pw212,pw213]⟩

private def pw214 := cornerPower qLo qHi (33201411/33554432:ℚ) (9833762410573,9833762410577) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (3498749/33554432:ℚ) (277859345208,277859345218) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (171267/33554432:ℚ) (2328869602,2328869605) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (30579971/33554432:ℚ) (8631885844559,8631885844570) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw157,pw209,![pw214,pw215,pw216,pw217]⟩

private def gap28Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (3/32:ℚ) pw144.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((3/32:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw144 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010101011100 : Fin 3 → ℚ := ![(-39275/32768:ℚ), (209449/262144:ℚ), (-16497283/16777216:ℚ)]

private def mixed_1010101011100 : ℚ := (31181/4096:ℚ)

private def form_1010101011100 : CornerBilinear := cornerBilinearOf 2 shift_1010101011100 mixed_1010101011100

private theorem check_1010101011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010101011100) (cross:=mixed_1010101011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010101011100) (ps:=profiles) box_1010101011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt43 pt35 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw43,pw127,pw146,pw55] (by decide +kernel) (gx:=gap22Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private def box_1010101011101 : RayRectangle := box_101010101110.half true true

private theorem check_1010101011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101011101 :=
  adaptiveCornerCheck_omitted (r:=box_1010101011101) (main:=2) ![⟨(26083779124,26083779128),
    (1316872427980,1316872428031),
    (877914951986,877914952028)⟩,⟨(299723761657,299723761667),
    (2504042796019,2504042796085),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8672578755516,8672578755527),
    (9344872755736,9344872755750),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_101010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010101110 :=
  adaptiveCornerCheck_split box_101010101110 true check_1010101011100 check_1010101011101

private def box_101010101111 : RayRectangle := box_10101010111.half false true

private theorem check_101010101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010101111 :=
  adaptiveCornerCheck_omitted (r:=box_101010101111) (main:=2) ![⟨(4572473707,4572473710),
    (877914951986,877914952028),
    (0,0)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8672578755516,8672578755527),
    (9248618931175,9248618931191),
    (9723070854223,9723070854231)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10101010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010111 :=
  adaptiveCornerCheck_split box_10101010111 false check_101010101110 check_101010101111

private theorem check_1010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101011 :=
  adaptiveCornerCheck_split box_1010101011 false check_10101010110 check_10101010111

private theorem check_101010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010101 :=
  adaptiveCornerCheck_split box_101010101 false check_1010101010 check_1010101011

private theorem check_10101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010 :=
  adaptiveCornerCheck_split box_10101010 true check_101010100 check_101010101

private def box_10101011 : RayRectangle := box_1010101.half true true

private def box_101010110 : RayRectangle := box_10101011.half false false

private def box_1010101100 : RayRectangle := box_101010110.half true false

private def pw218 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (15914705/16777216:ℚ) (9197516891146,9197516891154) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (4008239/16777216:ℚ) (1034007649417,1034007649436) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (1234641/16777216:ℚ) (159938662478,159938662486) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (14866129/16777216:ℚ) (8255713275362,8255713275376) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw19,pw218,![pw219,pw220,pw221,pw222]⟩

private def pw223 := cornerPower qLo qHi (33095503/33554432:ℚ) (9784091127984,9784091127989) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (6750385/33554432:ℚ) (787405198600,787405198617) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (1638223/33554432:ℚ) (83467389825,83467389831) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (28901199/33554432:ℚ) (7892970719146,7892970719161) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw72,pw218,![pw223,pw224,pw225,pw226]⟩

private def gap29Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (3/16:ℚ) pw127.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw127 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010101100 : Fin 3 → ℚ := ![(-374873/1048576:ℚ), (101643/262144:ℚ), (-122331/131072:ℚ)]

private def mixed_1010101100 : ℚ := (13113/16384:ℚ)

private def form_1010101100 : CornerBilinear := cornerBilinearOf 2 shift_1010101100 mixed_1010101100

private theorem check_1010101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010101100) (cross:=mixed_1010101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010101100) (ps:=profiles) box_1010101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt45 pt41 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw43,pw30,pw158,pw103] (by decide +kernel) (gx:=gap16Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private def box_1010101101 : RayRectangle := box_101010110.half true true

private theorem check_1010101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101101 :=
  adaptiveCornerCheck_omitted (r:=box_1010101101) (main:=2) ![⟨(234754012125,234754012134),
    (2962962962958,2962962963027),
    (1975308641971,1975308642033)⟩,⟨(899171284973,899171284991),
    (3756064194031,3756064194101),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (8856253776909,8856253776931),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010110 :=
  adaptiveCornerCheck_split box_101010110 true check_1010101100 check_1010101101

private def box_101010111 : RayRectangle := box_10101011.half false true

private theorem check_101010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010111 :=
  adaptiveCornerCheck_omitted (r:=box_101010111) (main:=2) ![⟨(41152263373,41152263377),
    (1975308641971,1975308642033),
    (0,0)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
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

private def pw227 := cornerPower qLo qHi (31404711/33554432:ℚ) (9003767253308,9003767253318) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (10538329/33554432:ℚ) (1595138919364,1595138919387) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (4141735/33554432:ℚ) (363039976726,363039976737) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (29307559/33554432:ℚ) (8069588105216,8069588105231) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw218,pw5,![pw227,pw228,pw229,pw230]⟩

private def pw231 := cornerPower qLo qHi (33028229/33554432:ℚ) (9752587585389,9752587585393) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (13109115/33554432:ℚ) (2254527436780,2254527436805) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (5765253/33554432:ℚ) (613214228583,613214228598) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (26736773/33554432:ℚ) (6976825616690,6976825616710) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw218,pw83,![pw231,pw232,pw233,pw234]⟩

private def gap30Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-3/16:ℚ) pw145.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-3/16:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw145 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw235 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def shift_101011000 : Fin 3 → ℚ := ![(-171313/1048576:ℚ), (549909/2097152:ℚ), (-7520063/8388608:ℚ)]

private def mixed_101011000 : ℚ := (25425/131072:ℚ)

private def form_101011000 : CornerBilinear := cornerBilinearOf 2 shift_101011000 mixed_101011000

private theorem check_101011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101011000) (cross:=mixed_101011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101011000) (ps:=profiles) box_101011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt17 pt47 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw43,pw235,pw204,pw32] (by decide +kernel) (gx:=gap30Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_101011001 : RayRectangle := box_10101100.half false true

private theorem check_101011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011001 :=
  adaptiveCornerCheck_omitted (r:=box_101011001) (main:=2) ![⟨(527515193131,527515193144),
    (3756064194031,3756064194101),
    (2962962962958,2962962963027)⟩,⟨(1582545579396,1582545579418),
    (4444444444440,4444444444509),
    (5634096291049,5634096291111)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101100 :=
  adaptiveCornerCheck_split box_10101100 false check_101011000 check_101011001

private def box_10101101 : RayRectangle := box_1010110.half true true

private theorem check_10101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101101 :=
  adaptiveCornerCheck_omitted (r:=box_10101101) (main:=2) ![⟨(704262036380,704262036395),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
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
  adaptiveCornerCheck_omitted (r:=box_1010111) (main:=2) ![⟨(123456790122,123456790128),
    (2962962962958,2962962963027),
    (0,0)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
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

private def box_10110 : RayRectangle := box_1011.half false false

private def box_101100 : RayRectangle := box_10110.half true false

private def box_1011000 : RayRectangle := box_101100.half false false

private def box_10110000 : RayRectangle := box_1011000.half true false

private def pw236 := cornerPower qLo qHi (30898637/33554432:ℚ) (8774888171631,8774888171642) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (23627315/33554432:ℚ) (5735270592151,5735270592176) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (14121421/33554432:ℚ) (2536633840558,2536633840584) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (26704333/33554432:ℚ) (6963413585807,6963413585827) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw9,pw63,![pw236,pw237,pw238,pw239]⟩

private def pw240 := cornerPower qLo qHi (16524125/16777216:ℚ) (9761959240867,9761959240872) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (10738851/16777216:ℚ) (4930538680927,4930538680954) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (6038365/16777216:ℚ) (1979669967335,1979669967359) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (12329821/16777216:ℚ) (6137485288307,6137485288331) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw83,pw63,![pw240,pw241,pw242,pw243]⟩

private def gap31Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw18.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10110000 : Fin 3 → ℚ := ![(-125471/2097152:ℚ), (218149/1048576:ℚ), (-14415603/16777216:ℚ)]

private def mixed_10110000 : ℚ := (7301/131072:ℚ)

private def form_10110000 : CornerBilinear := cornerBilinearOf 2 shift_10110000 mixed_10110000

private theorem check_10110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10110000) (cross:=mixed_10110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10110000) (ps:=profiles) box_10110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt49 pt19 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw43,pw45,pw235,pw31] (by decide +kernel) (gx:=gap10Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private def box_10110001 : RayRectangle := box_1011000.half true true

private theorem check_10110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110001 :=
  adaptiveCornerCheck_omitted (r:=box_10110001) (main:=2) ![⟨(2697513854924,2697513854951),
    (6666666666663,6666666666715),
    (5634096291049,5634096291111)⟩,⟨(5521833861285,5521833861310),
    (7596218781107,7596218781148),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (7596218781107,7596218781148),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011000 :=
  adaptiveCornerCheck_split box_1011000 true check_10110000 check_10110001

private def box_1011001 : RayRectangle := box_101100.half false true

private theorem check_1011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011001 :=
  adaptiveCornerCheck_omitted (r:=box_1011001) (main:=2) ![⟨(1582545579396,1582545579418),
    (5634096291049,5634096291111),
    (4444444444440,4444444444509)⟩,⟨(4747636738191,4747636738218),
    (6666666666663,6666666666715),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (6666666666663,6666666666715),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100 :=
  adaptiveCornerCheck_split box_101100 false check_1011000 check_1011001

private def box_101101 : RayRectangle := box_10110.half true true

private theorem check_101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101101 :=
  adaptiveCornerCheck_omitted (r:=box_101101) (main:=2) ![⟨(2112786109142,2112786109167),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3333333333331,3333333333358),
    (4444444444440,4444444444509),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110 :=
  adaptiveCornerCheck_split box_10110 true check_101100 check_101101

private def box_10111 : RayRectangle := box_1011.half false true

private theorem check_10111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10111 :=
  adaptiveCornerCheck_omitted (r:=box_10111) (main:=2) ![⟨(370370370368,370370370380),
    (4444444444440,4444444444509),
    (0,0)⟩,⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (0,0),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011 :=
  adaptiveCornerCheck_split box_1011 false check_10110 check_10111

private theorem check_101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101 :=
  adaptiveCornerCheck_split box_101 true check_1010 check_1011

private theorem check_10 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10 :=
  adaptiveCornerCheck_split box_10 false check_100 check_101

def weights : Fin 10 → Fin 4 → ℚ := ![![(31/240:ℚ), (209/480:ℚ), (209/480:ℚ), (0:ℚ)], ![(1023/8000:ℚ), (6897/16000:ℚ), (6897/16000:ℚ), (1/100:ℚ)], ![(1/10:ℚ), (9/20:ℚ), (9/20:ℚ), (0:ℚ)], ![(99/1000:ℚ), (891/2000:ℚ), (891/2000:ℚ), (1/100:ℚ)], ![(31/240:ℚ), (499/1200:ℚ), (91/200:ℚ), (0:ℚ)], ![(1023/8000:ℚ), (16467/40000:ℚ), (9009/20000:ℚ), (1/100:ℚ)], ![(137/1200:ℚ), (499/1200:ℚ), (47/100:ℚ), (0:ℚ)], ![(4521/40000:ℚ), (16467/40000:ℚ), (4653/10000:ℚ), (1/100:ℚ)], ![(1/10:ℚ), (43/100:ℚ), (47/100:ℚ), (0:ℚ)], ![(99/1000:ℚ), (4257/10000:ℚ), (4653/10000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 10 → Fin 3 → ℚ := ![![(209/480:ℚ), (209/480:ℚ), (31/240:ℚ)], ![(1802234943/4194304000:ℚ), (454174677/1048576000:ℚ), (575370349/4194304000:ℚ)], ![(9/20:ℚ), (9/20:ℚ), (1/10:ℚ)], ![(232685229/524288000:ℚ), (3756390879/8388608000:ℚ), (909253457/8388608000:ℚ)], ![(91/200:ℚ), (499/1200:ℚ), (31/240:ℚ)], ![(18780999393/41943040000:ℚ), (2175908999/5242880000:ℚ), (1150953723/8388608000:ℚ)], ![(47/100:ℚ), (499/1200:ℚ), (137/1200:ℚ)], ![(9705881931/20971520000:ℚ), (4349371773/10485760000:ℚ), (2566894523/20971520000:ℚ)], ![(47/100:ℚ), (43/100:ℚ), (1/10:ℚ)], ![(2427809839/5242880000:ℚ), (17972295103/41943040000:ℚ), (909653237/8388608000:ℚ)]]

theorem verified (x y : ℝ) (hx : ((-1:ℚ):ℝ)≤x ∧ x≤((0:ℚ):ℝ)) (hy : ((0:ℚ):ℝ)≤y ∧ y≤((1:ℚ):ℝ)) :
    ∃ h, ∀ j : Fin 10, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 2 x y) h := by
  have hX : box_10.horizontal.Contains x := hx
  have hY : box_10.vertical.Contains y := hy
  obtain ⟨h,H⟩ := check_10 x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaExplicitZeroBox01010Ray2PackedKeep75_1P1
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ,
      (((((-1:ℚ):ℝ)≤x ∧ x≤((1:ℚ):ℝ)) ∧ (((-1:ℚ):ℝ)≤y ∧ y≤((0:ℚ):ℝ))) ∨
      ((((-1:ℚ):ℝ)≤x ∧ x≤((0:ℚ):ℝ)) ∧ (((0:ℚ):ℝ)≤y ∧ y≤((1:ℚ):ℝ)))) →
      let z : Fin 3 → ℝ := ![x, y, 1]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 10 → Fin 4 → ℚ := ![![(31/240:ℚ), (209/480:ℚ), (209/480:ℚ), (0:ℚ)], ![(1023/8000:ℚ), (6897/16000:ℚ), (6897/16000:ℚ), (1/100:ℚ)], ![(1/10:ℚ), (9/20:ℚ), (9/20:ℚ), (0:ℚ)], ![(99/1000:ℚ), (891/2000:ℚ), (891/2000:ℚ), (1/100:ℚ)], ![(31/240:ℚ), (499/1200:ℚ), (91/200:ℚ), (0:ℚ)], ![(1023/8000:ℚ), (16467/40000:ℚ), (9009/20000:ℚ), (1/100:ℚ)], ![(137/1200:ℚ), (499/1200:ℚ), (47/100:ℚ), (0:ℚ)], ![(4521/40000:ℚ), (16467/40000:ℚ), (4653/10000:ℚ), (1/100:ℚ)], ![(1/10:ℚ), (43/100:ℚ), (47/100:ℚ), (0:ℚ)], ![(99/1000:ℚ), (4257/10000:ℚ), (4653/10000:ℚ), (1/100:ℚ)]]
      let A : Fin 10 → Fin 3 → ℚ := ![![(209/480:ℚ), (209/480:ℚ), (31/240:ℚ)], ![(1802234943/4194304000:ℚ), (454174677/1048576000:ℚ), (575370349/4194304000:ℚ)], ![(9/20:ℚ), (9/20:ℚ), (1/10:ℚ)], ![(232685229/524288000:ℚ), (3756390879/8388608000:ℚ), (909253457/8388608000:ℚ)], ![(91/200:ℚ), (499/1200:ℚ), (31/240:ℚ)], ![(18780999393/41943040000:ℚ), (2175908999/5242880000:ℚ), (1150953723/8388608000:ℚ)], ![(47/100:ℚ), (499/1200:ℚ), (137/1200:ℚ)], ![(9705881931/20971520000:ℚ), (4349371773/10485760000:ℚ), (2566894523/20971520000:ℚ)], ![(47/100:ℚ), (43/100:ℚ), (1/10:ℚ)], ![(2427809839/5242880000:ℚ), (17972295103/41943040000:ℚ), (909653237/8388608000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 10,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hr
  rcases hr with hr | hr
  · obtain ⟨h,H⟩ := HlawkaExplicitZeroBox01010Ray2PackedKeep75_1P0.verified x y hr.1 hr.2
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaExplicitZeroBox01010Ray2PackedKeep75_1P1.verified x y hr.1 hr.2
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj

#print axioms solution
