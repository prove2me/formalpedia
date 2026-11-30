-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.uniform_far_ray_second_band
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T08:50:47.750232+00:00
-- url     : https://prove2.me/submissions/f9705726-566e-4d44-bd35-cec93f2df445

import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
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
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false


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
private def RatInterval.radius (r : RatInterval) : ℚ := (r.hi-r.lo)/2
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
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 2000000

def uniformRadius : ℚ := 13/200
def uniformAxisGain : ℚ := 67/50
def uniformTailSplit : ℚ := 7/25

structure PowerRangeWitness where
  lower : PowerIntervalCertificate
  upper : PowerIntervalCertificate

def PowerRangeWitness.result (data : PowerRangeWitness) : RatInterval :=
  ⟨data.lower.values.lo,data.upper.values.hi⟩

def PowerRangeWitness.Valid (data : PowerRangeWitness) (base exponent : RatInterval) : Prop :=
  0≤base.lo ∧ data.lower.Valid base.lo exponent.lo exponent.hi ∧
    data.upper.Valid base.hi exponent.lo exponent.hi

instance (data : PowerRangeWitness) (base exponent : RatInterval) : Decidable (data.Valid base exponent) := by
  unfold PowerRangeWitness.Valid
  infer_instance

theorem PowerRangeWitness.sound {data : PowerRangeWitness} {base exponent : RatInterval} {x q : ℝ}
    (H : data.Valid base exponent) (hE : 0<exponent.lo) (hx : base.Contains x) (hq : exponent.Contains q) :
    data.result.Contains (x^q) :=
  RatInterval.contains_rpow_of_certificates hx hq H.1 hE H.2.1 H.2.2

def farRectRoot : RayRectangle := ⟨⟨0,1⟩,⟨0,1⟩⟩
def farExponent : RatInterval := ⟨39624/25000,396241/250000⟩

def farInputs (r : RayRectangle) : Fin (2+4) → RatInterval :=
  let A := RatInterval.point 1
  let B := RatInterval.point (-1)
  let x := r.horizontal
  let y := r.vertical
  Fin.addCases ![x,y]
    ![((A.add x).add y).absolute,((A.sub x).sub y).absolute,
      ((B.add x).sub y).absolute,((B.sub x).add y).absolute]

noncomputable def farValues (x y : ℝ) : Fin (2+4) → ℝ :=
  Fin.addCases ![x,y] ![|1+x+y|,|1-x-y|,|-1+x-y|,|-1-x+y|]

theorem farInputs_sound {r : RayRectangle} {x y : ℝ}
    (hx : r.horizontal.Contains x) (hy : r.vertical.Contains y) (i : Fin (2+4)) :
    (farInputs r i).Contains (farValues x y i) := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · fin_cases j
    · exact hx
    · exact hy
  · have hp : (RatInterval.point 1).Contains (1:ℝ) := by
      norm_num [RatInterval.point,RatInterval.Contains]
    have hn : (RatInterval.point (-1)).Contains (-1:ℝ) := by
      norm_num [RatInterval.point,RatInterval.Contains]
    fin_cases j
    · exact RatInterval.contains_absolute (RatInterval.contains_add (RatInterval.contains_add hp hx) hy)
    · exact RatInterval.contains_absolute (RatInterval.contains_sub (RatInterval.contains_sub hp hx) hy)
    · exact RatInterval.contains_absolute (RatInterval.contains_sub (RatInterval.contains_add hn hx) hy)
    · exact RatInterval.contains_absolute (RatInterval.contains_add (RatInterval.contains_sub hn hx) hy)

def farMomentsBound (data : Fin (2+4) → PowerRangeWitness) (i : Fin 4) : RatInterval :=
  ((data (Fin.natAdd 2 i)).result).scale (1/3)

noncomputable def farMoments (q x y : ℝ) (i : Fin 4) : ℝ :=
  (farValues x y (Fin.natAdd 2 i))^q/3

def farSlackBound (data : Fin (2+4) → PowerRangeWitness) : RatInterval :=
  (((((RatInterval.point 1).add (data 0).result).add (data 1).result).scale (1/3)).sub
    ((RatInterval.sum (farMomentsBound data)).scale (1/4))).sub
    (RatInterval.point (uniformAxisGain*uniformRadius^2))

noncomputable def farSlack (q x y : ℝ) : ℝ :=
  (1+x^q+y^q)/3-(∑ i,farMoments q x y i)/4-
      ((uniformAxisGain:ℝ)*(uniformRadius:ℝ)^2)

def allPairs {R : Type*} [Add R] (f : Fin 4 → Fin 4 → R) : R :=
  f 0 1+f 0 2+f 0 3+f 1 2+f 1 3+f 2 3

def farVarianceUpper (data : Fin (2+4) → PowerRangeWitness) : ℚ :=
  (allPairs fun i j => ((farMomentsBound data i).sub (farMomentsBound data j)).absUpper^2)/4

noncomputable def farVariance (q x y : ℝ) : ℝ :=
  (allPairs fun i j => (farMoments q x y i-farMoments q x y j)^2)/4

def FarRectValid (r : RayRectangle) (data : Fin (2+4) → PowerRangeWitness) : Prop :=
  (∀ i,(data i).Valid (farInputs r i) farExponent) ∧
    0≤(farSlackBound data).lo ∧
    uniformRadius^2*farVarianceUpper data≤(farSlackBound data).lo^2

instance (r : RayRectangle) (data : Fin (2+4) → PowerRangeWitness) : Decidable (FarRectValid r data) := by
  unfold FarRectValid
  infer_instance

theorem farRect_sound {r : RayRectangle} {data : Fin (2+4) → PowerRangeWitness} {x y : ℝ}
    (H : FarRectValid r data) (hx : r.horizontal.Contains x) (hy : r.vertical.Contains y) :
    0≤farSlack criticalQ x y ∧
      (uniformRadius:ℝ)^2*farVariance criticalQ x y≤(farSlack criticalQ x y)^2 := by
  have hpow (i : Fin (2+4)) : (data i).result.Contains ((farValues x y i)^criticalQ) :=
    PowerRangeWitness.sound (H.1 i) (by norm_num [farExponent]) (farInputs_sound hx hy i)
      criticalQ_rational_bounds
  have hM (i : Fin 4) : (farMomentsBound data i).Contains (farMoments criticalQ x y i) := by
    have hm := RatInterval.contains_scale (hpow (Fin.natAdd 2 i)) (1/3)
    convert hm using 1 <;> first | rfl | simp only [farMoments,one_div,Rat.cast_div,Rat.cast_one] <;> ring
  have hh (i j : Fin 4) :
      (farMoments criticalQ x y i-farMoments criticalQ x y j)^2≤
        (((farMomentsBound data i).sub (farMomentsBound data j)).absUpper:ℝ)^2 := by
    have H := RatInterval.abs_le_upper (RatInterval.contains_sub (hM i) (hM j))
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) H 2
  have hv : farVariance criticalQ x y≤(farVarianceUpper data:ℝ) := by
    unfold farVariance farVarianceUpper
    simp only [allPairs,Rat.cast_div,Rat.cast_ofNat,Rat.cast_add,Rat.cast_pow]
    exact div_le_div_of_nonneg_right (add_le_add (add_le_add (add_le_add (add_le_add
      (add_le_add (hh 0 1) (hh 0 2)) (hh 0 3)) (hh 1 2)) (hh 1 3)) (hh 2 3)) (by norm_num)
  have hxP : (data 0).result.Contains (x^criticalQ) := hpow 0
  have hyP : (data 1).result.Contains (y^criticalQ) := hpow 1
  have hS := RatInterval.contains_sub
    (RatInterval.contains_sub (RatInterval.contains_scale
      (RatInterval.contains_add (RatInterval.contains_add (RatInterval.point_contains 1) hxP) hyP) (1/3))
      (RatInterval.contains_scale (RatInterval.contains_sum hM) (1/4)))
    (RatInterval.point_contains (uniformAxisGain*uniformRadius^2))
  have hBound : (farSlackBound data).Contains (farSlack criticalQ x y) := by
    convert hS using 1 <;> first | rfl |
      simp only [farSlack,Rat.cast_pow,Rat.cast_mul,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] <;> ring
  have hs : (0:ℝ)≤(farSlackBound data).lo := by exact_mod_cast H.2.1
  have hv' : (uniformRadius:ℝ)^2*(farVarianceUpper data:ℝ)≤((farSlackBound data).lo:ℝ)^2 := by
    exact_mod_cast H.2.2
  exact ⟨hs.trans hBound.1,(mul_le_mul_of_nonneg_left hv (sq_nonneg _)).trans
    (hv'.trans (pow_le_pow_left₀ hs hBound.1 2))⟩

inductive UniformFarTree where
  | excluded
  | leaf (data : Fin (2+4) → PowerRangeWitness)
  | split (axis : Bool) (first last : UniformFarTree)

def UniformFarTree.Valid (r : RayRectangle) : UniformFarTree → Prop
  | .excluded => r.horizontal.hi<r.vertical.lo ∨ r.horizontal.hi+r.vertical.hi<uniformTailSplit
  | .leaf data => FarRectValid r data
  | .split axis first last => first.Valid (r.half axis false) ∧ last.Valid (r.half axis true)

instance UniformFarTree.validDecidable (r : RayRectangle) (tree : UniformFarTree) :
    Decidable (tree.Valid r) :=
  match tree with
  | .excluded => inferInstanceAs
      (Decidable (r.horizontal.hi<r.vertical.lo ∨ r.horizontal.hi+r.vertical.hi<uniformTailSplit))
  | .leaf data => inferInstanceAs (Decidable (FarRectValid r data))
  | .split axis first last =>
    @instDecidableAnd _ _ (UniformFarTree.validDecidable (r.half axis false) first)
      (UniformFarTree.validDecidable (r.half axis true) last)

theorem UniformFarTree.sound {tree : UniformFarTree} {r : RayRectangle} {x y : ℝ}
    (H : tree.Valid r) (hx : r.horizontal.Contains x) (hy : r.vertical.Contains y)
    (hOrder : y≤x) (hTail : (uniformTailSplit:ℝ)≤x+y) :
    0≤farSlack criticalQ x y ∧
      (uniformRadius:ℝ)^2*farVariance criticalQ x y≤(farSlack criticalQ x y)^2 := by
  induction tree generalizing r with
  | excluded =>
    have h : r.horizontal.hi<r.vertical.lo ∨ r.horizontal.hi+r.vertical.hi<uniformTailSplit := H
    rcases h with h | h
    · have J : (r.horizontal.hi:ℝ)<r.vertical.lo := by exact_mod_cast h
      exact False.elim ((hx.2.trans_lt J).not_ge (hy.1.trans hOrder))
    · have J : (r.horizontal.hi:ℝ)+(r.vertical.hi:ℝ)<uniformTailSplit := by exact_mod_cast h
      exact False.elim (((add_le_add hx.2 hy.2).trans_lt J).not_ge hTail)
  | leaf data => exact farRect_sound H hx hy
  | split axis first last left right =>
    obtain ⟨side,Hx,Hy⟩ := r.half_covers hx hy axis
    cases side
    · exact left H.1 Hx Hy
    · exact right H.2 Hx Hy


end HlawkaSchatten.Threshold
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 18000000

private structure FarPower where
  base : ℚ
  cert : PowerIntervalCertificate
  checked : cert.Valid base farExponent.lo farExponent.hi

private abbrev farRanges (p : Fin (2+4) → FarPower × FarPower)
    (i : Fin (2+4)) : PowerRangeWitness :=
  ⟨(p i).1.cert,(p i).2.cert⟩

private theorem farRanges_valid (r : RayRectangle) (p : Fin (2+4) → FarPower × FarPower)
    (hb : ∀ i, (farInputs r i).lo=(p i).1.base ∧
      (farInputs r i).hi=(p i).2.base ∧ 0≤(farInputs r i).lo)
    (hs : 0≤(farSlackBound (farRanges p)).lo ∧
      uniformRadius^2*farVarianceUpper (farRanges p)≤(farSlackBound (farRanges p)).lo^2) :
    (UniformFarTree.leaf (farRanges p)).Valid r := by
  refine ⟨fun i => ?_,hs⟩
  obtain ⟨hl,hh,hpos⟩ := hb i
  change 0≤(farInputs r i).lo ∧
    (p i).1.cert.Valid (farInputs r i).lo farExponent.lo farExponent.hi ∧
    (p i).2.cert.Valid (farInputs r i).hi farExponent.lo farExponent.hi
  exact ⟨hpos,hl.symm ▸ (p i).1.checked,hh.symm ▸ (p i).2.checked⟩

private def rect_001 : RayRectangle := ((((farRectRoot).half false false).half true false).half false true)

private def rect_0010 : RayRectangle := (rect_001.half true false)

private def rect_00100 : RayRectangle := (rect_0010.half false false)

private def rect_001000 : RayRectangle := (rect_00100.half true false)

private def rect_0010000 : RayRectangle := (rect_001000.half false false)

private def rect_00100000 : RayRectangle := (rect_0010000.half true false)

private def rect_001000000 : RayRectangle := (rect_00100000.half false false)

private def rect_0010000000 : RayRectangle := (rect_001000000.half true false)

private def rect_00100000000 : RayRectangle := (rect_0010000000.half false false)

private def rect_001000000000 : RayRectangle := (rect_00100000000.half true false)

private def rect_0010000000000 : RayRectangle := (rect_001000000000.half false false)

private def far_node_0010000000000 : UniformFarTree := .excluded

private theorem far_node_0010000000000_valid : far_node_0010000000000.Valid rect_0010000000000 := by decide +kernel

private def rect_0010000000001 : RayRectangle := (rect_001000000000.half false true)

private def rect_00100000000010 : RayRectangle := (rect_0010000000001.half true false)

private def far_node_00100000000010 : UniformFarTree := .excluded

private theorem far_node_00100000000010_valid : far_node_00100000000010.Valid rect_00100000000010 := by decide +kernel

private def rect_00100000000011 : RayRectangle := (rect_0010000000001.half true true)

private def power_0 : FarPower := ⟨(33/128:ℚ), ⟨⟨(1166643016933/10000000000000:ℚ), (583324671299/5000000000000:ℚ)⟩, ⟨33, 32, -2⟩, ⟨1166643016933, 625000000000, -4⟩, ⟨583324671299, 312500000000, -4⟩⟩, by decide +kernel⟩

private def power_1 : FarPower := ⟨(17/64:ℚ), ⟨⟨(1223170526953/10000000000000:ℚ), (611588506527/5000000000000:ℚ)⟩, ⟨17, 16, -2⟩, ⟨1223170526953, 625000000000, -4⟩, ⟨611588506527, 312500000000, -4⟩⟩, by decide +kernel⟩

private def power_2 : FarPower := ⟨(1/128:ℚ), ⟨⟨(1143110111/2500000000000:ℚ), (4572529191/10000000000000:ℚ)⟩, ⟨1, 1, -7⟩, ⟨2286220222, 1220703125, -12⟩, ⟨4572529191, 2441406250, -12⟩⟩, by decide +kernel⟩

private def power_3 : FarPower := ⟨(1/64:ℚ), ⟨⟨(13717335591/10000000000000:ℚ), (13717563791/10000000000000:ℚ)⟩, ⟨1, 1, -6⟩, ⟨13717335591, 9765625000, -10⟩, ⟨13717563791, 9765625000, -10⟩⟩, by decide +kernel⟩

private def power_4 : FarPower := ⟨(81/64:ℚ), ⟨⟨(7263056260853/5000000000000:ℚ), (113485361009/78125000000:ℚ)⟩, ⟨81, 64, 0⟩, ⟨7263056260853, 5000000000000, 0⟩, ⟨113485361009, 78125000000, 0⟩⟩, by decide +kernel⟩

private def power_5 : FarPower := ⟨(41/32:ℚ), ⟨⟨(1851421935527/1250000000000:ℚ), (3702847541851/2500000000000:ℚ)⟩, ⟨41, 32, 0⟩, ⟨1851421935527, 1250000000000, 0⟩, ⟨3702847541851, 2500000000000, 0⟩⟩, by decide +kernel⟩

private def power_6 : FarPower := ⟨(23/32:ℚ), ⟨⟨(5924900585161/10000000000000:ℚ), (2962454205883/5000000000000:ℚ)⟩, ⟨23, 16, -1⟩, ⟨5924900585161, 5000000000000, -1⟩, ⟨2962454205883, 2500000000000, -1⟩⟩, by decide +kernel⟩

private def power_7 : FarPower := ⟨(47/64:ℚ), ⟨⟨(122606831353/200000000000:ℚ), (3065174569137/5000000000000:ℚ)⟩, ⟨47, 32, -1⟩, ⟨122606831353, 100000000000, -1⟩, ⟨3065174569137, 2500000000000, -1⟩⟩, by decide +kernel⟩

private def power_8 : FarPower := ⟨(95/128:ℚ), ⟨⟨(6234028365041/10000000000000:ℚ), (1246807159967/2000000000000:ℚ)⟩, ⟨95, 64, -1⟩, ⟨6234028365041, 5000000000000, -1⟩, ⟨1246807159967, 1000000000000, -1⟩⟩, by decide +kernel⟩

private def power_9 : FarPower := ⟨(97/128:ℚ), ⟨⟨(1288664095201/2000000000000:ℚ), (80541595293/125000000000:ℚ)⟩, ⟨97, 64, -1⟩, ⟨1288664095201, 1000000000000, -1⟩, ⟨80541595293, 62500000000, -1⟩⟩, by decide +kernel⟩

private def power_10 : FarPower := ⟨(159/128:ℚ), ⟨⟨(1762758776659/1250000000000:ℚ), (7051041223383/5000000000000:ℚ)⟩, ⟨159, 128, 0⟩, ⟨1762758776659, 1250000000000, 0⟩, ⟨7051041223383, 5000000000000, 0⟩⟩, by decide +kernel⟩

private def power_11 : FarPower := ⟨(161/128:ℚ), ⟨⟨(179803126837/125000000000:ℚ), (14384263344467/10000000000000:ℚ)⟩, ⟨161, 128, 0⟩, ⟨179803126837, 125000000000, 0⟩, ⟨14384263344467, 10000000000000, 0⟩⟩, by decide +kernel⟩

private def far_node_00100000000011_ranges : Fin (2+4) → FarPower × FarPower := ![(power_0,power_1),(power_2,power_3),(power_4,power_5),(power_6,power_7),(power_8,power_9),(power_10,power_11)]

private def far_node_00100000000011 : UniformFarTree := .leaf (farRanges far_node_00100000000011_ranges)

private theorem far_node_00100000000011_valid : far_node_00100000000011.Valid rect_00100000000011 := farRanges_valid rect_00100000000011 far_node_00100000000011_ranges (by decide +kernel) (by decide +kernel)

private def far_node_0010000000001 : UniformFarTree := .split true far_node_00100000000010 far_node_00100000000011

private theorem far_node_0010000000001_valid : far_node_0010000000001.Valid rect_0010000000001 := ⟨far_node_00100000000010_valid, far_node_00100000000011_valid⟩

private def far_node_001000000000 : UniformFarTree := .split false far_node_0010000000000 far_node_0010000000001

private theorem far_node_001000000000_valid : far_node_001000000000.Valid rect_001000000000 := ⟨far_node_0010000000000_valid, far_node_0010000000001_valid⟩

private def rect_001000000001 : RayRectangle := (rect_00100000000.half true true)

private def rect_0010000000010 : RayRectangle := (rect_001000000001.half false false)

private def rect_00100000000100 : RayRectangle := (rect_0010000000010.half true false)

private def rect_001000000001000 : RayRectangle := (rect_00100000000100.half false false)

private def far_node_001000000001000 : UniformFarTree := .excluded

private theorem far_node_001000000001000_valid : far_node_001000000001000.Valid rect_001000000001000 := by decide +kernel

private def rect_001000000001001 : RayRectangle := (rect_00100000000100.half false true)

private def power_12 : FarPower := ⟨(65/256:ℚ), ⟨⟨(569375481197/5000000000000:ℚ), (35586162699/312500000000:ℚ)⟩, ⟨65, 64, -2⟩, ⟨569375481197, 312500000000, -4⟩, ⟨35586162699, 19531250000, -4⟩⟩, by decide +kernel⟩

private def power_13 : FarPower := ⟨(3/128:ℚ), ⟨⟨(1304181617/500000000000:ℚ), (26084023957/10000000000000:ℚ)⟩, ⟨3, 2, -6⟩, ⟨1304181617, 976562500, -9⟩, ⟨26084023957, 19531250000, -9⟩⟩, by decide +kernel⟩

private def power_14 : FarPower := ⟨(325/256:ℚ), ⟨⟨(7298618115709/5000000000000:ℚ), (14597250165817/10000000000000:ℚ)⟩, ⟨325, 256, 0⟩, ⟨7298618115709, 5000000000000, 0⟩, ⟨14597250165817, 10000000000000, 0⟩⟩, by decide +kernel⟩

private def power_15 : FarPower := ⟨(187/256:ℚ), ⟨⟨(243149568397/400000000000:ℚ), (6078746846503/10000000000000:ℚ)⟩, ⟨187, 128, -1⟩, ⟨243149568397, 200000000000, -1⟩, ⟨6078746846503, 5000000000000, -1⟩⟩, by decide +kernel⟩

private def power_16 : FarPower := ⟨(197/256:ℚ), ⟨⟨(825244678117/1250000000000:ℚ), (66019643431/100000000000:ℚ)⟩, ⟨197, 128, -1⟩, ⟨825244678117, 625000000000, -1⟩, ⟨66019643431, 50000000000, -1⟩⟩, by decide +kernel⟩

private def power_17 : FarPower := ⟨(315/256:ℚ), ⟨⟨(217059253929/156250000000:ℚ), (3472950943957/2500000000000:ℚ)⟩, ⟨315, 256, 0⟩, ⟨217059253929, 156250000000, 0⟩, ⟨3472950943957, 2500000000000, 0⟩⟩, by decide +kernel⟩

private def far_node_001000000001001_ranges : Fin (2+4) → FarPower × FarPower := ![(power_12,power_0),(power_3,power_13),(power_14,power_5),(power_6,power_15),(power_9,power_16),(power_17,power_10)]

private def far_node_001000000001001 : UniformFarTree := .leaf (farRanges far_node_001000000001001_ranges)

private theorem far_node_001000000001001_valid : far_node_001000000001001.Valid rect_001000000001001 := farRanges_valid rect_001000000001001 far_node_001000000001001_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00100000000100 : UniformFarTree := .split false far_node_001000000001000 far_node_001000000001001

private theorem far_node_00100000000100_valid : far_node_00100000000100.Valid rect_00100000000100 := ⟨far_node_001000000001000_valid, far_node_001000000001001_valid⟩

private def rect_00100000000101 : RayRectangle := (rect_0010000000010.half true true)

private def rect_001000000001010 : RayRectangle := (rect_00100000000101.half false false)

private def power_18 : FarPower := ⟨(1/4:ℚ), ⟨⟨(277777200433/2500000000000:ℚ), (138889370381/1250000000000:ℚ)⟩, ⟨1, 1, -2⟩, ⟨277777200433, 156250000000, -4⟩, ⟨138889370381, 78125000000, -4⟩⟩, by decide +kernel⟩

private def power_19 : FarPower := ⟨(1/32:ℚ), ⟨⟨(20576024771/5000000000000:ℚ), (20576310019/5000000000000:ℚ)⟩, ⟨1, 1, -5⟩, ⟨20576024771, 19531250000, -8⟩, ⟨20576310019, 19531250000, -8⟩⟩, by decide +kernel⟩

private def power_20 : FarPower := ⟨(163/128:ℚ), ⟨⟨(1466848807047/1000000000000:ℚ), (1833562781643/1250000000000:ℚ)⟩, ⟨163, 128, 0⟩, ⟨1466848807047, 1000000000000, 0⟩, ⟨1833562781643, 1250000000000, 0⟩⟩, by decide +kernel⟩

private def power_21 : FarPower := ⟨(329/256:ℚ), ⟨⟨(7441505367241/5000000000000:ℚ), (1488302566991/1000000000000:ℚ)⟩, ⟨329, 256, 0⟩, ⟨7441505367241, 5000000000000, 0⟩, ⟨1488302566991, 1000000000000, 0⟩⟩, by decide +kernel⟩

private def power_22 : FarPower := ⟨(183/256:ℚ), ⟨⟨(5873945065771/10000000000000:ℚ), (1468488238277/2500000000000:ℚ)⟩, ⟨183, 128, -1⟩, ⟨5873945065771, 5000000000000, -1⟩, ⟨1468488238277, 1250000000000, -1⟩⟩, by decide +kernel⟩

private def power_23 : FarPower := ⟨(93/128:ℚ), ⟨⟨(1205459604087/2000000000000:ℚ), (301365286083/500000000000:ℚ)⟩, ⟨93, 64, -1⟩, ⟨1205459604087, 1000000000000, -1⟩, ⟨301365286083, 250000000000, -1⟩⟩, by decide +kernel⟩

private def power_24 : FarPower := ⟨(25/32:ℚ), ⟨⟨(6762013876649/10000000000000:ℚ), (338101027687/500000000000:ℚ)⟩, ⟨25, 16, -1⟩, ⟨6762013876649, 5000000000000, -1⟩, ⟨338101027687, 250000000000, -1⟩⟩, by decide +kernel⟩

private def power_25 : FarPower := ⟨(39/32:ℚ), ⟨⟨(6841341256769/5000000000000:ℚ), (3420673335173/2500000000000:ℚ)⟩, ⟨39, 32, 0⟩, ⟨6841341256769, 5000000000000, 0⟩, ⟨3420673335173, 2500000000000, 0⟩⟩, by decide +kernel⟩

private def far_node_001000000001010_ranges : Fin (2+4) → FarPower × FarPower := ![(power_18,power_12),(power_13,power_19),(power_20,power_21),(power_22,power_23),(power_16,power_24),(power_25,power_17)]

private def far_node_001000000001010 : UniformFarTree := .leaf (farRanges far_node_001000000001010_ranges)

private theorem far_node_001000000001010_valid : far_node_001000000001010.Valid rect_001000000001010 := farRanges_valid rect_001000000001010 far_node_001000000001010_ranges (by decide +kernel) (by decide +kernel)

private def rect_001000000001011 : RayRectangle := (rect_00100000000101.half false true)

private def power_26 : FarPower := ⟨(327/256:ℚ), ⟨⟨(14739867875591/10000000000000:ℚ), (7369941153931/5000000000000:ℚ)⟩, ⟨327, 256, 0⟩, ⟨14739867875591, 10000000000000, 0⟩, ⟨7369941153931, 5000000000000, 0⟩⟩, by decide +kernel⟩

private def power_27 : FarPower := ⟨(165/128:ℚ), ⟨⟨(7477386732611/5000000000000:ℚ), (14954788654211/10000000000000:ℚ)⟩, ⟨165, 128, 0⟩, ⟨7477386732611, 5000000000000, 0⟩, ⟨14954788654211, 10000000000000, 0⟩⟩, by decide +kernel⟩

private def power_28 : FarPower := ⟨(91/128:ℚ), ⟨⟨(232926086699/400000000000:ℚ), (5823160114241/10000000000000:ℚ)⟩, ⟨91, 64, -1⟩, ⟨232926086699, 200000000000, -1⟩, ⟨5823160114241, 5000000000000, -1⟩⟩, by decide +kernel⟩

private def power_29 : FarPower := ⟨(185/256:ℚ), ⟨⟨(1494004589561/2500000000000:ℚ), (1494006530703/2500000000000:ℚ)⟩, ⟨185, 128, -1⟩, ⟨1494004589561, 1250000000000, -1⟩, ⟨1494006530703, 1250000000000, -1⟩⟩, by decide +kernel⟩

private def power_30 : FarPower := ⟨(49/64:ℚ), ⟨⟨(6548920275569/10000000000000:ℚ), (6548927271467/10000000000000:ℚ)⟩, ⟨49, 32, -1⟩, ⟨6548920275569, 5000000000000, -1⟩, ⟨6548927271467, 5000000000000, -1⟩⟩, by decide +kernel⟩

private def power_31 : FarPower := ⟨(199/256:ℚ), ⟨⟨(1341700911079/2000000000000:ℚ), (1677127828539/2500000000000:ℚ)⟩, ⟨199, 128, -1⟩, ⟨1341700911079, 1000000000000, -1⟩, ⟨1677127828539, 1250000000000, -1⟩⟩, by decide +kernel⟩

private def power_32 : FarPower := ⟨(313/256:ℚ), ⟨⟨(6876127835583/5000000000000:ℚ), (13752266729403/10000000000000:ℚ)⟩, ⟨313, 256, 0⟩, ⟨6876127835583, 5000000000000, 0⟩, ⟨13752266729403, 10000000000000, 0⟩⟩, by decide +kernel⟩

private def power_33 : FarPower := ⟨(79/64:ℚ), ⟨⟨(6980877665261/5000000000000:ℚ), (2792353417989/2000000000000:ℚ)⟩, ⟨79, 64, 0⟩, ⟨6980877665261, 5000000000000, 0⟩, ⟨2792353417989, 2000000000000, 0⟩⟩, by decide +kernel⟩

private def far_node_001000000001011_ranges : Fin (2+4) → FarPower × FarPower := ![(power_12,power_0),(power_13,power_19),(power_26,power_27),(power_28,power_29),(power_30,power_31),(power_32,power_33)]

private def far_node_001000000001011 : UniformFarTree := .leaf (farRanges far_node_001000000001011_ranges)

private theorem far_node_001000000001011_valid : far_node_001000000001011.Valid rect_001000000001011 := farRanges_valid rect_001000000001011 far_node_001000000001011_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00100000000101 : UniformFarTree := .split false far_node_001000000001010 far_node_001000000001011

private theorem far_node_00100000000101_valid : far_node_00100000000101.Valid rect_00100000000101 := ⟨far_node_001000000001010_valid, far_node_001000000001011_valid⟩

private def far_node_0010000000010 : UniformFarTree := .split true far_node_00100000000100 far_node_00100000000101

private theorem far_node_0010000000010_valid : far_node_0010000000010.Valid rect_0010000000010 := ⟨far_node_00100000000100_valid, far_node_00100000000101_valid⟩

private def rect_0010000000011 : RayRectangle := (rect_001000000001.half false true)

private def rect_00100000000110 : RayRectangle := (rect_0010000000011.half true false)

private def power_34 : FarPower := ⟨(3/4:ℚ), ⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩, by decide +kernel⟩

private def power_35 : FarPower := ⟨(5/4:ℚ), ⟨⟨(3560725566689/2500000000000:ℚ), (3560728744903/2500000000000:ℚ)⟩, ⟨5, 4, 0⟩, ⟨3560725566689, 2500000000000, 0⟩, ⟨3560728744903, 2500000000000, 0⟩⟩, by decide +kernel⟩

private def far_node_00100000000110_ranges : Fin (2+4) → FarPower × FarPower := ![(power_0,power_1),(power_3,power_13),(power_20,power_27),(power_28,power_23),(power_34,power_30),(power_33,power_35)]

private def far_node_00100000000110 : UniformFarTree := .leaf (farRanges far_node_00100000000110_ranges)

private theorem far_node_00100000000110_valid : far_node_00100000000110.Valid rect_00100000000110 := farRanges_valid rect_00100000000110 far_node_00100000000110_ranges (by decide +kernel) (by decide +kernel)

private def rect_00100000000111 : RayRectangle := (rect_0010000000011.half true true)

private def power_36 : FarPower := ⟨(83/64:ℚ), ⟨⟨(3019736145383/2000000000000:ℚ), (15098696426989/10000000000000:ℚ)⟩, ⟨83, 64, 0⟩, ⟨3019736145383, 2000000000000, 0⟩, ⟨15098696426989, 10000000000000, 0⟩⟩, by decide +kernel⟩

private def power_37 : FarPower := ⟨(45/64:ℚ), ⟨⟨(357628482379/625000000000:ℚ), (89407246559/156250000000:ℚ)⟩, ⟨45, 32, -1⟩, ⟨357628482379, 312500000000, -1⟩, ⟨89407246559, 78125000000, -1⟩⟩, by decide +kernel⟩

private def power_38 : FarPower := ⟨(99/128:ℚ), ⟨⟨(1663788073811/2500000000000:ℚ), (3327579567181/5000000000000:ℚ)⟩, ⟨99, 64, -1⟩, ⟨1663788073811, 1250000000000, -1⟩, ⟨3327579567181, 2500000000000, -1⟩⟩, by decide +kernel⟩

private def power_39 : FarPower := ⟨(157/128:ℚ), ⟨⟨(6910979487267/5000000000000:ℚ), (13821970265177/10000000000000:ℚ)⟩, ⟨157, 128, 0⟩, ⟨6910979487267, 5000000000000, 0⟩, ⟨13821970265177, 10000000000000, 0⟩⟩, by decide +kernel⟩

private def far_node_00100000000111_ranges : Fin (2+4) → FarPower × FarPower := ![(power_0,power_1),(power_13,power_19),(power_5,power_36),(power_37,power_6),(power_9,power_38),(power_39,power_10)]

private def far_node_00100000000111 : UniformFarTree := .leaf (farRanges far_node_00100000000111_ranges)

private theorem far_node_00100000000111_valid : far_node_00100000000111.Valid rect_00100000000111 := farRanges_valid rect_00100000000111 far_node_00100000000111_ranges (by decide +kernel) (by decide +kernel)

private def far_node_0010000000011 : UniformFarTree := .split true far_node_00100000000110 far_node_00100000000111

private theorem far_node_0010000000011_valid : far_node_0010000000011.Valid rect_0010000000011 := ⟨far_node_00100000000110_valid, far_node_00100000000111_valid⟩

private def far_node_001000000001 : UniformFarTree := .split false far_node_0010000000010 far_node_0010000000011

private theorem far_node_001000000001_valid : far_node_001000000001.Valid rect_001000000001 := ⟨far_node_0010000000010_valid, far_node_0010000000011_valid⟩

private def far_node_00100000000 : UniformFarTree := .split true far_node_001000000000 far_node_001000000001

private theorem far_node_00100000000_valid : far_node_00100000000.Valid rect_00100000000 := ⟨far_node_001000000000_valid, far_node_001000000001_valid⟩

private def rect_00100000001 : RayRectangle := (rect_0010000000.half false true)

private def rect_001000000010 : RayRectangle := (rect_00100000001.half true false)

private def rect_0010000000100 : RayRectangle := (rect_001000000010.half false false)

private def rect_00100000001000 : RayRectangle := (rect_0010000000100.half true false)

private def power_40 : FarPower := ⟨(35/128:ℚ), ⟨⟨(1280679098187/10000000000000:ℚ), (640342870371/5000000000000:ℚ)⟩, ⟨35, 32, -2⟩, ⟨1280679098187, 1250000000000, -3⟩, ⟨640342870371, 625000000000, -3⟩⟩, by decide +kernel⟩

private def power_41 : FarPower := ⟨(0:ℚ), ⟨⟨(0:ℚ), (0:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩, by decide +kernel⟩

private def far_node_00100000001000_ranges : Fin (2+4) → FarPower × FarPower := ![(power_1,power_40),(power_41,power_2),(power_4,power_5),(power_6,power_7),(power_23,power_8),(power_11,power_20)]

private def far_node_00100000001000 : UniformFarTree := .leaf (farRanges far_node_00100000001000_ranges)

private theorem far_node_00100000001000_valid : far_node_00100000001000.Valid rect_00100000001000 := farRanges_valid rect_00100000001000 far_node_00100000001000_ranges (by decide +kernel) (by decide +kernel)

private def rect_00100000001001 : RayRectangle := (rect_0010000000100.half true true)

private def far_node_00100000001001_ranges : Fin (2+4) → FarPower × FarPower := ![(power_1,power_40),(power_2,power_3),(power_20,power_27),(power_28,power_23),(power_7,power_34),(power_35,power_4)]

private def far_node_00100000001001 : UniformFarTree := .leaf (farRanges far_node_00100000001001_ranges)

private theorem far_node_00100000001001_valid : far_node_00100000001001.Valid rect_00100000001001 := farRanges_valid rect_00100000001001 far_node_00100000001001_ranges (by decide +kernel) (by decide +kernel)

private def far_node_0010000000100 : UniformFarTree := .split true far_node_00100000001000 far_node_00100000001001

private theorem far_node_0010000000100_valid : far_node_0010000000100.Valid rect_0010000000100 := ⟨far_node_00100000001000_valid, far_node_00100000001001_valid⟩

private def rect_0010000000101 : RayRectangle := (rect_001000000010.half false true)

private def rect_00100000001010 : RayRectangle := (rect_0010000000101.half true false)

private def power_42 : FarPower := ⟨(9/32:ℚ), ⟨⟨(83697312251/625000000000:ℚ), (66958189549/500000000000:ℚ)⟩, ⟨9, 8, -2⟩, ⟨83697312251, 78125000000, -3⟩, ⟨66958189549, 62500000000, -3⟩⟩, by decide +kernel⟩

private def far_node_00100000001010_ranges : Fin (2+4) → FarPower × FarPower := ![(power_40,power_42),(power_41,power_2),(power_20,power_27),(power_28,power_23),(power_6,power_7),(power_4,power_5)]

private def far_node_00100000001010 : UniformFarTree := .leaf (farRanges far_node_00100000001010_ranges)

private theorem far_node_00100000001010_valid : far_node_00100000001010.Valid rect_00100000001010 := farRanges_valid rect_00100000001010 far_node_00100000001010_ranges (by decide +kernel) (by decide +kernel)

private def rect_00100000001011 : RayRectangle := (rect_0010000000101.half true true)

private def far_node_00100000001011_ranges : Fin (2+4) → FarPower × FarPower := ![(power_40,power_42),(power_2,power_3),(power_5,power_36),(power_37,power_6),(power_23,power_8),(power_11,power_20)]

private def far_node_00100000001011 : UniformFarTree := .leaf (farRanges far_node_00100000001011_ranges)

private theorem far_node_00100000001011_valid : far_node_00100000001011.Valid rect_00100000001011 := farRanges_valid rect_00100000001011 far_node_00100000001011_ranges (by decide +kernel) (by decide +kernel)

private def far_node_0010000000101 : UniformFarTree := .split true far_node_00100000001010 far_node_00100000001011

private theorem far_node_0010000000101_valid : far_node_0010000000101.Valid rect_0010000000101 := ⟨far_node_00100000001010_valid, far_node_00100000001011_valid⟩

private def far_node_001000000010 : UniformFarTree := .split false far_node_0010000000100 far_node_0010000000101

private theorem far_node_001000000010_valid : far_node_001000000010.Valid rect_001000000010 := ⟨far_node_0010000000100_valid, far_node_0010000000101_valid⟩

private def rect_001000000011 : RayRectangle := (rect_00100000001.half true true)

private def rect_0010000000110 : RayRectangle := (rect_001000000011.half false false)

private def rect_00100000001100 : RayRectangle := (rect_0010000000110.half true false)

private def far_node_00100000001100_ranges : Fin (2+4) → FarPower × FarPower := ![(power_1,power_40),(power_3,power_13),(power_5,power_36),(power_37,power_6),(power_8,power_9),(power_10,power_11)]

private def far_node_00100000001100 : UniformFarTree := .leaf (farRanges far_node_00100000001100_ranges)

private theorem far_node_00100000001100_valid : far_node_00100000001100.Valid rect_00100000001100 := farRanges_valid rect_00100000001100 far_node_00100000001100_ranges (by decide +kernel) (by decide +kernel)

private def rect_00100000001101 : RayRectangle := (rect_0010000000110.half true true)

private def power_43 : FarPower := ⟨(167/128:ℚ), ⟨⟨(15243095993709/10000000000000:ℚ), (1905389026269/1250000000000:ℚ)⟩, ⟨167, 128, 0⟩, ⟨15243095993709, 10000000000000, 0⟩, ⟨1905389026269, 1250000000000, 0⟩⟩, by decide +kernel⟩

private def power_44 : FarPower := ⟨(89/128:ℚ), ⟨⟨(2810807116929/5000000000000:ℚ), (5621622405309/10000000000000:ℚ)⟩, ⟨89, 64, -1⟩, ⟨2810807116929, 2500000000000, -1⟩, ⟨5621622405309, 5000000000000, -1⟩⟩, by decide +kernel⟩

private def far_node_00100000001101_ranges : Fin (2+4) → FarPower × FarPower := ![(power_1,power_40),(power_13,power_19),(power_27,power_43),(power_44,power_28),(power_34,power_30),(power_33,power_35)]

private def far_node_00100000001101 : UniformFarTree := .leaf (farRanges far_node_00100000001101_ranges)

private theorem far_node_00100000001101_valid : far_node_00100000001101.Valid rect_00100000001101 := farRanges_valid rect_00100000001101 far_node_00100000001101_ranges (by decide +kernel) (by decide +kernel)

private def far_node_0010000000110 : UniformFarTree := .split true far_node_00100000001100 far_node_00100000001101

private theorem far_node_0010000000110_valid : far_node_0010000000110.Valid rect_0010000000110 := ⟨far_node_00100000001100_valid, far_node_00100000001101_valid⟩

private def rect_0010000000111 : RayRectangle := (rect_001000000011.half false true)

private def rect_00100000001110 : RayRectangle := (rect_0010000000111.half true false)

private def far_node_00100000001110_ranges : Fin (2+4) → FarPower × FarPower := ![(power_40,power_42),(power_3,power_13),(power_27,power_43),(power_44,power_28),(power_7,power_34),(power_35,power_4)]

private def far_node_00100000001110 : UniformFarTree := .leaf (farRanges far_node_00100000001110_ranges)

private theorem far_node_00100000001110_valid : far_node_00100000001110.Valid rect_00100000001110 := farRanges_valid rect_00100000001110 far_node_00100000001110_ranges (by decide +kernel) (by decide +kernel)

private def rect_00100000001111 : RayRectangle := (rect_0010000000111.half true true)

private def power_45 : FarPower := ⟨(21/16:ℚ), ⟨⟨(3847004500211/2500000000000:ℚ), (769401736947/500000000000:ℚ)⟩, ⟨21, 16, 0⟩, ⟨3847004500211, 2500000000000, 0⟩, ⟨769401736947, 500000000000, 0⟩⟩, by decide +kernel⟩

private def power_46 : FarPower := ⟨(11/16:ℚ), ⟨⟨(5521830759287/10000000000000:ℚ), (5521839035271/10000000000000:ℚ)⟩, ⟨11, 8, -1⟩, ⟨5521830759287, 5000000000000, -1⟩, ⟨5521839035271, 5000000000000, -1⟩⟩, by decide +kernel⟩

private def far_node_00100000001111_ranges : Fin (2+4) → FarPower × FarPower := ![(power_40,power_42),(power_13,power_19),(power_36,power_45),(power_46,power_37),(power_8,power_9),(power_10,power_11)]

private def far_node_00100000001111 : UniformFarTree := .leaf (farRanges far_node_00100000001111_ranges)

private theorem far_node_00100000001111_valid : far_node_00100000001111.Valid rect_00100000001111 := farRanges_valid rect_00100000001111 far_node_00100000001111_ranges (by decide +kernel) (by decide +kernel)

private def far_node_0010000000111 : UniformFarTree := .split true far_node_00100000001110 far_node_00100000001111

private theorem far_node_0010000000111_valid : far_node_0010000000111.Valid rect_0010000000111 := ⟨far_node_00100000001110_valid, far_node_00100000001111_valid⟩

private def far_node_001000000011 : UniformFarTree := .split false far_node_0010000000110 far_node_0010000000111

private theorem far_node_001000000011_valid : far_node_001000000011.Valid rect_001000000011 := ⟨far_node_0010000000110_valid, far_node_0010000000111_valid⟩

private def far_node_00100000001 : UniformFarTree := .split true far_node_001000000010 far_node_001000000011

private theorem far_node_00100000001_valid : far_node_00100000001.Valid rect_00100000001 := ⟨far_node_001000000010_valid, far_node_001000000011_valid⟩

private def far_node_0010000000 : UniformFarTree := .split false far_node_00100000000 far_node_00100000001

private theorem far_node_0010000000_valid : far_node_0010000000.Valid rect_0010000000 := ⟨far_node_00100000000_valid, far_node_00100000001_valid⟩

private def rect_0010000001 : RayRectangle := (rect_001000000.half true true)

private def rect_00100000010 : RayRectangle := (rect_0010000001.half false false)

private def rect_001000000100 : RayRectangle := (rect_00100000010.half true false)

private def rect_0010000001000 : RayRectangle := (rect_001000000100.half false false)

private def rect_00100000010000 : RayRectangle := (rect_0010000001000.half true false)

private def power_47 : FarPower := ⟨(5/128:ℚ), ⟨⟨(58612514287/10000000000000:ℚ), (58613274521/10000000000000:ℚ)⟩, ⟨5, 4, -5⟩, ⟨58612514287, 39062500000, -8⟩, ⟨58613274521, 39062500000, -8⟩⟩, by decide +kernel⟩

private def power_48 : FarPower := ⟨(101/128:ℚ), ⟨⟨(686950239913/1000000000000:ℚ), (429344306809/625000000000:ℚ)⟩, ⟨101, 64, -1⟩, ⟨686950239913, 500000000000, -1⟩, ⟨429344306809, 312500000000, -1⟩⟩, by decide +kernel⟩

private def power_49 : FarPower := ⟨(155/128:ℚ), ⟨⟨(3385981832037/2500000000000:ℚ), (13543937697107/10000000000000:ℚ)⟩, ⟨155, 128, 0⟩, ⟨3385981832037, 2500000000000, 0⟩, ⟨13543937697107, 10000000000000, 0⟩⟩, by decide +kernel⟩

private def far_node_00100000010000_ranges : Fin (2+4) → FarPower × FarPower := ![(power_18,power_0),(power_19,power_47),(power_5,power_36),(power_37,power_6),(power_38,power_48),(power_49,power_39)]

private def far_node_00100000010000 : UniformFarTree := .leaf (farRanges far_node_00100000010000_ranges)

private theorem far_node_00100000010000_valid : far_node_00100000010000.Valid rect_00100000010000 := farRanges_valid rect_00100000010000 far_node_00100000010000_ranges (by decide +kernel) (by decide +kernel)

private def rect_00100000010001 : RayRectangle := (rect_0010000001000.half true true)

private def power_50 : FarPower := ⟨(3/64:ℚ), ⟨⟨(39125489171/5000000000000:ℚ), (19562984057/2500000000000:ℚ)⟩, ⟨3, 2, -5⟩, ⟨39125489171, 39062500000, -7⟩, ⟨19562984057, 19531250000, -7⟩⟩, by decide +kernel⟩

private def power_51 : FarPower := ⟨(51/64:ℚ), ⟨⟨(3488807639429/5000000000000:ℚ), (3488810808071/5000000000000:ℚ)⟩, ⟨51, 32, -1⟩, ⟨3488807639429, 2500000000000, -1⟩, ⟨3488810808071, 2500000000000, -1⟩⟩, by decide +kernel⟩

private def power_52 : FarPower := ⟨(77/64:ℚ), ⟨⟨(6702847405781/5000000000000:ℚ), (13405704727619/10000000000000:ℚ)⟩, ⟨77, 64, 0⟩, ⟨6702847405781, 5000000000000, 0⟩, ⟨13405704727619, 10000000000000, 0⟩⟩, by decide +kernel⟩

private def far_node_00100000010001_ranges : Fin (2+4) → FarPower × FarPower := ![(power_18,power_0),(power_47,power_50),(power_27,power_43),(power_44,power_28),(power_24,power_51),(power_52,power_25)]

private def far_node_00100000010001 : UniformFarTree := .leaf (farRanges far_node_00100000010001_ranges)

private theorem far_node_00100000010001_valid : far_node_00100000010001.Valid rect_00100000010001 := farRanges_valid rect_00100000010001 far_node_00100000010001_ranges (by decide +kernel) (by decide +kernel)

private def far_node_0010000001000 : UniformFarTree := .split true far_node_00100000010000 far_node_00100000010001

private theorem far_node_0010000001000_valid : far_node_0010000001000.Valid rect_0010000001000 := ⟨far_node_00100000010000_valid, far_node_00100000010001_valid⟩

private def rect_0010000001001 : RayRectangle := (rect_001000000100.half false true)

private def rect_00100000010010 : RayRectangle := (rect_0010000001001.half true false)

private def far_node_00100000010010_ranges : Fin (2+4) → FarPower × FarPower := ![(power_0,power_1),(power_19,power_47),(power_27,power_43),(power_44,power_28),(power_30,power_24),(power_25,power_33)]

private def far_node_00100000010010 : UniformFarTree := .leaf (farRanges far_node_00100000010010_ranges)

private theorem far_node_00100000010010_valid : far_node_00100000010010.Valid rect_00100000010010 := farRanges_valid rect_00100000010010 far_node_00100000010010_ranges (by decide +kernel) (by decide +kernel)

private def rect_00100000010011 : RayRectangle := (rect_0010000001001.half true true)

private def far_node_00100000010011_ranges : Fin (2+4) → FarPower × FarPower := ![(power_0,power_1),(power_47,power_50),(power_36,power_45),(power_46,power_37),(power_38,power_48),(power_49,power_39)]

private def far_node_00100000010011 : UniformFarTree := .leaf (farRanges far_node_00100000010011_ranges)

private theorem far_node_00100000010011_valid : far_node_00100000010011.Valid rect_00100000010011 := farRanges_valid rect_00100000010011 far_node_00100000010011_ranges (by decide +kernel) (by decide +kernel)

private def far_node_0010000001001 : UniformFarTree := .split true far_node_00100000010010 far_node_00100000010011

private theorem far_node_0010000001001_valid : far_node_0010000001001.Valid rect_0010000001001 := ⟨far_node_00100000010010_valid, far_node_00100000010011_valid⟩

private def far_node_001000000100 : UniformFarTree := .split false far_node_0010000001000 far_node_0010000001001

private theorem far_node_001000000100_valid : far_node_001000000100.Valid rect_001000000100 := ⟨far_node_0010000001000_valid, far_node_0010000001001_valid⟩

private def rect_001000000101 : RayRectangle := (rect_00100000010.half true true)

private def rect_0010000001010 : RayRectangle := (rect_001000000101.half false false)

private def rect_00100000010100 : RayRectangle := (rect_0010000001010.half true false)

private def power_53 : FarPower := ⟨(7/128:ℚ), ⟨⟨(19981497049/2000000000000:ℚ), (99908646627/10000000000000:ℚ)⟩, ⟨7, 4, -5⟩, ⟨19981497049, 15625000000, -7⟩, ⟨99908646627, 78125000000, -7⟩⟩, by decide +kernel⟩

private def power_54 : FarPower := ⟨(103/128:ℚ), ⟨⟨(1771587491989/2500000000000:ℚ), (7086356127453/10000000000000:ℚ)⟩, ⟨103, 64, -1⟩, ⟨1771587491989, 1250000000000, -1⟩, ⟨7086356127453, 5000000000000, -1⟩⟩, by decide +kernel⟩

private def power_55 : FarPower := ⟨(153/128:ℚ), ⟨⟨(6633993184877/5000000000000:ℚ), (6633997919101/5000000000000:ℚ)⟩, ⟨153, 128, 0⟩, ⟨6633993184877, 5000000000000, 0⟩, ⟨6633997919101, 5000000000000, 0⟩⟩, by decide +kernel⟩

private def far_node_00100000010100_ranges : Fin (2+4) → FarPower × FarPower := ![(power_18,power_0),(power_50,power_53),(power_36,power_45),(power_46,power_37),(power_48,power_54),(power_55,power_49)]

private def far_node_00100000010100 : UniformFarTree := .leaf (farRanges far_node_00100000010100_ranges)

private theorem far_node_00100000010100_valid : far_node_00100000010100.Valid rect_00100000010100 := farRanges_valid rect_00100000010100 far_node_00100000010100_ranges (by decide +kernel) (by decide +kernel)

private def rect_00100000010101 : RayRectangle := (rect_0010000001010.half true true)

private def power_56 : FarPower := ⟨(1/16:ℚ), ⟨⟨(1929004327/156250000000:ℚ), (3858051441/312500000000:ℚ)⟩, ⟨1, 1, -4⟩, ⟨1929004327, 1220703125, -7⟩, ⟨3858051441, 2441406250, -7⟩⟩, by decide +kernel⟩

private def power_57 : FarPower := ⟨(169/128:ℚ), ⟨⟨(3883361373559/2500000000000:ℚ), (7766731379633/5000000000000:ℚ)⟩, ⟨169, 128, 0⟩, ⟨3883361373559, 2500000000000, 0⟩, ⟨7766731379633, 5000000000000, 0⟩⟩, by decide +kernel⟩

private def power_58 : FarPower := ⟨(87/128:ℚ), ⟨⟨(1355677096893/2500000000000:ℚ), (5422716762893/10000000000000:ℚ)⟩, ⟨87, 64, -1⟩, ⟨1355677096893, 1250000000000, -1⟩, ⟨5422716762893, 5000000000000, -1⟩⟩, by decide +kernel⟩

private def power_59 : FarPower := ⟨(13/16:ℚ), ⟨⟨(7195703953649/10000000000000:ℚ), (71957099301/100000000000:ℚ)⟩, ⟨13, 8, -1⟩, ⟨7195703953649, 5000000000000, -1⟩, ⟨71957099301, 50000000000, -1⟩⟩, by decide +kernel⟩

private def power_60 : FarPower := ⟨(19/16:ℚ), ⟨⟨(3282700855419/2500000000000:ℚ), (1313081244781/1000000000000:ℚ)⟩, ⟨19, 16, 0⟩, ⟨3282700855419, 2500000000000, 0⟩, ⟨1313081244781, 1000000000000, 0⟩⟩, by decide +kernel⟩

private def far_node_00100000010101_ranges : Fin (2+4) → FarPower × FarPower := ![(power_18,power_0),(power_53,power_56),(power_43,power_57),(power_58,power_44),(power_51,power_59),(power_60,power_52)]

private def far_node_00100000010101 : UniformFarTree := .leaf (farRanges far_node_00100000010101_ranges)

private theorem far_node_00100000010101_valid : far_node_00100000010101.Valid rect_00100000010101 := farRanges_valid rect_00100000010101 far_node_00100000010101_ranges (by decide +kernel) (by decide +kernel)

private def far_node_0010000001010 : UniformFarTree := .split true far_node_00100000010100 far_node_00100000010101

private theorem far_node_0010000001010_valid : far_node_0010000001010.Valid rect_0010000001010 := ⟨far_node_00100000010100_valid, far_node_00100000010101_valid⟩

private def rect_0010000001011 : RayRectangle := (rect_001000000101.half false true)

private def rect_00100000010110 : RayRectangle := (rect_0010000001011.half true false)

private def far_node_00100000010110_ranges : Fin (2+4) → FarPower × FarPower := ![(power_0,power_1),(power_50,power_53),(power_43,power_57),(power_58,power_44),(power_24,power_51),(power_52,power_25)]

private def far_node_00100000010110 : UniformFarTree := .leaf (farRanges far_node_00100000010110_ranges)

private theorem far_node_00100000010110_valid : far_node_00100000010110.Valid rect_00100000010110 := farRanges_valid rect_00100000010110 far_node_00100000010110_ranges (by decide +kernel) (by decide +kernel)

private def rect_00100000010111 : RayRectangle := (rect_0010000001011.half true true)

private def power_61 : FarPower := ⟨(85/64:ℚ), ⟨⟨(3135875446063/2000000000000:ℚ), (15679395027561/10000000000000:ℚ)⟩, ⟨85, 64, 0⟩, ⟨3135875446063, 2000000000000, 0⟩, ⟨15679395027561, 10000000000000, 0⟩⟩, by decide +kernel⟩

private def power_62 : FarPower := ⟨(43/64:ℚ), ⟨⟨(5324250262083/10000000000000:ℚ), (5324258731547/10000000000000:ℚ)⟩, ⟨43, 32, -1⟩, ⟨5324250262083, 5000000000000, -1⟩, ⟨5324258731547, 5000000000000, -1⟩⟩, by decide +kernel⟩

private def far_node_00100000010111_ranges : Fin (2+4) → FarPower × FarPower := ![(power_0,power_1),(power_53,power_56),(power_45,power_61),(power_62,power_46),(power_48,power_54),(power_55,power_49)]

private def far_node_00100000010111 : UniformFarTree := .leaf (farRanges far_node_00100000010111_ranges)

private theorem far_node_00100000010111_valid : far_node_00100000010111.Valid rect_00100000010111 := farRanges_valid rect_00100000010111 far_node_00100000010111_ranges (by decide +kernel) (by decide +kernel)

private def far_node_0010000001011 : UniformFarTree := .split true far_node_00100000010110 far_node_00100000010111

private theorem far_node_0010000001011_valid : far_node_0010000001011.Valid rect_0010000001011 := ⟨far_node_00100000010110_valid, far_node_00100000010111_valid⟩

private def far_node_001000000101 : UniformFarTree := .split false far_node_0010000001010 far_node_0010000001011

private theorem far_node_001000000101_valid : far_node_001000000101.Valid rect_001000000101 := ⟨far_node_0010000001010_valid, far_node_0010000001011_valid⟩

private def far_node_00100000010 : UniformFarTree := .split true far_node_001000000100 far_node_001000000101

private theorem far_node_00100000010_valid : far_node_00100000010.Valid rect_00100000010 := ⟨far_node_001000000100_valid, far_node_001000000101_valid⟩

private def rect_00100000011 : RayRectangle := (rect_0010000001.half false true)

private def rect_001000000110 : RayRectangle := (rect_00100000011.half true false)

private def rect_0010000001100 : RayRectangle := (rect_001000000110.half false false)

private def rect_00100000011000 : RayRectangle := (rect_0010000001100.half true false)

private def far_node_00100000011000_ranges : Fin (2+4) → FarPower × FarPower := ![(power_1,power_40),(power_19,power_47),(power_36,power_45),(power_46,power_37),(power_9,power_38),(power_39,power_10)]

private def far_node_00100000011000 : UniformFarTree := .leaf (farRanges far_node_00100000011000_ranges)

private theorem far_node_00100000011000_valid : far_node_00100000011000.Valid rect_00100000011000 := farRanges_valid rect_00100000011000 far_node_00100000011000_ranges (by decide +kernel) (by decide +kernel)

private def rect_00100000011001 : RayRectangle := (rect_0010000001100.half true true)

private def far_node_00100000011001_ranges : Fin (2+4) → FarPower × FarPower := ![(power_1,power_40),(power_47,power_50),(power_43,power_57),(power_58,power_44),(power_30,power_24),(power_25,power_33)]

private def far_node_00100000011001 : UniformFarTree := .leaf (farRanges far_node_00100000011001_ranges)

private theorem far_node_00100000011001_valid : far_node_00100000011001.Valid rect_00100000011001 := farRanges_valid rect_00100000011001 far_node_00100000011001_ranges (by decide +kernel) (by decide +kernel)

private def far_node_0010000001100 : UniformFarTree := .split true far_node_00100000011000 far_node_00100000011001

private theorem far_node_0010000001100_valid : far_node_0010000001100.Valid rect_0010000001100 := ⟨far_node_00100000011000_valid, far_node_00100000011001_valid⟩

private def rect_0010000001101 : RayRectangle := (rect_001000000110.half false true)

private def far_node_0010000001101_ranges : Fin (2+4) → FarPower × FarPower := ![(power_40,power_42),(power_19,power_50),(power_43,power_61),(power_62,power_44),(power_34,power_38),(power_39,power_35)]

private def far_node_0010000001101 : UniformFarTree := .leaf (farRanges far_node_0010000001101_ranges)

private theorem far_node_0010000001101_valid : far_node_0010000001101.Valid rect_0010000001101 := farRanges_valid rect_0010000001101 far_node_0010000001101_ranges (by decide +kernel) (by decide +kernel)

private def far_node_001000000110 : UniformFarTree := .split false far_node_0010000001100 far_node_0010000001101

private theorem far_node_001000000110_valid : far_node_001000000110.Valid rect_001000000110 := ⟨far_node_0010000001100_valid, far_node_0010000001101_valid⟩

private def rect_001000000111 : RayRectangle := (rect_00100000011.half true true)

private def rect_0010000001110 : RayRectangle := (rect_001000000111.half false false)

private def power_63 : FarPower := ⟨(171/128:ℚ), ⟨⟨(15825811975883/10000000000000:ℚ), (494557197207/312500000000:ℚ)⟩, ⟨171, 128, 0⟩, ⟨15825811975883, 10000000000000, 0⟩, ⟨494557197207, 312500000000, 0⟩⟩, by decide +kernel⟩

private def power_64 : FarPower := ⟨(85/128:ℚ), ⟨⟨(653307447217/1250000000000:ℚ), (5226468136157/10000000000000:ℚ)⟩, ⟨85, 64, -1⟩, ⟨653307447217, 625000000000, -1⟩, ⟨5226468136157, 5000000000000, -1⟩⟩, by decide +kernel⟩

private def far_node_0010000001110_ranges : Fin (2+4) → FarPower × FarPower := ![(power_1,power_40),(power_50,power_56),(power_45,power_63),(power_64,power_46),(power_38,power_51),(power_52,power_39)]

private def far_node_0010000001110 : UniformFarTree := .leaf (farRanges far_node_0010000001110_ranges)

private theorem far_node_0010000001110_valid : far_node_0010000001110.Valid rect_0010000001110 := farRanges_valid rect_0010000001110 far_node_0010000001110_ranges (by decide +kernel) (by decide +kernel)

private def rect_0010000001111 : RayRectangle := (rect_001000000111.half false true)

private def power_65 : FarPower := ⟨(43/32:ℚ), ⟨⟨(15972748507963/10000000000000:ℚ), (15972767385479/10000000000000:ℚ)⟩, ⟨43, 32, 0⟩, ⟨15972748507963, 10000000000000, 0⟩, ⟨15972767385479, 10000000000000, 0⟩⟩, by decide +kernel⟩

private def power_66 : FarPower := ⟨(21/32:ℚ), ⟨⟨(2564669791229/5000000000000:ℚ), (320584264041/625000000000:ℚ)⟩, ⟨21, 16, -1⟩, ⟨2564669791229, 2500000000000, -1⟩, ⟨320584264041, 312500000000, -1⟩⟩, by decide +kernel⟩

private def far_node_0010000001111_ranges : Fin (2+4) → FarPower × FarPower := ![(power_40,power_42),(power_50,power_56),(power_57,power_65),(power_66,power_58),(power_30,power_48),(power_49,power_33)]

private def far_node_0010000001111 : UniformFarTree := .leaf (farRanges far_node_0010000001111_ranges)

private theorem far_node_0010000001111_valid : far_node_0010000001111.Valid rect_0010000001111 := farRanges_valid rect_0010000001111 far_node_0010000001111_ranges (by decide +kernel) (by decide +kernel)

private def far_node_001000000111 : UniformFarTree := .split false far_node_0010000001110 far_node_0010000001111

private theorem far_node_001000000111_valid : far_node_001000000111.Valid rect_001000000111 := ⟨far_node_0010000001110_valid, far_node_0010000001111_valid⟩

private def far_node_00100000011 : UniformFarTree := .split true far_node_001000000110 far_node_001000000111

private theorem far_node_00100000011_valid : far_node_00100000011.Valid rect_00100000011 := ⟨far_node_001000000110_valid, far_node_001000000111_valid⟩

private def far_node_0010000001 : UniformFarTree := .split false far_node_00100000010 far_node_00100000011

private theorem far_node_0010000001_valid : far_node_0010000001.Valid rect_0010000001 := ⟨far_node_00100000010_valid, far_node_00100000011_valid⟩

private def far_node_001000000 : UniformFarTree := .split true far_node_0010000000 far_node_0010000001

private theorem far_node_001000000_valid : far_node_001000000.Valid rect_001000000 := ⟨far_node_0010000000_valid, far_node_0010000001_valid⟩

private def rect_001000001 : RayRectangle := (rect_00100000.half false true)

private def rect_0010000010 : RayRectangle := (rect_001000001.half true false)

private def rect_00100000100 : RayRectangle := (rect_0010000010.half false false)

private def rect_001000001000 : RayRectangle := (rect_00100000100.half true false)

private def rect_0010000010000 : RayRectangle := (rect_001000001000.half false false)

private def rect_00100000100000 : RayRectangle := (rect_0010000010000.half true false)

private def power_67 : FarPower := ⟨(37/128:ℚ), ⟨⟨(349648237761/2500000000000:ℚ), (349649973577/2500000000000:ℚ)⟩, ⟨37, 32, -2⟩, ⟨349648237761, 312500000000, -3⟩, ⟨349649973577, 312500000000, -3⟩⟩, by decide +kernel⟩

private def far_node_00100000100000_ranges : Fin (2+4) → FarPower × FarPower := ![(power_42,power_67),(power_41,power_2),(power_5,power_36),(power_37,power_6),(power_28,power_23),(power_20,power_27)]

private def far_node_00100000100000 : UniformFarTree := .leaf (farRanges far_node_00100000100000_ranges)

private theorem far_node_00100000100000_valid : far_node_00100000100000.Valid rect_00100000100000 := farRanges_valid rect_00100000100000 far_node_00100000100000_ranges (by decide +kernel) (by decide +kernel)

private def rect_00100000100001 : RayRectangle := (rect_0010000010000.half true true)

private def far_node_00100000100001_ranges : Fin (2+4) → FarPower × FarPower := ![(power_42,power_67),(power_2,power_3),(power_27,power_43),(power_44,power_28),(power_6,power_7),(power_4,power_5)]

private def far_node_00100000100001 : UniformFarTree := .leaf (farRanges far_node_00100000100001_ranges)

private theorem far_node_00100000100001_valid : far_node_00100000100001.Valid rect_00100000100001 := farRanges_valid rect_00100000100001 far_node_00100000100001_ranges (by decide +kernel) (by decide +kernel)

private def far_node_0010000010000 : UniformFarTree := .split true far_node_00100000100000 far_node_00100000100001

private theorem far_node_0010000010000_valid : far_node_0010000010000.Valid rect_0010000010000 := ⟨far_node_00100000100000_valid, far_node_00100000100001_valid⟩

private def rect_0010000010001 : RayRectangle := (rect_001000001000.half false true)

private def power_68 : FarPower := ⟨(19/64:ℚ), ⟨⟨(729488064233/5000000000000:ℚ), (729491607933/5000000000000:ℚ)⟩, ⟨19, 16, -2⟩, ⟨729488064233, 625000000000, -3⟩, ⟨729491607933, 625000000000, -3⟩⟩, by decide +kernel⟩

private def far_node_0010000010001_ranges : Fin (2+4) → FarPower × FarPower := ![(power_67,power_68),(power_41,power_3),(power_27,power_45),(power_46,power_28),(power_37,power_23),(power_20,power_36)]

private def far_node_0010000010001 : UniformFarTree := .leaf (farRanges far_node_0010000010001_ranges)

private theorem far_node_0010000010001_valid : far_node_0010000010001.Valid rect_0010000010001 := farRanges_valid rect_0010000010001 far_node_0010000010001_ranges (by decide +kernel) (by decide +kernel)

private def far_node_001000001000 : UniformFarTree := .split false far_node_0010000010000 far_node_0010000010001

private theorem far_node_001000001000_valid : far_node_001000001000.Valid rect_001000001000 := ⟨far_node_0010000010000_valid, far_node_0010000010001_valid⟩

private def rect_001000001001 : RayRectangle := (rect_00100000100.half true true)

private def rect_0010000010010 : RayRectangle := (rect_001000001001.half false false)

private def far_node_0010000010010_ranges : Fin (2+4) → FarPower × FarPower := ![(power_42,power_67),(power_3,power_19),(power_36,power_57),(power_58,power_37),(power_23,power_34),(power_35,power_20)]

private def far_node_0010000010010 : UniformFarTree := .leaf (farRanges far_node_0010000010010_ranges)

private theorem far_node_0010000010010_valid : far_node_0010000010010.Valid rect_0010000010010 := farRanges_valid rect_0010000010010 far_node_0010000010010_ranges (by decide +kernel) (by decide +kernel)

private def rect_0010000010011 : RayRectangle := (rect_001000001001.half false true)

private def far_node_0010000010011_ranges : Fin (2+4) → FarPower × FarPower := ![(power_67,power_68),(power_3,power_19),(power_43,power_61),(power_62,power_44),(power_6,power_8),(power_11,power_5)]

private def far_node_0010000010011 : UniformFarTree := .leaf (farRanges far_node_0010000010011_ranges)

private theorem far_node_0010000010011_valid : far_node_0010000010011.Valid rect_0010000010011 := farRanges_valid rect_0010000010011 far_node_0010000010011_ranges (by decide +kernel) (by decide +kernel)

private def far_node_001000001001 : UniformFarTree := .split false far_node_0010000010010 far_node_0010000010011

private theorem far_node_001000001001_valid : far_node_001000001001.Valid rect_001000001001 := ⟨far_node_0010000010010_valid, far_node_0010000010011_valid⟩

private def far_node_00100000100 : UniformFarTree := .split true far_node_001000001000 far_node_001000001001

private theorem far_node_00100000100_valid : far_node_00100000100.Valid rect_00100000100 := ⟨far_node_001000001000_valid, far_node_001000001001_valid⟩

private def rect_00100000101 : RayRectangle := (rect_0010000010.half false true)

private def rect_001000001010 : RayRectangle := (rect_00100000101.half true false)

private def rect_0010000010100 : RayRectangle := (rect_001000001010.half false false)

private def power_69 : FarPower := ⟨(39/128:ℚ), ⟨⟨(60811844009/400000000000:ℚ), (760151663771/5000000000000:ℚ)⟩, ⟨39, 32, -2⟩, ⟨60811844009, 50000000000, -3⟩, ⟨760151663771, 625000000000, -3⟩⟩, by decide +kernel⟩

private def far_node_0010000010100_ranges : Fin (2+4) → FarPower × FarPower := ![(power_68,power_69),(power_41,power_3),(power_36,power_57),(power_58,power_37),(power_44,power_6),(power_5,power_43)]

private def far_node_0010000010100 : UniformFarTree := .leaf (farRanges far_node_0010000010100_ranges)

private theorem far_node_0010000010100_valid : far_node_0010000010100.Valid rect_0010000010100 := farRanges_valid rect_0010000010100 far_node_0010000010100_ranges (by decide +kernel) (by decide +kernel)

private def rect_0010000010101 : RayRectangle := (rect_001000001010.half false true)

private def power_70 : FarPower := ⟨(5/16:ℚ), ⟨⟨(791271409809/5000000000000:ℚ), (1582550182581/10000000000000:ℚ)⟩, ⟨5, 4, -2⟩, ⟨791271409809, 625000000000, -3⟩, ⟨1582550182581, 1250000000000, -3⟩⟩, by decide +kernel⟩

private def far_node_0010000010101_ranges : Fin (2+4) → FarPower × FarPower := ![(power_69,power_70),(power_41,power_3),(power_43,power_61),(power_62,power_44),(power_46,power_28),(power_27,power_45)]

private def far_node_0010000010101 : UniformFarTree := .leaf (farRanges far_node_0010000010101_ranges)

private theorem far_node_0010000010101_valid : far_node_0010000010101.Valid rect_0010000010101 := farRanges_valid rect_0010000010101 far_node_0010000010101_ranges (by decide +kernel) (by decide +kernel)

private def far_node_001000001010 : UniformFarTree := .split false far_node_0010000010100 far_node_0010000010101

private theorem far_node_001000001010_valid : far_node_001000001010.Valid rect_001000001010 := ⟨far_node_0010000010100_valid, far_node_0010000010101_valid⟩

private def rect_001000001011 : RayRectangle := (rect_00100000101.half true true)

private def rect_0010000010110 : RayRectangle := (rect_001000001011.half false false)

private def far_node_0010000010110_ranges : Fin (2+4) → FarPower × FarPower := ![(power_68,power_69),(power_3,power_19),(power_45,power_63),(power_64,power_46),(power_28,power_7),(power_4,power_27)]

private def far_node_0010000010110 : UniformFarTree := .leaf (farRanges far_node_0010000010110_ranges)

private theorem far_node_0010000010110_valid : far_node_0010000010110.Valid rect_0010000010110 := farRanges_valid rect_0010000010110 far_node_0010000010110_ranges (by decide +kernel) (by decide +kernel)

private def rect_0010000010111 : RayRectangle := (rect_001000001011.half false true)

private def far_node_0010000010111_ranges : Fin (2+4) → FarPower × FarPower := ![(power_69,power_70),(power_3,power_19),(power_57,power_65),(power_66,power_58),(power_37,power_23),(power_20,power_36)]

private def far_node_0010000010111 : UniformFarTree := .leaf (farRanges far_node_0010000010111_ranges)

private theorem far_node_0010000010111_valid : far_node_0010000010111.Valid rect_0010000010111 := farRanges_valid rect_0010000010111 far_node_0010000010111_ranges (by decide +kernel) (by decide +kernel)

private def far_node_001000001011 : UniformFarTree := .split false far_node_0010000010110 far_node_0010000010111

private theorem far_node_001000001011_valid : far_node_001000001011.Valid rect_001000001011 := ⟨far_node_0010000010110_valid, far_node_0010000010111_valid⟩

private def far_node_00100000101 : UniformFarTree := .split true far_node_001000001010 far_node_001000001011

private theorem far_node_00100000101_valid : far_node_00100000101.Valid rect_00100000101 := ⟨far_node_001000001010_valid, far_node_001000001011_valid⟩

private def far_node_0010000010 : UniformFarTree := .split false far_node_00100000100 far_node_00100000101

private theorem far_node_0010000010_valid : far_node_0010000010.Valid rect_0010000010 := ⟨far_node_00100000100_valid, far_node_00100000101_valid⟩

private def rect_0010000011 : RayRectangle := (rect_001000001.half true true)

private def rect_00100000110 : RayRectangle := (rect_0010000011.half false false)

private def rect_001000001100 : RayRectangle := (rect_00100000110.half true false)

private def rect_0010000011000 : RayRectangle := (rect_001000001100.half false false)

private def far_node_0010000011000_ranges : Fin (2+4) → FarPower × FarPower := ![(power_42,power_67),(power_19,power_50),(power_45,power_63),(power_64,power_46),(power_8,power_30),(power_33,power_11)]

private def far_node_0010000011000 : UniformFarTree := .leaf (farRanges far_node_0010000011000_ranges)

private theorem far_node_0010000011000_valid : far_node_0010000011000.Valid rect_0010000011000 := farRanges_valid rect_0010000011000 far_node_0010000011000_ranges (by decide +kernel) (by decide +kernel)

private def rect_0010000011001 : RayRectangle := (rect_001000001100.half false true)

private def far_node_0010000011001_ranges : Fin (2+4) → FarPower × FarPower := ![(power_67,power_68),(power_19,power_50),(power_57,power_65),(power_66,power_58),(power_7,power_9),(power_10,power_4)]

private def far_node_0010000011001 : UniformFarTree := .leaf (farRanges far_node_0010000011001_ranges)

private theorem far_node_0010000011001_valid : far_node_0010000011001.Valid rect_0010000011001 := farRanges_valid rect_0010000011001 far_node_0010000011001_ranges (by decide +kernel) (by decide +kernel)

private def far_node_001000001100 : UniformFarTree := .split false far_node_0010000011000 far_node_0010000011001

private theorem far_node_001000001100_valid : far_node_001000001100.Valid rect_001000001100 := ⟨far_node_0010000011000_valid, far_node_0010000011001_valid⟩

private def rect_001000001101 : RayRectangle := (rect_00100000110.half true true)

private def rect_0010000011010 : RayRectangle := (rect_001000001101.half false false)

private def power_71 : FarPower := ⟨(173/128:ℚ), ⟨⟨(8060092806829/5000000000000:ℚ), (16120205039227/10000000000000:ℚ)⟩, ⟨173, 128, 0⟩, ⟨8060092806829, 5000000000000, 0⟩, ⟨16120205039227, 10000000000000, 0⟩⟩, by decide +kernel⟩

private def power_72 : FarPower := ⟨(83/128:ℚ), ⟨⟨(5032893578703/10000000000000:ℚ), (314556393719/625000000000:ℚ)⟩, ⟨83, 64, -1⟩, ⟨5032893578703, 5000000000000, -1⟩, ⟨314556393719, 312500000000, -1⟩⟩, by decide +kernel⟩

private def far_node_0010000011010_ranges : Fin (2+4) → FarPower × FarPower := ![(power_42,power_67),(power_50,power_56),(power_61,power_71),(power_72,power_62),(power_9,power_24),(power_25,power_10)]

private def far_node_0010000011010 : UniformFarTree := .leaf (farRanges far_node_0010000011010_ranges)

private theorem far_node_0010000011010_valid : far_node_0010000011010.Valid rect_0010000011010 := farRanges_valid rect_0010000011010 far_node_0010000011010_ranges (by decide +kernel) (by decide +kernel)

private def rect_0010000011011 : RayRectangle := (rect_001000001101.half false true)

private def power_73 : FarPower := ⟨(87/64:ℚ), ⟨⟨(16268122090009/10000000000000:ℚ), (16268142068907/10000000000000:ℚ)⟩, ⟨87, 64, 0⟩, ⟨16268122090009, 10000000000000, 0⟩, ⟨16268142068907, 10000000000000, 0⟩⟩, by decide +kernel⟩

private def power_74 : FarPower := ⟨(41/64:ℚ), ⟨⟨(4937124925033/10000000000000:ℚ), (4937133719269/10000000000000:ℚ)⟩, ⟨41, 32, -1⟩, ⟨4937124925033, 2500000000000, -2⟩, ⟨4937133719269, 2500000000000, -2⟩⟩, by decide +kernel⟩

private def far_node_0010000011011_ranges : Fin (2+4) → FarPower × FarPower := ![(power_67,power_68),(power_50,power_56),(power_63,power_73),(power_74,power_64),(power_34,power_38),(power_39,power_35)]

private def far_node_0010000011011 : UniformFarTree := .leaf (farRanges far_node_0010000011011_ranges)

private theorem far_node_0010000011011_valid : far_node_0010000011011.Valid rect_0010000011011 := farRanges_valid rect_0010000011011 far_node_0010000011011_ranges (by decide +kernel) (by decide +kernel)

private def far_node_001000001101 : UniformFarTree := .split false far_node_0010000011010 far_node_0010000011011

private theorem far_node_001000001101_valid : far_node_001000001101.Valid rect_001000001101 := ⟨far_node_0010000011010_valid, far_node_0010000011011_valid⟩

private def far_node_00100000110 : UniformFarTree := .split true far_node_001000001100 far_node_001000001101

private theorem far_node_00100000110_valid : far_node_00100000110.Valid rect_00100000110 := ⟨far_node_001000001100_valid, far_node_001000001101_valid⟩

private def rect_00100000111 : RayRectangle := (rect_0010000011.half false true)

private def rect_001000001110 : RayRectangle := (rect_00100000111.half true false)

private def rect_0010000011100 : RayRectangle := (rect_001000001110.half false false)

private def far_node_0010000011100_ranges : Fin (2+4) → FarPower × FarPower := ![(power_68,power_69),(power_19,power_50),(power_61,power_71),(power_72,power_62),(power_23,power_34),(power_35,power_20)]

private def far_node_0010000011100 : UniformFarTree := .leaf (farRanges far_node_0010000011100_ranges)

private theorem far_node_0010000011100_valid : far_node_0010000011100.Valid rect_0010000011100 := farRanges_valid rect_0010000011100 far_node_0010000011100_ranges (by decide +kernel) (by decide +kernel)

private def rect_0010000011101 : RayRectangle := (rect_001000001110.half false true)

private def far_node_0010000011101_ranges : Fin (2+4) → FarPower × FarPower := ![(power_69,power_70),(power_19,power_50),(power_63,power_73),(power_74,power_64),(power_6,power_8),(power_11,power_5)]

private def far_node_0010000011101 : UniformFarTree := .leaf (farRanges far_node_0010000011101_ranges)

private theorem far_node_0010000011101_valid : far_node_0010000011101.Valid rect_0010000011101 := farRanges_valid rect_0010000011101 far_node_0010000011101_ranges (by decide +kernel) (by decide +kernel)

private def far_node_001000001110 : UniformFarTree := .split false far_node_0010000011100 far_node_0010000011101

private theorem far_node_001000001110_valid : far_node_001000001110.Valid rect_001000001110 := ⟨far_node_0010000011100_valid, far_node_0010000011101_valid⟩

private def rect_001000001111 : RayRectangle := (rect_00100000111.half true true)

private def power_75 : FarPower := ⟨(11/8:ℚ), ⟨⟨(16565488391699/10000000000000:ℚ), (16565509493081/10000000000000:ℚ)⟩, ⟨11, 8, 0⟩, ⟨16565488391699, 10000000000000, 0⟩, ⟨16565509493081, 10000000000000, 0⟩⟩, by decide +kernel⟩

private def power_76 : FarPower := ⟨(5/8:ℚ), ⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩, by decide +kernel⟩

private def far_node_001000001111_ranges : Fin (2+4) → FarPower × FarPower := ![(power_68,power_70),(power_50,power_56),(power_65,power_75),(power_76,power_66),(power_7,power_30),(power_33,power_4)]

private def far_node_001000001111 : UniformFarTree := .leaf (farRanges far_node_001000001111_ranges)

private theorem far_node_001000001111_valid : far_node_001000001111.Valid rect_001000001111 := farRanges_valid rect_001000001111 far_node_001000001111_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00100000111 : UniformFarTree := .split true far_node_001000001110 far_node_001000001111

private theorem far_node_00100000111_valid : far_node_00100000111.Valid rect_00100000111 := ⟨far_node_001000001110_valid, far_node_001000001111_valid⟩

private def far_node_0010000011 : UniformFarTree := .split false far_node_00100000110 far_node_00100000111

private theorem far_node_0010000011_valid : far_node_0010000011.Valid rect_0010000011 := ⟨far_node_00100000110_valid, far_node_00100000111_valid⟩

private def far_node_001000001 : UniformFarTree := .split true far_node_0010000010 far_node_0010000011

private theorem far_node_001000001_valid : far_node_001000001.Valid rect_001000001 := ⟨far_node_0010000010_valid, far_node_0010000011_valid⟩

private def far_node_00100000 : UniformFarTree := .split false far_node_001000000 far_node_001000001

private theorem far_node_00100000_valid : far_node_00100000.Valid rect_00100000 := ⟨far_node_001000000_valid, far_node_001000001_valid⟩

private def rect_00100001 : RayRectangle := (rect_0010000.half true true)

private def rect_001000010 : RayRectangle := (rect_00100001.half false false)

private def rect_0010000100 : RayRectangle := (rect_001000010.half true false)

private def rect_00100001000 : RayRectangle := (rect_0010000100.half false false)

private def rect_001000010000 : RayRectangle := (rect_00100001000.half true false)

private def rect_0010000100000 : RayRectangle := (rect_001000010000.half false false)

private def rect_00100001000000 : RayRectangle := (rect_0010000100000.half true false)

private def power_77 : FarPower := ⟨(9/128:ℚ), ⟨⟨(37198728129/2500000000000:ℚ), (74398246307/5000000000000:ℚ)⟩, ⟨9, 8, -4⟩, ⟨37198728129, 19531250000, -7⟩, ⟨74398246307, 39062500000, -7⟩⟩, by decide +kernel⟩

private def power_78 : FarPower := ⟨(105/128:ℚ), ⟨⟨(7305674757451/10000000000000:ℚ), (3652840272797/5000000000000:ℚ)⟩, ⟨105, 64, -1⟩, ⟨7305674757451, 5000000000000, -1⟩, ⟨3652840272797, 2500000000000, -1⟩⟩, by decide +kernel⟩

private def power_79 : FarPower := ⟨(151/128:ℚ), ⟨⟨(12994147399467/10000000000000:ℚ), (6497077994291/5000000000000:ℚ)⟩, ⟨151, 128, 0⟩, ⟨12994147399467, 10000000000000, 0⟩, ⟨6497077994291, 5000000000000, 0⟩⟩, by decide +kernel⟩

private def far_node_00100001000000_ranges : Fin (2+4) → FarPower × FarPower := ![(power_18,power_0),(power_56,power_77),(power_45,power_61),(power_62,power_46),(power_54,power_78),(power_79,power_55)]

private def far_node_00100001000000 : UniformFarTree := .leaf (farRanges far_node_00100001000000_ranges)

private theorem far_node_00100001000000_valid : far_node_00100001000000.Valid rect_00100001000000 := farRanges_valid rect_00100001000000 far_node_00100001000000_ranges (by decide +kernel) (by decide +kernel)

private def rect_00100001000001 : RayRectangle := (rect_0010000100000.half true true)

private def power_80 : FarPower := ⟨(5/64:ℚ), ⟨⟨(87918862799/5000000000000:ℚ), (35167903753/2000000000000:ℚ)⟩, ⟨5, 4, -4⟩, ⟨87918862799, 78125000000, -6⟩, ⟨35167903753, 31250000000, -6⟩⟩, by decide +kernel⟩

private def power_81 : FarPower := ⟨(53/64:ℚ), ⟨⟨(1854064983593/2500000000000:ℚ), (3708132764471/5000000000000:ℚ)⟩, ⟨53, 32, -1⟩, ⟨1854064983593, 1250000000000, -1⟩, ⟨3708132764471, 2500000000000, -1⟩⟩, by decide +kernel⟩

private def power_82 : FarPower := ⟨(75/64:ℚ), ⟨⟨(12858019748659/10000000000000:ℚ), (12858027906051/10000000000000:ℚ)⟩, ⟨75, 64, 0⟩, ⟨12858019748659, 10000000000000, 0⟩, ⟨12858027906051, 10000000000000, 0⟩⟩, by decide +kernel⟩

private def far_node_00100001000001_ranges : Fin (2+4) → FarPower × FarPower := ![(power_18,power_0),(power_77,power_80),(power_57,power_63),(power_64,power_58),(power_59,power_81),(power_82,power_60)]

private def far_node_00100001000001 : UniformFarTree := .leaf (farRanges far_node_00100001000001_ranges)

private theorem far_node_00100001000001_valid : far_node_00100001000001.Valid rect_00100001000001 := farRanges_valid rect_00100001000001 far_node_00100001000001_ranges (by decide +kernel) (by decide +kernel)

private def far_node_0010000100000 : UniformFarTree := .split true far_node_00100001000000 far_node_00100001000001

private theorem far_node_0010000100000_valid : far_node_0010000100000.Valid rect_0010000100000 := ⟨far_node_00100001000000_valid, far_node_00100001000001_valid⟩

private def rect_0010000100001 : RayRectangle := (rect_001000010000.half false true)

private def far_node_0010000100001_ranges : Fin (2+4) → FarPower × FarPower := ![(power_0,power_1),(power_56,power_80),(power_57,power_65),(power_66,power_58),(power_51,power_78),(power_79,power_52)]

private def far_node_0010000100001 : UniformFarTree := .leaf (farRanges far_node_0010000100001_ranges)

private theorem far_node_0010000100001_valid : far_node_0010000100001.Valid rect_0010000100001 := farRanges_valid rect_0010000100001 far_node_0010000100001_ranges (by decide +kernel) (by decide +kernel)

private def far_node_001000010000 : UniformFarTree := .split false far_node_0010000100000 far_node_0010000100001

private theorem far_node_001000010000_valid : far_node_001000010000.Valid rect_001000010000 := ⟨far_node_0010000100000_valid, far_node_0010000100001_valid⟩

private def rect_001000010001 : RayRectangle := (rect_00100001000.half true true)

private def rect_0010000100010 : RayRectangle := (rect_001000010001.half false false)

private def power_83 : FarPower := ⟨(3/32:ℚ), ⟨⟨(23475317899/1000000000000:ℚ), (234755401763/10000000000000:ℚ)⟩, ⟨3, 2, -4⟩, ⟨23475317899, 15625000000, -6⟩, ⟨234755401763, 156250000000, -6⟩⟩, by decide +kernel⟩

private def power_84 : FarPower := ⟨(27/32:ℚ), ⟨⟨(1909815947631/2500000000000:ℚ), (7639268982143/10000000000000:ℚ)⟩, ⟨27, 16, -1⟩, ⟨1909815947631, 1250000000000, -1⟩, ⟨7639268982143, 5000000000000, -1⟩⟩, by decide +kernel⟩

private def power_85 : FarPower := ⟨(37/32:ℚ), ⟨⟨(12587355411647/10000000000000:ℚ), (6293681360741/5000000000000:ℚ)⟩, ⟨37, 32, 0⟩, ⟨12587355411647, 10000000000000, 0⟩, ⟨6293681360741, 5000000000000, 0⟩⟩, by decide +kernel⟩

private def far_node_0010000100010_ranges : Fin (2+4) → FarPower × FarPower := ![(power_18,power_0),(power_80,power_83),(power_61,power_71),(power_72,power_62),(power_78,power_84),(power_85,power_79)]

private def far_node_0010000100010 : UniformFarTree := .leaf (farRanges far_node_0010000100010_ranges)

private theorem far_node_0010000100010_valid : far_node_0010000100010.Valid rect_0010000100010 := farRanges_valid rect_0010000100010 far_node_0010000100010_ranges (by decide +kernel) (by decide +kernel)

private def rect_0010000100011 : RayRectangle := (rect_001000010001.half false true)

private def power_86 : FarPower := ⟨(107/128:ℚ), ⟨⟨(7527457072153/10000000000000:ℚ), (3763731233941/5000000000000:ℚ)⟩, ⟨107, 64, -1⟩, ⟨7527457072153, 5000000000000, -1⟩, ⟨3763731233941, 2500000000000, -1⟩⟩, by decide +kernel⟩

private def power_87 : FarPower := ⟨(149/128:ℚ), ⟨⟨(6361210964197/5000000000000:ℚ), (12722429659359/10000000000000:ℚ)⟩, ⟨149, 128, 0⟩, ⟨6361210964197, 5000000000000, 0⟩, ⟨12722429659359, 10000000000000, 0⟩⟩, by decide +kernel⟩

private def far_node_0010000100011_ranges : Fin (2+4) → FarPower × FarPower := ![(power_0,power_1),(power_80,power_83),(power_63,power_73),(power_74,power_64),(power_59,power_86),(power_87,power_60)]

private def far_node_0010000100011 : UniformFarTree := .leaf (farRanges far_node_0010000100011_ranges)

private theorem far_node_0010000100011_valid : far_node_0010000100011.Valid rect_0010000100011 := farRanges_valid rect_0010000100011 far_node_0010000100011_ranges (by decide +kernel) (by decide +kernel)

private def far_node_001000010001 : UniformFarTree := .split false far_node_0010000100010 far_node_0010000100011

private theorem far_node_001000010001_valid : far_node_001000010001.Valid rect_001000010001 := ⟨far_node_0010000100010_valid, far_node_0010000100011_valid⟩

private def far_node_00100001000 : UniformFarTree := .split true far_node_001000010000 far_node_001000010001

private theorem far_node_00100001000_valid : far_node_00100001000.Valid rect_00100001000 := ⟨far_node_001000010000_valid, far_node_001000010001_valid⟩

private def rect_00100001001 : RayRectangle := (rect_0010000100.half false true)

private def rect_001000010010 : RayRectangle := (rect_00100001001.half true false)

private def rect_0010000100100 : RayRectangle := (rect_001000010010.half false false)

private def far_node_0010000100100_ranges : Fin (2+4) → FarPower × FarPower := ![(power_1,power_40),(power_56,power_80),(power_61,power_71),(power_72,power_62),(power_48,power_59),(power_60,power_49)]

private def far_node_0010000100100 : UniformFarTree := .leaf (farRanges far_node_0010000100100_ranges)

private theorem far_node_0010000100100_valid : far_node_0010000100100.Valid rect_0010000100100 := farRanges_valid rect_0010000100100 far_node_0010000100100_ranges (by decide +kernel) (by decide +kernel)

private def rect_0010000100101 : RayRectangle := (rect_001000010010.half false true)

private def far_node_0010000100101_ranges : Fin (2+4) → FarPower × FarPower := ![(power_40,power_42),(power_56,power_80),(power_63,power_73),(power_74,power_64),(power_24,power_54),(power_55,power_25)]

private def far_node_0010000100101 : UniformFarTree := .leaf (farRanges far_node_0010000100101_ranges)

private theorem far_node_0010000100101_valid : far_node_0010000100101.Valid rect_0010000100101 := farRanges_valid rect_0010000100101 far_node_0010000100101_ranges (by decide +kernel) (by decide +kernel)

private def far_node_001000010010 : UniformFarTree := .split false far_node_0010000100100 far_node_0010000100101

private theorem far_node_001000010010_valid : far_node_001000010010.Valid rect_001000010010 := ⟨far_node_0010000100100_valid, far_node_0010000100101_valid⟩

private def rect_001000010011 : RayRectangle := (rect_00100001001.half true true)

private def rect_0010000100110 : RayRectangle := (rect_001000010011.half false false)

private def power_88 : FarPower := ⟨(175/128:ℚ), ⟨⟨(8208278371927/5000000000000:ℚ), (16416577281357/10000000000000:ℚ)⟩, ⟨175, 128, 0⟩, ⟨8208278371927, 5000000000000, 0⟩, ⟨16416577281357, 10000000000000, 0⟩⟩, by decide +kernel⟩

private def power_89 : FarPower := ⟨(81/128:ℚ), ⟨⟨(4842037037767/10000000000000:ℚ), (4842045900277/10000000000000:ℚ)⟩, ⟨81, 64, -1⟩, ⟨4842037037767, 2500000000000, -2⟩, ⟨4842045900277, 2500000000000, -2⟩⟩, by decide +kernel⟩

private def far_node_0010000100110_ranges : Fin (2+4) → FarPower × FarPower := ![(power_1,power_40),(power_80,power_83),(power_65,power_88),(power_89,power_66),(power_54,power_81),(power_82,power_55)]

private def far_node_0010000100110 : UniformFarTree := .leaf (farRanges far_node_0010000100110_ranges)

private theorem far_node_0010000100110_valid : far_node_0010000100110.Valid rect_0010000100110 := farRanges_valid rect_0010000100110 far_node_0010000100110_ranges (by decide +kernel) (by decide +kernel)

private def rect_0010000100111 : RayRectangle := (rect_001000010011.half false true)

private def far_node_0010000100111_ranges : Fin (2+4) → FarPower × FarPower := ![(power_40,power_42),(power_80,power_83),(power_71,power_75),(power_76,power_72),(power_51,power_78),(power_79,power_52)]

private def far_node_0010000100111 : UniformFarTree := .leaf (farRanges far_node_0010000100111_ranges)

private theorem far_node_0010000100111_valid : far_node_0010000100111.Valid rect_0010000100111 := farRanges_valid rect_0010000100111 far_node_0010000100111_ranges (by decide +kernel) (by decide +kernel)

private def far_node_001000010011 : UniformFarTree := .split false far_node_0010000100110 far_node_0010000100111

private theorem far_node_001000010011_valid : far_node_001000010011.Valid rect_001000010011 := ⟨far_node_0010000100110_valid, far_node_0010000100111_valid⟩

private def far_node_00100001001 : UniformFarTree := .split true far_node_001000010010 far_node_001000010011

private theorem far_node_00100001001_valid : far_node_00100001001.Valid rect_00100001001 := ⟨far_node_001000010010_valid, far_node_001000010011_valid⟩

private def far_node_0010000100 : UniformFarTree := .split false far_node_00100001000 far_node_00100001001

private theorem far_node_0010000100_valid : far_node_0010000100.Valid rect_0010000100 := ⟨far_node_00100001000_valid, far_node_00100001001_valid⟩

private def rect_0010000101 : RayRectangle := (rect_001000010.half true true)

private def rect_00100001010 : RayRectangle := (rect_0010000101.half false false)

private def rect_001000010100 : RayRectangle := (rect_00100001010.half true false)

private def rect_0010000101000 : RayRectangle := (rect_001000010100.half false false)

private def power_90 : FarPower := ⟨(7/64:ℚ), ⟨⟨(18732672951/625000000000:ℚ), (37465677543/1250000000000:ℚ)⟩, ⟨7, 4, -4⟩, ⟨18732672951, 9765625000, -6⟩, ⟨37465677543, 19531250000, -6⟩⟩, by decide +kernel⟩

private def power_91 : FarPower := ⟨(55/64:ℚ), ⟨⟨(7864696603633/10000000000000:ℚ), (7864701371213/10000000000000:ℚ)⟩, ⟨55, 32, -1⟩, ⟨7864696603633, 5000000000000, -1⟩, ⟨7864701371213, 5000000000000, -1⟩⟩, by decide +kernel⟩

private def power_92 : FarPower := ⟨(73/64:ℚ), ⟨⟨(3079705562777/2500000000000:ℚ), (492753149383/400000000000:ℚ)⟩, ⟨73, 64, 0⟩, ⟨3079705562777, 2500000000000, 0⟩, ⟨492753149383, 400000000000, 0⟩⟩, by decide +kernel⟩

private def far_node_0010000101000_ranges : Fin (2+4) → FarPower × FarPower := ![(power_18,power_0),(power_83,power_90),(power_65,power_88),(power_89,power_66),(power_86,power_91),(power_92,power_87)]

private def far_node_0010000101000 : UniformFarTree := .leaf (farRanges far_node_0010000101000_ranges)

private theorem far_node_0010000101000_valid : far_node_0010000101000.Valid rect_0010000101000 := farRanges_valid rect_0010000101000 far_node_0010000101000_ranges (by decide +kernel) (by decide +kernel)

private def rect_0010000101001 : RayRectangle := (rect_001000010100.half false true)

private def power_93 : FarPower := ⟨(109/128:ℚ), ⟨⟨(775167774049/1000000000000:ℚ), (7751682722727/10000000000000:ℚ)⟩, ⟨109, 64, -1⟩, ⟨775167774049, 500000000000, -1⟩, ⟨7751682722727, 5000000000000, -1⟩⟩, by decide +kernel⟩

private def power_94 : FarPower := ⟨(147/128:ℚ), ⟨⟨(6226410842723/5000000000000:ℚ), (12452828579449/10000000000000:ℚ)⟩, ⟨147, 128, 0⟩, ⟨6226410842723, 5000000000000, 0⟩, ⟨12452828579449, 10000000000000, 0⟩⟩, by decide +kernel⟩

private def far_node_0010000101001_ranges : Fin (2+4) → FarPower × FarPower := ![(power_0,power_1),(power_83,power_90),(power_71,power_75),(power_76,power_72),(power_81,power_93),(power_94,power_82)]

private def far_node_0010000101001 : UniformFarTree := .leaf (farRanges far_node_0010000101001_ranges)

private theorem far_node_0010000101001_valid : far_node_0010000101001.Valid rect_0010000101001 := farRanges_valid rect_0010000101001 far_node_0010000101001_ranges (by decide +kernel) (by decide +kernel)

private def far_node_001000010100 : UniformFarTree := .split false far_node_0010000101000 far_node_0010000101001

private theorem far_node_001000010100_valid : far_node_001000010100.Valid rect_001000010100 := ⟨far_node_0010000101000_valid, far_node_0010000101001_valid⟩

private def rect_001000010101 : RayRectangle := (rect_00100001010.half true true)

private def power_95 : FarPower := ⟨(1/8:ℚ), ⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩, by decide +kernel⟩

private def power_96 : FarPower := ⟨(89/64:ℚ), ⟨⟨(16864837982927/10000000000000:ℚ), (16864860227887/10000000000000:ℚ)⟩, ⟨89, 64, 0⟩, ⟨16864837982927, 10000000000000, 0⟩, ⟨16864860227887, 10000000000000, 0⟩⟩, by decide +kernel⟩

private def power_97 : FarPower := ⟨(39/64:ℚ), ⟨⟨(4560893040451/10000000000000:ℚ), (912180415379/2000000000000:ℚ)⟩, ⟨39, 32, -1⟩, ⟨4560893040451, 2500000000000, -2⟩, ⟨912180415379, 500000000000, -2⟩⟩, by decide +kernel⟩

private def power_98 : FarPower := ⟨(7/8:ℚ), ⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩, by decide +kernel⟩

private def power_99 : FarPower := ⟨(9/8:ℚ), ⟨⟨(3013108084033/2500000000000:ℚ), (1506554751803/1250000000000:ℚ)⟩, ⟨9, 8, 0⟩, ⟨3013108084033, 2500000000000, 0⟩, ⟨1506554751803, 1250000000000, 0⟩⟩, by decide +kernel⟩

private def far_node_001000010101_ranges : Fin (2+4) → FarPower × FarPower := ![(power_18,power_1),(power_90,power_95),(power_73,power_96),(power_97,power_74),(power_84,power_98),(power_99,power_85)]

private def far_node_001000010101 : UniformFarTree := .leaf (farRanges far_node_001000010101_ranges)

private theorem far_node_001000010101_valid : far_node_001000010101.Valid rect_001000010101 := farRanges_valid rect_001000010101 far_node_001000010101_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00100001010 : UniformFarTree := .split true far_node_001000010100 far_node_001000010101

private theorem far_node_00100001010_valid : far_node_00100001010.Valid rect_00100001010 := ⟨far_node_001000010100_valid, far_node_001000010101_valid⟩

private def rect_00100001011 : RayRectangle := (rect_0010000101.half false true)

private def rect_001000010110 : RayRectangle := (rect_00100001011.half true false)

private def far_node_001000010110_ranges : Fin (2+4) → FarPower × FarPower := ![(power_1,power_42),(power_83,power_90),(power_73,power_96),(power_97,power_74),(power_59,power_84),(power_85,power_60)]

private def far_node_001000010110 : UniformFarTree := .leaf (farRanges far_node_001000010110_ranges)

private theorem far_node_001000010110_valid : far_node_001000010110.Valid rect_001000010110 := farRanges_valid rect_001000010110 far_node_001000010110_ranges (by decide +kernel) (by decide +kernel)

private def rect_001000010111 : RayRectangle := (rect_00100001011.half true true)

private def power_100 : FarPower := ⟨(45/32:ℚ), ⟨⟨(2145770198003/1250000000000:ℚ), (8583092496823/5000000000000:ℚ)⟩, ⟨45, 32, 0⟩, ⟨2145770198003, 1250000000000, 0⟩, ⟨8583092496823, 5000000000000, 0⟩⟩, by decide +kernel⟩

private def power_101 : FarPower := ⟨(19/32:ℚ), ⟨⟨(4376932933999/10000000000000:ℚ), (2188471030369/5000000000000:ℚ)⟩, ⟨19, 16, -1⟩, ⟨4376932933999, 2500000000000, -2⟩, ⟨2188471030369, 1250000000000, -2⟩⟩, by decide +kernel⟩

private def far_node_001000010111_ranges : Fin (2+4) → FarPower × FarPower := ![(power_1,power_42),(power_90,power_95),(power_75,power_100),(power_101,power_76),(power_81,power_91),(power_92,power_82)]

private def far_node_001000010111 : UniformFarTree := .leaf (farRanges far_node_001000010111_ranges)

private theorem far_node_001000010111_valid : far_node_001000010111.Valid rect_001000010111 := farRanges_valid rect_001000010111 far_node_001000010111_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00100001011 : UniformFarTree := .split true far_node_001000010110 far_node_001000010111

private theorem far_node_00100001011_valid : far_node_00100001011.Valid rect_00100001011 := ⟨far_node_001000010110_valid, far_node_001000010111_valid⟩

private def far_node_0010000101 : UniformFarTree := .split false far_node_00100001010 far_node_00100001011

private theorem far_node_0010000101_valid : far_node_0010000101.Valid rect_0010000101 := ⟨far_node_00100001010_valid, far_node_00100001011_valid⟩

private def far_node_001000010 : UniformFarTree := .split true far_node_0010000100 far_node_0010000101

private theorem far_node_001000010_valid : far_node_001000010.Valid rect_001000010 := ⟨far_node_0010000100_valid, far_node_0010000101_valid⟩

private def rect_001000011 : RayRectangle := (rect_00100001.half false true)

private def rect_0010000110 : RayRectangle := (rect_001000011.half true false)

private def rect_00100001100 : RayRectangle := (rect_0010000110.half false false)

private def rect_001000011000 : RayRectangle := (rect_00100001100.half true false)

private def rect_0010000110000 : RayRectangle := (rect_001000011000.half false false)

private def far_node_0010000110000_ranges : Fin (2+4) → FarPower × FarPower := ![(power_42,power_67),(power_56,power_80),(power_65,power_88),(power_89,power_66),(power_38,power_51),(power_52,power_39)]

private def far_node_0010000110000 : UniformFarTree := .leaf (farRanges far_node_0010000110000_ranges)

private theorem far_node_0010000110000_valid : far_node_0010000110000.Valid rect_0010000110000 := farRanges_valid rect_0010000110000 far_node_0010000110000_ranges (by decide +kernel) (by decide +kernel)

private def rect_0010000110001 : RayRectangle := (rect_001000011000.half false true)

private def far_node_0010000110001_ranges : Fin (2+4) → FarPower × FarPower := ![(power_67,power_68),(power_56,power_80),(power_71,power_75),(power_76,power_72),(power_30,power_48),(power_49,power_33)]

private def far_node_0010000110001 : UniformFarTree := .leaf (farRanges far_node_0010000110001_ranges)

private theorem far_node_0010000110001_valid : far_node_0010000110001.Valid rect_0010000110001 := farRanges_valid rect_0010000110001 far_node_0010000110001_ranges (by decide +kernel) (by decide +kernel)

private def far_node_001000011000 : UniformFarTree := .split false far_node_0010000110000 far_node_0010000110001

private theorem far_node_001000011000_valid : far_node_001000011000.Valid rect_001000011000 := ⟨far_node_0010000110000_valid, far_node_0010000110001_valid⟩

private def rect_001000011001 : RayRectangle := (rect_00100001100.half true true)

private def far_node_001000011001_ranges : Fin (2+4) → FarPower × FarPower := ![(power_42,power_68),(power_80,power_83),(power_73,power_96),(power_97,power_74),(power_24,power_59),(power_60,power_25)]

private def far_node_001000011001 : UniformFarTree := .leaf (farRanges far_node_001000011001_ranges)

private theorem far_node_001000011001_valid : far_node_001000011001.Valid rect_001000011001 := farRanges_valid rect_001000011001 far_node_001000011001_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00100001100 : UniformFarTree := .split true far_node_001000011000 far_node_001000011001

private theorem far_node_00100001100_valid : far_node_00100001100.Valid rect_00100001100 := ⟨far_node_001000011000_valid, far_node_001000011001_valid⟩

private def rect_00100001101 : RayRectangle := (rect_0010000110.half false true)

private def rect_001000011010 : RayRectangle := (rect_00100001101.half true false)

private def far_node_001000011010_ranges : Fin (2+4) → FarPower × FarPower := ![(power_68,power_70),(power_56,power_80),(power_73,power_96),(power_97,power_74),(power_34,power_24),(power_25,power_35)]

private def far_node_001000011010 : UniformFarTree := .leaf (farRanges far_node_001000011010_ranges)

private theorem far_node_001000011010_valid : far_node_001000011010.Valid rect_001000011010 := farRanges_valid rect_001000011010 far_node_001000011010_ranges (by decide +kernel) (by decide +kernel)

private def rect_001000011011 : RayRectangle := (rect_00100001101.half true true)

private def far_node_001000011011_ranges : Fin (2+4) → FarPower × FarPower := ![(power_68,power_70),(power_80,power_83),(power_75,power_100),(power_101,power_76),(power_30,power_51),(power_52,power_33)]

private def far_node_001000011011 : UniformFarTree := .leaf (farRanges far_node_001000011011_ranges)

private theorem far_node_001000011011_valid : far_node_001000011011.Valid rect_001000011011 := farRanges_valid rect_001000011011 far_node_001000011011_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00100001101 : UniformFarTree := .split true far_node_001000011010 far_node_001000011011

private theorem far_node_00100001101_valid : far_node_00100001101.Valid rect_00100001101 := ⟨far_node_001000011010_valid, far_node_001000011011_valid⟩

private def far_node_0010000110 : UniformFarTree := .split false far_node_00100001100 far_node_00100001101

private theorem far_node_0010000110_valid : far_node_0010000110.Valid rect_0010000110 := ⟨far_node_00100001100_valid, far_node_00100001101_valid⟩

private def rect_0010000111 : RayRectangle := (rect_001000011.half true true)

private def rect_00100001110 : RayRectangle := (rect_0010000111.half false false)

private def rect_001000011100 : RayRectangle := (rect_00100001110.half true false)

private def far_node_001000011100_ranges : Fin (2+4) → FarPower × FarPower := ![(power_42,power_68),(power_83,power_90),(power_75,power_100),(power_101,power_76),(power_51,power_81),(power_82,power_52)]

private def far_node_001000011100 : UniformFarTree := .leaf (farRanges far_node_001000011100_ranges)

private theorem far_node_001000011100_valid : far_node_001000011100.Valid rect_001000011100 := farRanges_valid rect_001000011100 far_node_001000011100_ranges (by decide +kernel) (by decide +kernel)

private def rect_001000011101 : RayRectangle := (rect_00100001110.half true true)

private def power_102 : FarPower := ⟨(91/64:ℚ), ⟨⟨(17469450061707/10000000000000:ℚ), (8734737328533/5000000000000:ℚ)⟩, ⟨91, 64, 0⟩, ⟨17469450061707, 10000000000000, 0⟩, ⟨8734737328533, 5000000000000, 0⟩⟩, by decide +kernel⟩

private def power_103 : FarPower := ⟨(37/64:ℚ), ⟨⟨(4195783213477/10000000000000:ℚ), (4195792410063/10000000000000:ℚ)⟩, ⟨37, 32, -1⟩, ⟨4195783213477, 2500000000000, -2⟩, ⟨4195792410063, 2500000000000, -2⟩⟩, by decide +kernel⟩

private def far_node_001000011101_ranges : Fin (2+4) → FarPower × FarPower := ![(power_42,power_68),(power_90,power_95),(power_96,power_102),(power_103,power_97),(power_59,power_84),(power_85,power_60)]

private def far_node_001000011101 : UniformFarTree := .leaf (farRanges far_node_001000011101_ranges)

private theorem far_node_001000011101_valid : far_node_001000011101.Valid rect_001000011101 := farRanges_valid rect_001000011101 far_node_001000011101_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00100001110 : UniformFarTree := .split true far_node_001000011100 far_node_001000011101

private theorem far_node_00100001110_valid : far_node_00100001110.Valid rect_00100001110 := ⟨far_node_001000011100_valid, far_node_001000011101_valid⟩

private def rect_00100001111 : RayRectangle := (rect_0010000111.half false true)

private def rect_001000011110 : RayRectangle := (rect_00100001111.half true false)

private def far_node_001000011110_ranges : Fin (2+4) → FarPower × FarPower := ![(power_68,power_70),(power_83,power_90),(power_96,power_102),(power_103,power_97),(power_24,power_59),(power_60,power_25)]

private def far_node_001000011110 : UniformFarTree := .leaf (farRanges far_node_001000011110_ranges)

private theorem far_node_001000011110_valid : far_node_001000011110.Valid rect_001000011110 := farRanges_valid rect_001000011110 far_node_001000011110_ranges (by decide +kernel) (by decide +kernel)

private def rect_001000011111 : RayRectangle := (rect_00100001111.half true true)

private def power_104 : FarPower := ⟨(23/16:ℚ), ⟨⟨(8887347212591/5000000000000:ℚ), (888736011367/500000000000:ℚ)⟩, ⟨23, 16, 0⟩, ⟨8887347212591, 5000000000000, 0⟩, ⟨888736011367, 500000000000, 0⟩⟩, by decide +kernel⟩

private def power_105 : FarPower := ⟨(9/16:ℚ), ⟨⟨(4017475163093/10000000000000:ℚ), (4017484409151/10000000000000:ℚ)⟩, ⟨9, 8, -1⟩, ⟨4017475163093, 2500000000000, -2⟩, ⟨4017484409151, 2500000000000, -2⟩⟩, by decide +kernel⟩

private def far_node_001000011111_ranges : Fin (2+4) → FarPower × FarPower := ![(power_68,power_70),(power_90,power_95),(power_100,power_104),(power_105,power_101),(power_51,power_81),(power_82,power_52)]

private def far_node_001000011111 : UniformFarTree := .leaf (farRanges far_node_001000011111_ranges)

private theorem far_node_001000011111_valid : far_node_001000011111.Valid rect_001000011111 := farRanges_valid rect_001000011111 far_node_001000011111_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00100001111 : UniformFarTree := .split true far_node_001000011110 far_node_001000011111

private theorem far_node_00100001111_valid : far_node_00100001111.Valid rect_00100001111 := ⟨far_node_001000011110_valid, far_node_001000011111_valid⟩

private def far_node_0010000111 : UniformFarTree := .split false far_node_00100001110 far_node_00100001111

private theorem far_node_0010000111_valid : far_node_0010000111.Valid rect_0010000111 := ⟨far_node_00100001110_valid, far_node_00100001111_valid⟩

private def far_node_001000011 : UniformFarTree := .split true far_node_0010000110 far_node_0010000111

private theorem far_node_001000011_valid : far_node_001000011.Valid rect_001000011 := ⟨far_node_0010000110_valid, far_node_0010000111_valid⟩

private def far_node_00100001 : UniformFarTree := .split false far_node_001000010 far_node_001000011

private theorem far_node_00100001_valid : far_node_00100001.Valid rect_00100001 := ⟨far_node_001000010_valid, far_node_001000011_valid⟩

private def far_node_0010000 : UniformFarTree := .split true far_node_00100000 far_node_00100001

private theorem far_node_0010000_valid : far_node_0010000.Valid rect_0010000 := ⟨far_node_00100000_valid, far_node_00100001_valid⟩

private def rect_0010001 : RayRectangle := (rect_001000.half false true)

private def rect_00100010 : RayRectangle := (rect_0010001.half true false)

private def rect_001000100 : RayRectangle := (rect_00100010.half false false)

private def rect_0010001000 : RayRectangle := (rect_001000100.half true false)

private def rect_00100010000 : RayRectangle := (rect_0010001000.half false false)

private def rect_001000100000 : RayRectangle := (rect_00100010000.half true false)

private def rect_0010001000000 : RayRectangle := (rect_001000100000.half false false)

private def power_106 : FarPower := ⟨(41/128:ℚ), ⟨⟨(164570659809/1000000000000:ℚ), (1645714092383/10000000000000:ℚ)⟩, ⟨41, 32, -2⟩, ⟨164570659809, 125000000000, -3⟩, ⟨1645714092383, 1250000000000, -3⟩⟩, by decide +kernel⟩

private def far_node_0010001000000_ranges : Fin (2+4) → FarPower × FarPower := ![(power_70,power_106),(power_41,power_3),(power_45,power_63),(power_64,power_46),(power_58,power_37),(power_36,power_57)]

private def far_node_0010001000000 : UniformFarTree := .leaf (farRanges far_node_0010001000000_ranges)

private theorem far_node_0010001000000_valid : far_node_0010001000000.Valid rect_0010001000000 := farRanges_valid rect_0010001000000 far_node_0010001000000_ranges (by decide +kernel) (by decide +kernel)

private def rect_0010001000001 : RayRectangle := (rect_001000100000.half false true)

private def power_107 : FarPower := ⟨(21/64:ℚ), ⟨⟨(85488904199/500000000000:ℚ), (854892852619/5000000000000:ℚ)⟩, ⟨21, 16, -2⟩, ⟨85488904199, 62500000000, -3⟩, ⟨854892852619, 625000000000, -3⟩⟩, by decide +kernel⟩

private def far_node_0010001000001_ranges : Fin (2+4) → FarPower × FarPower := ![(power_106,power_107),(power_41,power_3),(power_57,power_65),(power_66,power_58),(power_62,power_44),(power_43,power_61)]

private def far_node_0010001000001 : UniformFarTree := .leaf (farRanges far_node_0010001000001_ranges)

private theorem far_node_0010001000001_valid : far_node_0010001000001.Valid rect_0010001000001 := farRanges_valid rect_0010001000001 far_node_0010001000001_ranges (by decide +kernel) (by decide +kernel)

private def far_node_001000100000 : UniformFarTree := .split false far_node_0010001000000 far_node_0010001000001

private theorem far_node_001000100000_valid : far_node_001000100000.Valid rect_001000100000 := ⟨far_node_0010001000000_valid, far_node_0010001000001_valid⟩

private def rect_001000100001 : RayRectangle := (rect_00100010000.half true true)

private def far_node_001000100001_ranges : Fin (2+4) → FarPower × FarPower := ![(power_70,power_107),(power_3,power_19),(power_61,power_73),(power_74,power_62),(power_46,power_6),(power_5,power_45)]

private def far_node_001000100001 : UniformFarTree := .leaf (farRanges far_node_001000100001_ranges)

private theorem far_node_001000100001_valid : far_node_001000100001.Valid rect_001000100001 := farRanges_valid rect_001000100001 far_node_001000100001_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00100010000 : UniformFarTree := .split true far_node_001000100000 far_node_001000100001

private theorem far_node_00100010000_valid : far_node_00100010000.Valid rect_00100010000 := ⟨far_node_001000100000_valid, far_node_001000100001_valid⟩

private def rect_00100010001 : RayRectangle := (rect_0010001000.half false true)

private def rect_001000100010 : RayRectangle := (rect_00100010001.half true false)

private def power_108 : FarPower := ⟨(11/32:ℚ), ⟨⟨(368121668059/2000000000000:ℚ), (92030810111/500000000000:ℚ)⟩, ⟨11, 8, -2⟩, ⟨368121668059, 250000000000, -3⟩, ⟨92030810111, 62500000000, -3⟩⟩, by decide +kernel⟩

private def far_node_001000100010_ranges : Fin (2+4) → FarPower × FarPower := ![(power_107,power_108),(power_41,power_3),(power_61,power_73),(power_74,power_62),(power_66,power_46),(power_45,power_65)]

private def far_node_001000100010 : UniformFarTree := .leaf (farRanges far_node_001000100010_ranges)

private theorem far_node_001000100010_valid : far_node_001000100010.Valid rect_001000100010 := farRanges_valid rect_001000100010 far_node_001000100010_ranges (by decide +kernel) (by decide +kernel)

private def rect_001000100011 : RayRectangle := (rect_00100010001.half true true)

private def far_node_001000100011_ranges : Fin (2+4) → FarPower × FarPower := ![(power_107,power_108),(power_3,power_19),(power_65,power_75),(power_76,power_66),(power_62,power_37),(power_36,power_61)]

private def far_node_001000100011 : UniformFarTree := .leaf (farRanges far_node_001000100011_ranges)

private theorem far_node_001000100011_valid : far_node_001000100011.Valid rect_001000100011 := farRanges_valid rect_001000100011 far_node_001000100011_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00100010001 : UniformFarTree := .split true far_node_001000100010 far_node_001000100011

private theorem far_node_00100010001_valid : far_node_00100010001.Valid rect_00100010001 := ⟨far_node_001000100010_valid, far_node_001000100011_valid⟩

private def far_node_0010001000 : UniformFarTree := .split false far_node_00100010000 far_node_00100010001

private theorem far_node_0010001000_valid : far_node_0010001000.Valid rect_0010001000 := ⟨far_node_00100010000_valid, far_node_00100010001_valid⟩

private def rect_0010001001 : RayRectangle := (rect_001000100.half true true)

private def rect_00100010010 : RayRectangle := (rect_0010001001.half false false)

private def rect_001000100100 : RayRectangle := (rect_00100010010.half true false)

private def far_node_001000100100_ranges : Fin (2+4) → FarPower × FarPower := ![(power_70,power_107),(power_19,power_50),(power_65,power_75),(power_76,power_66),(power_37,power_7),(power_4,power_36)]

private def far_node_001000100100 : UniformFarTree := .leaf (farRanges far_node_001000100100_ranges)

private theorem far_node_001000100100_valid : far_node_001000100100.Valid rect_001000100100 := farRanges_valid rect_001000100100 far_node_001000100100_ranges (by decide +kernel) (by decide +kernel)

private def rect_001000100101 : RayRectangle := (rect_00100010010.half true true)

private def far_node_001000100101_ranges : Fin (2+4) → FarPower × FarPower := ![(power_70,power_107),(power_50,power_56),(power_73,power_96),(power_97,power_74),(power_6,power_34),(power_35,power_5)]

private def far_node_001000100101 : UniformFarTree := .leaf (farRanges far_node_001000100101_ranges)

private theorem far_node_001000100101_valid : far_node_001000100101.Valid rect_001000100101 := farRanges_valid rect_001000100101 far_node_001000100101_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00100010010 : UniformFarTree := .split true far_node_001000100100 far_node_001000100101

private theorem far_node_00100010010_valid : far_node_00100010010.Valid rect_00100010010 := ⟨far_node_001000100100_valid, far_node_001000100101_valid⟩

private def rect_00100010011 : RayRectangle := (rect_0010001001.half false true)

private def rect_001000100110 : RayRectangle := (rect_00100010011.half true false)

private def far_node_001000100110_ranges : Fin (2+4) → FarPower × FarPower := ![(power_107,power_108),(power_19,power_50),(power_73,power_96),(power_97,power_74),(power_46,power_6),(power_5,power_45)]

private def far_node_001000100110 : UniformFarTree := .leaf (farRanges far_node_001000100110_ranges)

private theorem far_node_001000100110_valid : far_node_001000100110.Valid rect_001000100110 := farRanges_valid rect_001000100110 far_node_001000100110_ranges (by decide +kernel) (by decide +kernel)

private def rect_001000100111 : RayRectangle := (rect_00100010011.half true true)

private def far_node_001000100111_ranges : Fin (2+4) → FarPower × FarPower := ![(power_107,power_108),(power_50,power_56),(power_75,power_100),(power_101,power_76),(power_37,power_7),(power_4,power_36)]

private def far_node_001000100111 : UniformFarTree := .leaf (farRanges far_node_001000100111_ranges)

private theorem far_node_001000100111_valid : far_node_001000100111.Valid rect_001000100111 := farRanges_valid rect_001000100111 far_node_001000100111_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00100010011 : UniformFarTree := .split true far_node_001000100110 far_node_001000100111

private theorem far_node_00100010011_valid : far_node_00100010011.Valid rect_00100010011 := ⟨far_node_001000100110_valid, far_node_001000100111_valid⟩

private def far_node_0010001001 : UniformFarTree := .split false far_node_00100010010 far_node_00100010011

private theorem far_node_0010001001_valid : far_node_0010001001.Valid rect_0010001001 := ⟨far_node_00100010010_valid, far_node_00100010011_valid⟩

private def far_node_001000100 : UniformFarTree := .split true far_node_0010001000 far_node_0010001001

private theorem far_node_001000100_valid : far_node_001000100.Valid rect_001000100 := ⟨far_node_0010001000_valid, far_node_0010001001_valid⟩

private def rect_001000101 : RayRectangle := (rect_00100010.half false true)

private def rect_0010001010 : RayRectangle := (rect_001000101.half true false)

private def rect_00100010100 : RayRectangle := (rect_0010001010.half false false)

private def rect_001000101000 : RayRectangle := (rect_00100010100.half true false)

private def power_109 : FarPower := ⟨(23/64:ℚ), ⟨⟨(987482404647/5000000000000:ℚ), (1974972893941/10000000000000:ℚ)⟩, ⟨23, 16, -2⟩, ⟨987482404647, 625000000000, -3⟩, ⟨1974972893941, 1250000000000, -3⟩⟩, by decide +kernel⟩

private def far_node_001000101000_ranges : Fin (2+4) → FarPower × FarPower := ![(power_108,power_109),(power_41,power_3),(power_65,power_75),(power_76,power_66),(power_74,power_62),(power_61,power_73)]

private def far_node_001000101000 : UniformFarTree := .leaf (farRanges far_node_001000101000_ranges)

private theorem far_node_001000101000_valid : far_node_001000101000.Valid rect_001000101000 := farRanges_valid rect_001000101000 far_node_001000101000_ranges (by decide +kernel) (by decide +kernel)

private def rect_001000101001 : RayRectangle := (rect_00100010100.half true true)

private def far_node_001000101001_ranges : Fin (2+4) → FarPower × FarPower := ![(power_108,power_109),(power_3,power_19),(power_73,power_96),(power_97,power_74),(power_66,power_46),(power_45,power_65)]

private def far_node_001000101001 : UniformFarTree := .leaf (farRanges far_node_001000101001_ranges)

private theorem far_node_001000101001_valid : far_node_001000101001.Valid rect_001000101001 := farRanges_valid rect_001000101001 far_node_001000101001_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00100010100 : UniformFarTree := .split true far_node_001000101000 far_node_001000101001

private theorem far_node_00100010100_valid : far_node_00100010100.Valid rect_00100010100 := ⟨far_node_001000101000_valid, far_node_001000101001_valid⟩

private def rect_00100010101 : RayRectangle := (rect_0010001010.half false true)

private def power_110 : FarPower := ⟨(3/8:ℚ), ⟨⟨(264097875277/1250000000000:ℚ), (2112791291353/10000000000000:ℚ)⟩, ⟨3, 2, -2⟩, ⟨264097875277, 156250000000, -3⟩, ⟨2112791291353, 1250000000000, -3⟩⟩, by decide +kernel⟩

private def far_node_00100010101_ranges : Fin (2+4) → FarPower × FarPower := ![(power_109,power_110),(power_41,power_19),(power_73,power_100),(power_101,power_74),(power_76,power_62),(power_61,power_75)]

private def far_node_00100010101 : UniformFarTree := .leaf (farRanges far_node_00100010101_ranges)

private theorem far_node_00100010101_valid : far_node_00100010101.Valid rect_00100010101 := farRanges_valid rect_00100010101 far_node_00100010101_ranges (by decide +kernel) (by decide +kernel)

private def far_node_0010001010 : UniformFarTree := .split false far_node_00100010100 far_node_00100010101

private theorem far_node_0010001010_valid : far_node_0010001010.Valid rect_0010001010 := ⟨far_node_00100010100_valid, far_node_00100010101_valid⟩

private def rect_0010001011 : RayRectangle := (rect_001000101.half true true)

private def rect_00100010110 : RayRectangle := (rect_0010001011.half false false)

private def rect_001000101100 : RayRectangle := (rect_00100010110.half true false)

private def far_node_001000101100_ranges : Fin (2+4) → FarPower × FarPower := ![(power_108,power_109),(power_19,power_50),(power_75,power_100),(power_101,power_76),(power_62,power_37),(power_36,power_61)]

private def far_node_001000101100 : UniformFarTree := .leaf (farRanges far_node_001000101100_ranges)

private theorem far_node_001000101100_valid : far_node_001000101100.Valid rect_001000101100 := farRanges_valid rect_001000101100 far_node_001000101100_ranges (by decide +kernel) (by decide +kernel)

private def rect_001000101101 : RayRectangle := (rect_00100010110.half true true)

private def far_node_001000101101_ranges : Fin (2+4) → FarPower × FarPower := ![(power_108,power_109),(power_50,power_56),(power_96,power_102),(power_103,power_97),(power_46,power_6),(power_5,power_45)]

private def far_node_001000101101 : UniformFarTree := .leaf (farRanges far_node_001000101101_ranges)

private theorem far_node_001000101101_valid : far_node_001000101101.Valid rect_001000101101 := farRanges_valid rect_001000101101 far_node_001000101101_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00100010110 : UniformFarTree := .split true far_node_001000101100 far_node_001000101101

private theorem far_node_00100010110_valid : far_node_00100010110.Valid rect_00100010110 := ⟨far_node_001000101100_valid, far_node_001000101101_valid⟩

private def rect_00100010111 : RayRectangle := (rect_0010001011.half false true)

private def far_node_00100010111_ranges : Fin (2+4) → FarPower × FarPower := ![(power_109,power_110),(power_19,power_56),(power_96,power_104),(power_105,power_97),(power_66,power_37),(power_36,power_65)]

private def far_node_00100010111 : UniformFarTree := .leaf (farRanges far_node_00100010111_ranges)

private theorem far_node_00100010111_valid : far_node_00100010111.Valid rect_00100010111 := farRanges_valid rect_00100010111 far_node_00100010111_ranges (by decide +kernel) (by decide +kernel)

private def far_node_0010001011 : UniformFarTree := .split false far_node_00100010110 far_node_00100010111

private theorem far_node_0010001011_valid : far_node_0010001011.Valid rect_0010001011 := ⟨far_node_00100010110_valid, far_node_00100010111_valid⟩

private def far_node_001000101 : UniformFarTree := .split true far_node_0010001010 far_node_0010001011

private theorem far_node_001000101_valid : far_node_001000101.Valid rect_001000101 := ⟨far_node_0010001010_valid, far_node_0010001011_valid⟩

private def far_node_00100010 : UniformFarTree := .split false far_node_001000100 far_node_001000101

private theorem far_node_00100010_valid : far_node_00100010.Valid rect_00100010 := ⟨far_node_001000100_valid, far_node_001000101_valid⟩

private def rect_00100011 : RayRectangle := (rect_0010001.half true true)

private def rect_001000110 : RayRectangle := (rect_00100011.half false false)

private def rect_0010001100 : RayRectangle := (rect_001000110.half true false)

private def rect_00100011000 : RayRectangle := (rect_0010001100.half false false)

private def rect_001000110000 : RayRectangle := (rect_00100011000.half true false)

private def far_node_001000110000_ranges : Fin (2+4) → FarPower × FarPower := ![(power_70,power_107),(power_56,power_80),(power_75,power_100),(power_101,power_76),(power_7,power_30),(power_33,power_4)]

private def far_node_001000110000 : UniformFarTree := .leaf (farRanges far_node_001000110000_ranges)

private theorem far_node_001000110000_valid : far_node_001000110000.Valid rect_001000110000 := farRanges_valid rect_001000110000 far_node_001000110000_ranges (by decide +kernel) (by decide +kernel)

private def rect_001000110001 : RayRectangle := (rect_00100011000.half true true)

private def far_node_001000110001_ranges : Fin (2+4) → FarPower × FarPower := ![(power_70,power_107),(power_80,power_83),(power_96,power_102),(power_103,power_97),(power_34,power_24),(power_25,power_35)]

private def far_node_001000110001 : UniformFarTree := .leaf (farRanges far_node_001000110001_ranges)

private theorem far_node_001000110001_valid : far_node_001000110001.Valid rect_001000110001 := farRanges_valid rect_001000110001 far_node_001000110001_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00100011000 : UniformFarTree := .split true far_node_001000110000 far_node_001000110001

private theorem far_node_00100011000_valid : far_node_00100011000.Valid rect_00100011000 := ⟨far_node_001000110000_valid, far_node_001000110001_valid⟩

private def rect_00100011001 : RayRectangle := (rect_0010001100.half false true)

private def rect_001000110010 : RayRectangle := (rect_00100011001.half true false)

private def far_node_001000110010_ranges : Fin (2+4) → FarPower × FarPower := ![(power_107,power_108),(power_56,power_80),(power_96,power_102),(power_103,power_97),(power_6,power_34),(power_35,power_5)]

private def far_node_001000110010 : UniformFarTree := .leaf (farRanges far_node_001000110010_ranges)

private theorem far_node_001000110010_valid : far_node_001000110010.Valid rect_001000110010 := farRanges_valid rect_001000110010 far_node_001000110010_ranges (by decide +kernel) (by decide +kernel)

private def rect_001000110011 : RayRectangle := (rect_00100011001.half true true)

private def far_node_001000110011_ranges : Fin (2+4) → FarPower × FarPower := ![(power_107,power_108),(power_80,power_83),(power_100,power_104),(power_105,power_101),(power_7,power_30),(power_33,power_4)]

private def far_node_001000110011 : UniformFarTree := .leaf (farRanges far_node_001000110011_ranges)

private theorem far_node_001000110011_valid : far_node_001000110011.Valid rect_001000110011 := farRanges_valid rect_001000110011 far_node_001000110011_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00100011001 : UniformFarTree := .split true far_node_001000110010 far_node_001000110011

private theorem far_node_00100011001_valid : far_node_00100011001.Valid rect_00100011001 := ⟨far_node_001000110010_valid, far_node_001000110011_valid⟩

private def far_node_0010001100 : UniformFarTree := .split false far_node_00100011000 far_node_00100011001

private theorem far_node_0010001100_valid : far_node_0010001100.Valid rect_0010001100 := ⟨far_node_00100011000_valid, far_node_00100011001_valid⟩

private def rect_0010001101 : RayRectangle := (rect_001000110.half true true)

private def rect_00100011010 : RayRectangle := (rect_0010001101.half false false)

private def rect_001000110100 : RayRectangle := (rect_00100011010.half true false)

private def far_node_001000110100_ranges : Fin (2+4) → FarPower × FarPower := ![(power_70,power_107),(power_83,power_90),(power_100,power_104),(power_105,power_101),(power_30,power_51),(power_52,power_33)]

private def far_node_001000110100 : UniformFarTree := .leaf (farRanges far_node_001000110100_ranges)

private theorem far_node_001000110100_valid : far_node_001000110100.Valid rect_001000110100 := farRanges_valid rect_001000110100 far_node_001000110100_ranges (by decide +kernel) (by decide +kernel)

private def rect_001000110101 : RayRectangle := (rect_00100011010.half true true)

private def power_111 : FarPower := ⟨(93/64:ℚ), ⟨⟨(18081885822389/10000000000000:ℚ), (9040956426201/5000000000000:ℚ)⟩, ⟨93, 64, 0⟩, ⟨18081885822389, 10000000000000, 0⟩, ⟨9040956426201, 5000000000000, 0⟩⟩, by decide +kernel⟩

private def power_112 : FarPower := ⟨(35/64:ℚ), ⟨⟨(384204128729/1000000000000:ℚ), (384205056253/1000000000000:ℚ)⟩, ⟨35, 32, -1⟩, ⟨384204128729, 250000000000, -2⟩, ⟨384205056253, 250000000000, -2⟩⟩, by decide +kernel⟩

private def far_node_001000110101_ranges : Fin (2+4) → FarPower × FarPower := ![(power_70,power_107),(power_90,power_95),(power_102,power_111),(power_112,power_103),(power_24,power_59),(power_60,power_25)]

private def far_node_001000110101 : UniformFarTree := .leaf (farRanges far_node_001000110101_ranges)

private theorem far_node_001000110101_valid : far_node_001000110101.Valid rect_001000110101 := farRanges_valid rect_001000110101 far_node_001000110101_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00100011010 : UniformFarTree := .split true far_node_001000110100 far_node_001000110101

private theorem far_node_00100011010_valid : far_node_00100011010.Valid rect_00100011010 := ⟨far_node_001000110100_valid, far_node_001000110101_valid⟩

private def rect_00100011011 : RayRectangle := (rect_0010001101.half false true)

private def power_113 : FarPower := ⟨(47/32:ℚ), ⟨⟨(18391015536393/10000000000000:ℚ), (2298880476913/1250000000000:ℚ)⟩, ⟨47, 32, 0⟩, ⟨18391015536393, 10000000000000, 0⟩, ⟨2298880476913, 1250000000000, 0⟩⟩, by decide +kernel⟩

private def power_114 : FarPower := ⟨(17/32:ℚ), ⟨⟨(1834757697149/5000000000000:ℚ), (1834762339259/5000000000000:ℚ)⟩, ⟨17, 16, -1⟩, ⟨1834757697149, 1250000000000, -2⟩, ⟨1834762339259, 1250000000000, -2⟩⟩, by decide +kernel⟩

private def far_node_00100011011_ranges : Fin (2+4) → FarPower × FarPower := ![(power_107,power_108),(power_83,power_95),(power_102,power_113),(power_114,power_103),(power_34,power_51),(power_52,power_35)]

private def far_node_00100011011 : UniformFarTree := .leaf (farRanges far_node_00100011011_ranges)

private theorem far_node_00100011011_valid : far_node_00100011011.Valid rect_00100011011 := farRanges_valid rect_00100011011 far_node_00100011011_ranges (by decide +kernel) (by decide +kernel)

private def far_node_0010001101 : UniformFarTree := .split false far_node_00100011010 far_node_00100011011

private theorem far_node_0010001101_valid : far_node_0010001101.Valid rect_0010001101 := ⟨far_node_00100011010_valid, far_node_00100011011_valid⟩

private def far_node_001000110 : UniformFarTree := .split true far_node_0010001100 far_node_0010001101

private theorem far_node_001000110_valid : far_node_001000110.Valid rect_001000110 := ⟨far_node_0010001100_valid, far_node_0010001101_valid⟩

private def rect_001000111 : RayRectangle := (rect_00100011.half false true)

private def rect_0010001110 : RayRectangle := (rect_001000111.half true false)

private def rect_00100011100 : RayRectangle := (rect_0010001110.half false false)

private def far_node_00100011100_ranges : Fin (2+4) → FarPower × FarPower := ![(power_108,power_109),(power_56,power_83),(power_100,power_111),(power_112,power_101),(power_37,power_34),(power_35,power_36)]

private def far_node_00100011100 : UniformFarTree := .leaf (farRanges far_node_00100011100_ranges)

private theorem far_node_00100011100_valid : far_node_00100011100.Valid rect_00100011100 := farRanges_valid rect_00100011100 far_node_00100011100_ranges (by decide +kernel) (by decide +kernel)

private def rect_00100011101 : RayRectangle := (rect_0010001110.half false true)

private def far_node_00100011101_ranges : Fin (2+4) → FarPower × FarPower := ![(power_109,power_110),(power_56,power_83),(power_102,power_113),(power_114,power_103),(power_46,power_7),(power_4,power_45)]

private def far_node_00100011101 : UniformFarTree := .leaf (farRanges far_node_00100011101_ranges)

private theorem far_node_00100011101_valid : far_node_00100011101.Valid rect_00100011101 := farRanges_valid rect_00100011101 far_node_00100011101_ranges (by decide +kernel) (by decide +kernel)

private def far_node_0010001110 : UniformFarTree := .split false far_node_00100011100 far_node_00100011101

private theorem far_node_0010001110_valid : far_node_0010001110.Valid rect_0010001110 := ⟨far_node_00100011100_valid, far_node_00100011101_valid⟩

private def rect_0010001111 : RayRectangle := (rect_001000111.half true true)

private def rect_00100011110 : RayRectangle := (rect_0010001111.half false false)

private def power_115 : FarPower := ⟨(95/64:ℚ), ⟨⟨(3740414996379/2000000000000:ℚ), (1168881533171/625000000000:ℚ)⟩, ⟨95, 64, 0⟩, ⟨3740414996379, 2000000000000, 0⟩, ⟨1168881533171, 625000000000, 0⟩⟩, by decide +kernel⟩

private def power_116 : FarPower := ⟨(33/64:ℚ), ⟨⟨(874983172001/2500000000000:ℚ), (3499941961099/10000000000000:ℚ)⟩, ⟨33, 32, -1⟩, ⟨874983172001, 625000000000, -2⟩, ⟨3499941961099, 2500000000000, -2⟩⟩, by decide +kernel⟩

private def far_node_00100011110_ranges : Fin (2+4) → FarPower × FarPower := ![(power_108,power_109),(power_83,power_95),(power_104,power_115),(power_116,power_105),(power_7,power_24),(power_25,power_4)]

private def far_node_00100011110 : UniformFarTree := .leaf (farRanges far_node_00100011110_ranges)

private theorem far_node_00100011110_valid : far_node_00100011110.Valid rect_00100011110 := farRanges_valid rect_00100011110 far_node_00100011110_ranges (by decide +kernel) (by decide +kernel)

private def rect_00100011111 : RayRectangle := (rect_0010001111.half false true)

private def power_117 : FarPower := ⟨(3/2:ℚ), ⟨⟨(9507527850939/5000000000000:ℚ), (19015086541673/10000000000000:ℚ)⟩, ⟨3, 2, 0⟩, ⟨9507527850939, 5000000000000, 0⟩, ⟨19015086541673, 10000000000000, 0⟩⟩, by decide +kernel⟩

private def power_118 : FarPower := ⟨(1/2:ℚ), ⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩, by decide +kernel⟩

private def far_node_00100011111_ranges : Fin (2+4) → FarPower × FarPower := ![(power_109,power_110),(power_83,power_95),(power_111,power_117),(power_118,power_112),(power_6,power_30),(power_33,power_5)]

private def far_node_00100011111 : UniformFarTree := .leaf (farRanges far_node_00100011111_ranges)

private theorem far_node_00100011111_valid : far_node_00100011111.Valid rect_00100011111 := farRanges_valid rect_00100011111 far_node_00100011111_ranges (by decide +kernel) (by decide +kernel)

private def far_node_0010001111 : UniformFarTree := .split false far_node_00100011110 far_node_00100011111

private theorem far_node_0010001111_valid : far_node_0010001111.Valid rect_0010001111 := ⟨far_node_00100011110_valid, far_node_00100011111_valid⟩

private def far_node_001000111 : UniformFarTree := .split true far_node_0010001110 far_node_0010001111

private theorem far_node_001000111_valid : far_node_001000111.Valid rect_001000111 := ⟨far_node_0010001110_valid, far_node_0010001111_valid⟩

private def far_node_00100011 : UniformFarTree := .split false far_node_001000110 far_node_001000111

private theorem far_node_00100011_valid : far_node_00100011.Valid rect_00100011 := ⟨far_node_001000110_valid, far_node_001000111_valid⟩

private def far_node_0010001 : UniformFarTree := .split true far_node_00100010 far_node_00100011

private theorem far_node_0010001_valid : far_node_0010001.Valid rect_0010001 := ⟨far_node_00100010_valid, far_node_00100011_valid⟩

private def far_node_001000 : UniformFarTree := .split false far_node_0010000 far_node_0010001

private theorem far_node_001000_valid : far_node_001000.Valid rect_001000 := ⟨far_node_0010000_valid, far_node_0010001_valid⟩

private def rect_001001 : RayRectangle := (rect_00100.half true true)

private def rect_0010010 : RayRectangle := (rect_001001.half false false)

private def rect_00100100 : RayRectangle := (rect_0010010.half true false)

private def rect_001001000 : RayRectangle := (rect_00100100.half false false)

private def rect_0010010000 : RayRectangle := (rect_001001000.half true false)

private def rect_00100100000 : RayRectangle := (rect_0010010000.half false false)

private def rect_001001000000 : RayRectangle := (rect_00100100000.half true false)

private def power_119 : FarPower := ⟨(9/64:ℚ), ⟨⟨(89277040289/2000000000000:ℚ), (446388704083/10000000000000:ℚ)⟩, ⟨9, 8, -3⟩, ⟨89277040289, 62500000000, -5⟩, ⟨446388704083, 312500000000, -5⟩⟩, by decide +kernel⟩

private def power_120 : FarPower := ⟨(57/64:ℚ), ⟨⟨(8322775852709/10000000000000:ℚ), (4161389854441/5000000000000:ℚ)⟩, ⟨57, 32, -1⟩, ⟨8322775852709, 5000000000000, -1⟩, ⟨4161389854441, 2500000000000, -1⟩⟩, by decide +kernel⟩

private def power_121 : FarPower := ⟨(71/64:ℚ), ⟨⟨(11788197972071/10000000000000:ℚ), (11788202866383/10000000000000:ℚ)⟩, ⟨71, 64, 0⟩, ⟨11788197972071, 10000000000000, 0⟩, ⟨11788202866383, 10000000000000, 0⟩⟩, by decide +kernel⟩

private def far_node_001001000000_ranges : Fin (2+4) → FarPower × FarPower := ![(power_18,power_1),(power_95,power_119),(power_75,power_100),(power_101,power_76),(power_91,power_120),(power_121,power_92)]

private def far_node_001001000000 : UniformFarTree := .leaf (farRanges far_node_001001000000_ranges)

private theorem far_node_001001000000_valid : far_node_001001000000.Valid rect_001001000000 := farRanges_valid rect_001001000000 far_node_001001000000_ranges (by decide +kernel) (by decide +kernel)

private def rect_001001000001 : RayRectangle := (rect_00100100000.half true true)

private def power_122 : FarPower := ⟨(5/32:ℚ), ⟨⟨(527513725001/10000000000000:ℚ), (527517641909/10000000000000:ℚ)⟩, ⟨5, 4, -3⟩, ⟨527513725001, 312500000000, -5⟩, ⟨527517641909, 312500000000, -5⟩⟩, by decide +kernel⟩

private def power_123 : FarPower := ⟨(29/32:ℚ), ⟨⟨(2138846703807/2500000000000:ℚ), (8555390184003/10000000000000:ℚ)⟩, ⟨29, 16, -1⟩, ⟨2138846703807, 1250000000000, -1⟩, ⟨8555390184003, 5000000000000, -1⟩⟩, by decide +kernel⟩

private def power_124 : FarPower := ⟨(35/32:ℚ), ⟨⟨(5763065854271/5000000000000:ℚ), (1440766980009/1250000000000:ℚ)⟩, ⟨35, 32, 0⟩, ⟨5763065854271, 5000000000000, 0⟩, ⟨1440766980009, 1250000000000, 0⟩⟩, by decide +kernel⟩

private def far_node_001001000001_ranges : Fin (2+4) → FarPower × FarPower := ![(power_18,power_1),(power_119,power_122),(power_96,power_102),(power_103,power_97),(power_98,power_123),(power_124,power_99)]

private def far_node_001001000001 : UniformFarTree := .leaf (farRanges far_node_001001000001_ranges)

private theorem far_node_001001000001_valid : far_node_001001000001.Valid rect_001001000001 := farRanges_valid rect_001001000001 far_node_001001000001_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00100100000 : UniformFarTree := .split true far_node_001001000000 far_node_001001000001

private theorem far_node_00100100000_valid : far_node_00100100000.Valid rect_00100100000 := ⟨far_node_001001000000_valid, far_node_001001000001_valid⟩

private def rect_00100100001 : RayRectangle := (rect_0010010000.half false true)

private def rect_001001000010 : RayRectangle := (rect_00100100001.half true false)

private def far_node_001001000010_ranges : Fin (2+4) → FarPower × FarPower := ![(power_1,power_42),(power_95,power_119),(power_96,power_102),(power_103,power_97),(power_84,power_98),(power_99,power_85)]

private def far_node_001001000010 : UniformFarTree := .leaf (farRanges far_node_001001000010_ranges)

private theorem far_node_001001000010_valid : far_node_001001000010.Valid rect_001001000010 := farRanges_valid rect_001001000010 far_node_001001000010_ranges (by decide +kernel) (by decide +kernel)

private def rect_001001000011 : RayRectangle := (rect_00100100001.half true true)

private def far_node_001001000011_ranges : Fin (2+4) → FarPower × FarPower := ![(power_1,power_42),(power_119,power_122),(power_100,power_104),(power_105,power_101),(power_91,power_120),(power_121,power_92)]

private def far_node_001001000011 : UniformFarTree := .leaf (farRanges far_node_001001000011_ranges)

private theorem far_node_001001000011_valid : far_node_001001000011.Valid rect_001001000011 := farRanges_valid rect_001001000011 far_node_001001000011_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00100100001 : UniformFarTree := .split true far_node_001001000010 far_node_001001000011

private theorem far_node_00100100001_valid : far_node_00100100001.Valid rect_00100100001 := ⟨far_node_001001000010_valid, far_node_001001000011_valid⟩

private def far_node_0010010000 : UniformFarTree := .split false far_node_00100100000 far_node_00100100001

private theorem far_node_0010010000_valid : far_node_0010010000.Valid rect_0010010000 := ⟨far_node_00100100000_valid, far_node_00100100001_valid⟩

private def rect_0010010001 : RayRectangle := (rect_001001000.half true true)

private def rect_00100100010 : RayRectangle := (rect_0010010001.half false false)

private def rect_001001000100 : RayRectangle := (rect_00100100010.half true false)

private def power_125 : FarPower := ⟨(11/64:ℚ), ⟨⟨(613535475831/10000000000000:ℚ), (153384949391/2500000000000:ℚ)⟩, ⟨11, 8, -3⟩, ⟨613535475831, 312500000000, -5⟩, ⟨153384949391, 78125000000, -5⟩⟩, by decide +kernel⟩

private def power_126 : FarPower := ⟨(59/64:ℚ), ⟨⟨(8790355749093/10000000000000:ℚ), (351614344373/400000000000:ℚ)⟩, ⟨59, 32, -1⟩, ⟨8790355749093, 5000000000000, -1⟩, ⟨351614344373, 200000000000, -1⟩⟩, by decide +kernel⟩

private def power_127 : FarPower := ⟨(69/64:ℚ), ⟨⟨(5633123173911/5000000000000:ℚ), (1408281217221/1250000000000:ℚ)⟩, ⟨69, 64, 0⟩, ⟨5633123173911, 5000000000000, 0⟩, ⟨1408281217221, 1250000000000, 0⟩⟩, by decide +kernel⟩

private def far_node_001001000100_ranges : Fin (2+4) → FarPower × FarPower := ![(power_18,power_1),(power_122,power_125),(power_100,power_104),(power_105,power_101),(power_120,power_126),(power_127,power_121)]

private def far_node_001001000100 : UniformFarTree := .leaf (farRanges far_node_001001000100_ranges)

private theorem far_node_001001000100_valid : far_node_001001000100.Valid rect_001001000100 := farRanges_valid rect_001001000100 far_node_001001000100_ranges (by decide +kernel) (by decide +kernel)

private def rect_001001000101 : RayRectangle := (rect_00100100010.half true true)

private def power_128 : FarPower := ⟨(3/16:ℚ), ⟨⟨(140852053771/2000000000000:ℚ), (140852996907/2000000000000:ℚ)⟩, ⟨3, 2, -3⟩, ⟨140852053771, 125000000000, -4⟩, ⟨140852996907, 125000000000, -4⟩⟩, by decide +kernel⟩

private def power_129 : FarPower := ⟨(15/16:ℚ), ⟨⟨(451383299151/500000000000:ℚ), (564229269597/625000000000:ℚ)⟩, ⟨15, 8, -1⟩, ⟨451383299151, 250000000000, -1⟩, ⟨564229269597, 312500000000, -1⟩⟩, by decide +kernel⟩

private def power_130 : FarPower := ⟨(17/16:ℚ), ⟨⟨(2201710990731/2000000000000:ℚ), (11008557623217/10000000000000:ℚ)⟩, ⟨17, 16, 0⟩, ⟨2201710990731, 2000000000000, 0⟩, ⟨11008557623217, 10000000000000, 0⟩⟩, by decide +kernel⟩

private def far_node_001001000101_ranges : Fin (2+4) → FarPower × FarPower := ![(power_18,power_1),(power_125,power_128),(power_102,power_111),(power_112,power_103),(power_123,power_129),(power_130,power_124)]

private def far_node_001001000101 : UniformFarTree := .leaf (farRanges far_node_001001000101_ranges)

private theorem far_node_001001000101_valid : far_node_001001000101.Valid rect_001001000101 := farRanges_valid rect_001001000101 far_node_001001000101_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00100100010 : UniformFarTree := .split true far_node_001001000100 far_node_001001000101

private theorem far_node_00100100010_valid : far_node_00100100010.Valid rect_00100100010 := ⟨far_node_001001000100_valid, far_node_001001000101_valid⟩

private def rect_00100100011 : RayRectangle := (rect_0010010001.half false true)

private def far_node_00100100011_ranges : Fin (2+4) → FarPower × FarPower := ![(power_1,power_42),(power_122,power_128),(power_102,power_113),(power_114,power_103),(power_98,power_126),(power_127,power_99)]

private def far_node_00100100011 : UniformFarTree := .leaf (farRanges far_node_00100100011_ranges)

private theorem far_node_00100100011_valid : far_node_00100100011.Valid rect_00100100011 := farRanges_valid rect_00100100011 far_node_00100100011_ranges (by decide +kernel) (by decide +kernel)

private def far_node_0010010001 : UniformFarTree := .split false far_node_00100100010 far_node_00100100011

private theorem far_node_0010010001_valid : far_node_0010010001.Valid rect_0010010001 := ⟨far_node_00100100010_valid, far_node_00100100011_valid⟩

private def far_node_001001000 : UniformFarTree := .split true far_node_0010010000 far_node_0010010001

private theorem far_node_001001000_valid : far_node_001001000.Valid rect_001001000 := ⟨far_node_0010010000_valid, far_node_0010010001_valid⟩

private def rect_001001001 : RayRectangle := (rect_00100100.half false true)

private def rect_0010010010 : RayRectangle := (rect_001001001.half true false)

private def rect_00100100100 : RayRectangle := (rect_0010010010.half false false)

private def rect_001001001000 : RayRectangle := (rect_00100100100.half true false)

private def far_node_001001001000_ranges : Fin (2+4) → FarPower × FarPower := ![(power_42,power_68),(power_95,power_119),(power_100,power_104),(power_105,power_101),(power_81,power_91),(power_92,power_82)]

private def far_node_001001001000 : UniformFarTree := .leaf (farRanges far_node_001001001000_ranges)

private theorem far_node_001001001000_valid : far_node_001001001000.Valid rect_001001001000 := farRanges_valid rect_001001001000 far_node_001001001000_ranges (by decide +kernel) (by decide +kernel)

private def rect_001001001001 : RayRectangle := (rect_00100100100.half true true)

private def far_node_001001001001_ranges : Fin (2+4) → FarPower × FarPower := ![(power_42,power_68),(power_119,power_122),(power_102,power_111),(power_112,power_103),(power_84,power_98),(power_99,power_85)]

private def far_node_001001001001 : UniformFarTree := .leaf (farRanges far_node_001001001001_ranges)

private theorem far_node_001001001001_valid : far_node_001001001001.Valid rect_001001001001 := farRanges_valid rect_001001001001 far_node_001001001001_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00100100100 : UniformFarTree := .split true far_node_001001001000 far_node_001001001001

private theorem far_node_00100100100_valid : far_node_00100100100.Valid rect_00100100100 := ⟨far_node_001001001000_valid, far_node_001001001001_valid⟩

private def rect_00100100101 : RayRectangle := (rect_0010010010.half false true)

private def far_node_00100100101_ranges : Fin (2+4) → FarPower × FarPower := ![(power_68,power_70),(power_95,power_122),(power_102,power_113),(power_114,power_103),(power_59,power_91),(power_92,power_60)]

private def far_node_00100100101 : UniformFarTree := .leaf (farRanges far_node_00100100101_ranges)

private theorem far_node_00100100101_valid : far_node_00100100101.Valid rect_00100100101 := farRanges_valid rect_00100100101 far_node_00100100101_ranges (by decide +kernel) (by decide +kernel)

private def far_node_0010010010 : UniformFarTree := .split false far_node_00100100100 far_node_00100100101

private theorem far_node_0010010010_valid : far_node_0010010010.Valid rect_0010010010 := ⟨far_node_00100100100_valid, far_node_00100100101_valid⟩

private def rect_0010010011 : RayRectangle := (rect_001001001.half true true)

private def rect_00100100110 : RayRectangle := (rect_0010010011.half false false)

private def far_node_00100100110_ranges : Fin (2+4) → FarPower × FarPower := ![(power_42,power_68),(power_122,power_128),(power_104,power_115),(power_116,power_105),(power_91,power_123),(power_124,power_92)]

private def far_node_00100100110 : UniformFarTree := .leaf (farRanges far_node_00100100110_ranges)

private theorem far_node_00100100110_valid : far_node_00100100110.Valid rect_00100100110 := farRanges_valid rect_00100100110 far_node_00100100110_ranges (by decide +kernel) (by decide +kernel)

private def rect_00100100111 : RayRectangle := (rect_0010010011.half false true)

private def far_node_00100100111_ranges : Fin (2+4) → FarPower × FarPower := ![(power_68,power_70),(power_122,power_128),(power_111,power_117),(power_118,power_112),(power_84,power_120),(power_121,power_85)]

private def far_node_00100100111 : UniformFarTree := .leaf (farRanges far_node_00100100111_ranges)

private theorem far_node_00100100111_valid : far_node_00100100111.Valid rect_00100100111 := farRanges_valid rect_00100100111 far_node_00100100111_ranges (by decide +kernel) (by decide +kernel)

private def far_node_0010010011 : UniformFarTree := .split false far_node_00100100110 far_node_00100100111

private theorem far_node_0010010011_valid : far_node_0010010011.Valid rect_0010010011 := ⟨far_node_00100100110_valid, far_node_00100100111_valid⟩

private def far_node_001001001 : UniformFarTree := .split true far_node_0010010010 far_node_0010010011

private theorem far_node_001001001_valid : far_node_001001001.Valid rect_001001001 := ⟨far_node_0010010010_valid, far_node_0010010011_valid⟩

private def far_node_00100100 : UniformFarTree := .split false far_node_001001000 far_node_001001001

private theorem far_node_00100100_valid : far_node_00100100.Valid rect_00100100 := ⟨far_node_001001000_valid, far_node_001001001_valid⟩

private def rect_00100101 : RayRectangle := (rect_0010010.half true true)

private def rect_001001010 : RayRectangle := (rect_00100101.half false false)

private def rect_0010010100 : RayRectangle := (rect_001001010.half true false)

private def rect_00100101000 : RayRectangle := (rect_0010010100.half false false)

private def power_131 : FarPower := ⟨(7/32:ℚ), ⟨⟨(449584618043/5000000000000:ℚ), (224793675607/2500000000000:ℚ)⟩, ⟨7, 4, -3⟩, ⟨449584618043, 312500000000, -4⟩, ⟨224793675607, 156250000000, -4⟩⟩, by decide +kernel⟩

private def power_132 : FarPower := ⟨(31/32:ℚ), ⟨⟨(4754622812989/5000000000000:ℚ), (4754623416803/5000000000000:ℚ)⟩, ⟨31, 16, -1⟩, ⟨4754622812989, 2500000000000, -1⟩, ⟨4754623416803, 2500000000000, -1⟩⟩, by decide +kernel⟩

private def power_133 : FarPower := ⟨(33/32:ℚ), ⟨⟨(5249903841623/5000000000000:ℚ), (2099961795127/2000000000000:ℚ)⟩, ⟨33, 32, 0⟩, ⟨5249903841623, 5000000000000, 0⟩, ⟨2099961795127, 2000000000000, 0⟩⟩, by decide +kernel⟩

private def far_node_00100101000_ranges : Fin (2+4) → FarPower × FarPower := ![(power_18,power_1),(power_128,power_131),(power_104,power_115),(power_116,power_105),(power_126,power_132),(power_133,power_127)]

private def far_node_00100101000 : UniformFarTree := .leaf (farRanges far_node_00100101000_ranges)

private theorem far_node_00100101000_valid : far_node_00100101000.Valid rect_00100101000 := farRanges_valid rect_00100101000 far_node_00100101000_ranges (by decide +kernel) (by decide +kernel)

private def rect_00100101001 : RayRectangle := (rect_0010010100.half false true)

private def power_134 : FarPower := ⟨(61/64:ℚ), ⟨⟨(9267301240879/10000000000000:ℚ), (1853460604109/2000000000000:ℚ)⟩, ⟨61, 32, -1⟩, ⟨9267301240879, 5000000000000, -1⟩, ⟨1853460604109, 1000000000000, -1⟩⟩, by decide +kernel⟩

private def power_135 : FarPower := ⟨(67/64:ℚ), ⟨⟨(21506141721/20000000000:ℚ), (2688268207719/2500000000000:ℚ)⟩, ⟨67, 64, 0⟩, ⟨21506141721, 20000000000, 0⟩, ⟨2688268207719, 2500000000000, 0⟩⟩, by decide +kernel⟩

private def far_node_00100101001_ranges : Fin (2+4) → FarPower × FarPower := ![(power_1,power_42),(power_128,power_131),(power_111,power_117),(power_118,power_112),(power_123,power_134),(power_135,power_124)]

private def far_node_00100101001 : UniformFarTree := .leaf (farRanges far_node_00100101001_ranges)

private theorem far_node_00100101001_valid : far_node_00100101001.Valid rect_00100101001 := farRanges_valid rect_00100101001 far_node_00100101001_ranges (by decide +kernel) (by decide +kernel)

private def far_node_0010010100 : UniformFarTree := .split false far_node_00100101000 far_node_00100101001

private theorem far_node_0010010100_valid : far_node_0010010100.Valid rect_0010010100 := ⟨far_node_00100101000_valid, far_node_00100101001_valid⟩

private def rect_0010010101 : RayRectangle := (rect_001001010.half true true)

private def rect_00100101010 : RayRectangle := (rect_0010010101.half false false)

private def power_136 : FarPower := ⟨(97/64:ℚ), ⟨⟨(4832487341093/2500000000000:ℚ), (1932998151613/1000000000000:ℚ)⟩, ⟨97, 64, 0⟩, ⟨4832487341093, 2500000000000, 0⟩, ⟨1932998151613, 1000000000000, 0⟩⟩, by decide +kernel⟩

private def power_137 : FarPower := ⟨(31/64:ℚ), ⟨⟨(792436311981/2500000000000:ℚ), (1584877219441/5000000000000:ℚ)⟩, ⟨31, 16, -2⟩, ⟨792436311981, 625000000000, -2⟩, ⟨1584877219441, 1250000000000, -2⟩⟩, by decide +kernel⟩

private def power_138 : FarPower := ⟨(1:ℚ), ⟨⟨(1:ℚ), (1:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩, by decide +kernel⟩

private def far_node_00100101010_ranges : Fin (2+4) → FarPower × FarPower := ![(power_18,power_1),(power_131,power_18),(power_113,power_136),(power_137,power_114),(power_134,power_138),(power_138,power_135)]

private def far_node_00100101010 : UniformFarTree := .leaf (farRanges far_node_00100101010_ranges)

private theorem far_node_00100101010_valid : far_node_00100101010.Valid rect_00100101010 := farRanges_valid rect_00100101010 far_node_00100101010_ranges (by decide +kernel) (by decide +kernel)

private def rect_00100101011 : RayRectangle := (rect_0010010101.half false true)

private def power_139 : FarPower := ⟨(49/32:ℚ), ⟨⟨(785869910373/400000000000:ℚ), (19646781244047/10000000000000:ℚ)⟩, ⟨49, 32, 0⟩, ⟨785869910373, 400000000000, 0⟩, ⟨19646781244047, 10000000000000, 0⟩⟩, by decide +kernel⟩

private def power_140 : FarPower := ⟨(15/32:ℚ), ⟨⟨(1504609433547/5000000000000:ℚ), (3009227987279/10000000000000:ℚ)⟩, ⟨15, 8, -2⟩, ⟨1504609433547, 1250000000000, -2⟩, ⟨3009227987279, 2500000000000, -2⟩⟩, by decide +kernel⟩

private def power_141 : FarPower := ⟨(63/64:ℚ), ⟨⟨(152398181347/156250000000:ℚ), (1219185527577/1250000000000:ℚ)⟩, ⟨63, 32, -1⟩, ⟨152398181347, 78125000000, -1⟩, ⟨1219185527577, 625000000000, -1⟩⟩, by decide +kernel⟩

private def power_142 : FarPower := ⟨(65/64:ℚ), ⟨⟨(10248779327431/10000000000000:ℚ), (1024877996303/1000000000000:ℚ)⟩, ⟨65, 64, 0⟩, ⟨10248779327431, 10000000000000, 0⟩, ⟨1024877996303, 1000000000000, 0⟩⟩, by decide +kernel⟩

private def far_node_00100101011_ranges : Fin (2+4) → FarPower × FarPower := ![(power_1,power_42),(power_131,power_18),(power_115,power_139),(power_140,power_116),(power_129,power_141),(power_142,power_130)]

private def far_node_00100101011 : UniformFarTree := .leaf (farRanges far_node_00100101011_ranges)

private theorem far_node_00100101011_valid : far_node_00100101011.Valid rect_00100101011 := farRanges_valid rect_00100101011 far_node_00100101011_ranges (by decide +kernel) (by decide +kernel)

private def far_node_0010010101 : UniformFarTree := .split false far_node_00100101010 far_node_00100101011

private theorem far_node_0010010101_valid : far_node_0010010101.Valid rect_0010010101 := ⟨far_node_00100101010_valid, far_node_00100101011_valid⟩

private def far_node_001001010 : UniformFarTree := .split true far_node_0010010100 far_node_0010010101

private theorem far_node_001001010_valid : far_node_001001010.Valid rect_001001010 := ⟨far_node_0010010100_valid, far_node_0010010101_valid⟩

private def rect_001001011 : RayRectangle := (rect_00100101.half false true)

private def rect_0010010110 : RayRectangle := (rect_001001011.half true false)

private def rect_00100101100 : RayRectangle := (rect_0010010110.half false false)

private def far_node_00100101100_ranges : Fin (2+4) → FarPower × FarPower := ![(power_42,power_68),(power_128,power_131),(power_113,power_136),(power_137,power_114),(power_120,power_129),(power_130,power_121)]

private def far_node_00100101100 : UniformFarTree := .leaf (farRanges far_node_00100101100_ranges)

private theorem far_node_00100101100_valid : far_node_00100101100.Valid rect_00100101100 := farRanges_valid rect_00100101100 far_node_00100101100_ranges (by decide +kernel) (by decide +kernel)

private def rect_00100101101 : RayRectangle := (rect_0010010110.half false true)

private def far_node_00100101101_ranges : Fin (2+4) → FarPower × FarPower := ![(power_68,power_70),(power_128,power_131),(power_115,power_139),(power_140,power_116),(power_98,power_126),(power_127,power_99)]

private def far_node_00100101101 : UniformFarTree := .leaf (farRanges far_node_00100101101_ranges)

private theorem far_node_00100101101_valid : far_node_00100101101.Valid rect_00100101101 := farRanges_valid rect_00100101101 far_node_00100101101_ranges (by decide +kernel) (by decide +kernel)

private def far_node_0010010110 : UniformFarTree := .split false far_node_00100101100 far_node_00100101101

private theorem far_node_0010010110_valid : far_node_0010010110.Valid rect_0010010110 := ⟨far_node_00100101100_valid, far_node_00100101101_valid⟩

private def rect_0010010111 : RayRectangle := (rect_001001011.half true true)

private def power_143 : FarPower := ⟨(25/16:ℚ), ⟨⟨(20286026498039/10000000000000:ℚ), (10143031355821/5000000000000:ℚ)⟩, ⟨25, 16, 0⟩, ⟨20286026498039, 20000000000000, 1⟩, ⟨10143031355821, 10000000000000, 1⟩⟩, by decide +kernel⟩

private def power_144 : FarPower := ⟨(7/16:ℚ), ⟨⟨(269751051157/1000000000000:ℚ), (674379857871/2500000000000:ℚ)⟩, ⟨7, 4, -2⟩, ⟨269751051157, 250000000000, -2⟩, ⟨674379857871, 625000000000, -2⟩⟩, by decide +kernel⟩

private def far_node_0010010111_ranges : Fin (2+4) → FarPower × FarPower := ![(power_42,power_70),(power_131,power_18),(power_117,power_143),(power_144,power_118),(power_123,power_132),(power_133,power_124)]

private def far_node_0010010111 : UniformFarTree := .leaf (farRanges far_node_0010010111_ranges)

private theorem far_node_0010010111_valid : far_node_0010010111.Valid rect_0010010111 := farRanges_valid rect_0010010111 far_node_0010010111_ranges (by decide +kernel) (by decide +kernel)

private def far_node_001001011 : UniformFarTree := .split true far_node_0010010110 far_node_0010010111

private theorem far_node_001001011_valid : far_node_001001011.Valid rect_001001011 := ⟨far_node_0010010110_valid, far_node_0010010111_valid⟩

private def far_node_00100101 : UniformFarTree := .split false far_node_001001010 far_node_001001011

private theorem far_node_00100101_valid : far_node_00100101.Valid rect_00100101 := ⟨far_node_001001010_valid, far_node_001001011_valid⟩

private def far_node_0010010 : UniformFarTree := .split true far_node_00100100 far_node_00100101

private theorem far_node_0010010_valid : far_node_0010010.Valid rect_0010010 := ⟨far_node_00100100_valid, far_node_00100101_valid⟩

private def rect_0010011 : RayRectangle := (rect_001001.half false true)

private def rect_00100110 : RayRectangle := (rect_0010011.half true false)

private def rect_001001100 : RayRectangle := (rect_00100110.half false false)

private def rect_0010011000 : RayRectangle := (rect_001001100.half true false)

private def rect_00100110000 : RayRectangle := (rect_0010011000.half false false)

private def far_node_00100110000_ranges : Fin (2+4) → FarPower × FarPower := ![(power_70,power_107),(power_95,power_122),(power_104,power_115),(power_116,power_105),(power_51,power_84),(power_85,power_52)]

private def far_node_00100110000 : UniformFarTree := .leaf (farRanges far_node_00100110000_ranges)

private theorem far_node_00100110000_valid : far_node_00100110000.Valid rect_00100110000 := farRanges_valid rect_00100110000 far_node_00100110000_ranges (by decide +kernel) (by decide +kernel)

private def rect_00100110001 : RayRectangle := (rect_0010011000.half false true)

private def far_node_00100110001_ranges : Fin (2+4) → FarPower × FarPower := ![(power_107,power_108),(power_95,power_122),(power_111,power_117),(power_118,power_112),(power_24,power_81),(power_82,power_25)]

private def far_node_00100110001 : UniformFarTree := .leaf (farRanges far_node_00100110001_ranges)

private theorem far_node_00100110001_valid : far_node_00100110001.Valid rect_00100110001 := farRanges_valid rect_00100110001 far_node_00100110001_ranges (by decide +kernel) (by decide +kernel)

private def far_node_0010011000 : UniformFarTree := .split false far_node_00100110000 far_node_00100110001

private theorem far_node_0010011000_valid : far_node_0010011000.Valid rect_0010011000 := ⟨far_node_00100110000_valid, far_node_00100110001_valid⟩

private def rect_0010011001 : RayRectangle := (rect_001001100.half true true)

private def rect_00100110010 : RayRectangle := (rect_0010011001.half false false)

private def far_node_00100110010_ranges : Fin (2+4) → FarPower × FarPower := ![(power_70,power_107),(power_122,power_128),(power_113,power_136),(power_137,power_114),(power_81,power_98),(power_99,power_82)]

private def far_node_00100110010 : UniformFarTree := .leaf (farRanges far_node_00100110010_ranges)

private theorem far_node_00100110010_valid : far_node_00100110010.Valid rect_00100110010 := farRanges_valid rect_00100110010 far_node_00100110010_ranges (by decide +kernel) (by decide +kernel)

private def rect_00100110011 : RayRectangle := (rect_0010011001.half false true)

private def far_node_00100110011_ranges : Fin (2+4) → FarPower × FarPower := ![(power_107,power_108),(power_122,power_128),(power_115,power_139),(power_140,power_116),(power_59,power_91),(power_92,power_60)]

private def far_node_00100110011 : UniformFarTree := .leaf (farRanges far_node_00100110011_ranges)

private theorem far_node_00100110011_valid : far_node_00100110011.Valid rect_00100110011 := farRanges_valid rect_00100110011 far_node_00100110011_ranges (by decide +kernel) (by decide +kernel)

private def far_node_0010011001 : UniformFarTree := .split false far_node_00100110010 far_node_00100110011

private theorem far_node_0010011001_valid : far_node_0010011001.Valid rect_0010011001 := ⟨far_node_00100110010_valid, far_node_00100110011_valid⟩

private def far_node_001001100 : UniformFarTree := .split true far_node_0010011000 far_node_0010011001

private theorem far_node_001001100_valid : far_node_001001100.Valid rect_001001100 := ⟨far_node_0010011000_valid, far_node_0010011001_valid⟩

private def rect_001001101 : RayRectangle := (rect_00100110.half false true)

private def rect_0010011010 : RayRectangle := (rect_001001101.half true false)

private def rect_00100110100 : RayRectangle := (rect_0010011010.half false false)

private def far_node_00100110100_ranges : Fin (2+4) → FarPower × FarPower := ![(power_108,power_109),(power_95,power_122),(power_113,power_136),(power_137,power_114),(power_30,power_59),(power_60,power_33)]

private def far_node_00100110100 : UniformFarTree := .leaf (farRanges far_node_00100110100_ranges)

private theorem far_node_00100110100_valid : far_node_00100110100.Valid rect_00100110100 := farRanges_valid rect_00100110100 far_node_00100110100_ranges (by decide +kernel) (by decide +kernel)

private def rect_00100110101 : RayRectangle := (rect_0010011010.half false true)

private def far_node_00100110101_ranges : Fin (2+4) → FarPower × FarPower := ![(power_109,power_110),(power_95,power_122),(power_115,power_139),(power_140,power_116),(power_34,power_51),(power_52,power_35)]

private def far_node_00100110101 : UniformFarTree := .leaf (farRanges far_node_00100110101_ranges)

private theorem far_node_00100110101_valid : far_node_00100110101.Valid rect_00100110101 := farRanges_valid rect_00100110101 far_node_00100110101_ranges (by decide +kernel) (by decide +kernel)

private def far_node_0010011010 : UniformFarTree := .split false far_node_00100110100 far_node_00100110101

private theorem far_node_0010011010_valid : far_node_0010011010.Valid rect_0010011010 := ⟨far_node_00100110100_valid, far_node_00100110101_valid⟩

private def rect_0010011011 : RayRectangle := (rect_001001101.half true true)

private def far_node_0010011011_ranges : Fin (2+4) → FarPower × FarPower := ![(power_108,power_110),(power_122,power_128),(power_117,power_143),(power_144,power_118),(power_24,power_84),(power_85,power_25)]

private def far_node_0010011011 : UniformFarTree := .leaf (farRanges far_node_0010011011_ranges)

private theorem far_node_0010011011_valid : far_node_0010011011.Valid rect_0010011011 := farRanges_valid rect_0010011011 far_node_0010011011_ranges (by decide +kernel) (by decide +kernel)

private def far_node_001001101 : UniformFarTree := .split true far_node_0010011010 far_node_0010011011

private theorem far_node_001001101_valid : far_node_001001101.Valid rect_001001101 := ⟨far_node_0010011010_valid, far_node_0010011011_valid⟩

private def far_node_00100110 : UniformFarTree := .split false far_node_001001100 far_node_001001101

private theorem far_node_00100110_valid : far_node_00100110.Valid rect_00100110 := ⟨far_node_001001100_valid, far_node_001001101_valid⟩

private def rect_00100111 : RayRectangle := (rect_0010011.half true true)

private def rect_001001110 : RayRectangle := (rect_00100111.half false false)

private def rect_0010011100 : RayRectangle := (rect_001001110.half true false)

private def far_node_0010011100_ranges : Fin (2+4) → FarPower × FarPower := ![(power_70,power_108),(power_128,power_131),(power_117,power_143),(power_144,power_118),(power_84,power_123),(power_124,power_85)]

private def far_node_0010011100 : UniformFarTree := .leaf (farRanges far_node_0010011100_ranges)

private theorem far_node_0010011100_valid : far_node_0010011100.Valid rect_0010011100 := farRanges_valid rect_0010011100 far_node_0010011100_ranges (by decide +kernel) (by decide +kernel)

private def rect_0010011101 : RayRectangle := (rect_001001110.half true true)

private def power_145 : FarPower := ⟨(51/32:ℚ), ⟨⟨(10466414282049/5000000000000:ℚ), (20932867590443/10000000000000:ℚ)⟩, ⟨51, 32, 0⟩, ⟨10466414282049, 10000000000000, 1⟩, ⟨20932867590443, 20000000000000, 1⟩⟩, by decide +kernel⟩

private def power_146 : FarPower := ⟨(13/32:ℚ), ⟨⟨(599641372977/2500000000000:ℚ), (2398574134309/10000000000000:ℚ)⟩, ⟨13, 8, -2⟩, ⟨599641372977, 312500000000, -3⟩, ⟨2398574134309, 1250000000000, -3⟩⟩, by decide +kernel⟩

private def far_node_0010011101_ranges : Fin (2+4) → FarPower × FarPower := ![(power_70,power_108),(power_131,power_18),(power_139,power_145),(power_146,power_140),(power_98,power_129),(power_130,power_99)]

private def far_node_0010011101 : UniformFarTree := .leaf (farRanges far_node_0010011101_ranges)

private theorem far_node_0010011101_valid : far_node_0010011101.Valid rect_0010011101 := farRanges_valid rect_0010011101 far_node_0010011101_ranges (by decide +kernel) (by decide +kernel)

private def far_node_001001110 : UniformFarTree := .split true far_node_0010011100 far_node_0010011101

private theorem far_node_001001110_valid : far_node_001001110.Valid rect_001001110 := ⟨far_node_0010011100_valid, far_node_0010011101_valid⟩

private def rect_001001111 : RayRectangle := (rect_00100111.half false true)

private def rect_0010011110 : RayRectangle := (rect_001001111.half true false)

private def far_node_0010011110_ranges : Fin (2+4) → FarPower × FarPower := ![(power_108,power_110),(power_128,power_131),(power_139,power_145),(power_146,power_140),(power_59,power_98),(power_99,power_60)]

private def far_node_0010011110 : UniformFarTree := .leaf (farRanges far_node_0010011110_ranges)

private theorem far_node_0010011110_valid : far_node_0010011110.Valid rect_0010011110 := farRanges_valid rect_0010011110 far_node_0010011110_ranges (by decide +kernel) (by decide +kernel)

private def rect_0010011111 : RayRectangle := (rect_001001111.half true true)

private def power_147 : FarPower := ⟨(13/8:ℚ), ⟨⟨(2158709237189/1000000000000:ℚ), (10793567147371/5000000000000:ℚ)⟩, ⟨13, 8, 0⟩, ⟨2158709237189, 2000000000000, 1⟩, ⟨10793567147371, 10000000000000, 1⟩⟩, by decide +kernel⟩

private def far_node_0010011111_ranges : Fin (2+4) → FarPower × FarPower := ![(power_108,power_110),(power_131,power_18),(power_143,power_147),(power_110,power_144),(power_84,power_123),(power_124,power_85)]

private def far_node_0010011111 : UniformFarTree := .leaf (farRanges far_node_0010011111_ranges)

private theorem far_node_0010011111_valid : far_node_0010011111.Valid rect_0010011111 := farRanges_valid rect_0010011111 far_node_0010011111_ranges (by decide +kernel) (by decide +kernel)

private def far_node_001001111 : UniformFarTree := .split true far_node_0010011110 far_node_0010011111

private theorem far_node_001001111_valid : far_node_001001111.Valid rect_001001111 := ⟨far_node_0010011110_valid, far_node_0010011111_valid⟩

private def far_node_00100111 : UniformFarTree := .split false far_node_001001110 far_node_001001111

private theorem far_node_00100111_valid : far_node_00100111.Valid rect_00100111 := ⟨far_node_001001110_valid, far_node_001001111_valid⟩

private def far_node_0010011 : UniformFarTree := .split true far_node_00100110 far_node_00100111

private theorem far_node_0010011_valid : far_node_0010011.Valid rect_0010011 := ⟨far_node_00100110_valid, far_node_00100111_valid⟩

private def far_node_001001 : UniformFarTree := .split false far_node_0010010 far_node_0010011

private theorem far_node_001001_valid : far_node_001001.Valid rect_001001 := ⟨far_node_0010010_valid, far_node_0010011_valid⟩

private def far_node_00100 : UniformFarTree := .split true far_node_001000 far_node_001001

private theorem far_node_00100_valid : far_node_00100.Valid rect_00100 := ⟨far_node_001000_valid, far_node_001001_valid⟩

private def rect_00101 : RayRectangle := (rect_0010.half false true)

private def rect_001010 : RayRectangle := (rect_00101.half true false)

private def rect_0010100 : RayRectangle := (rect_001010.half false false)

private def rect_00101000 : RayRectangle := (rect_0010100.half true false)

private def rect_001010000 : RayRectangle := (rect_00101000.half false false)

private def rect_0010100000 : RayRectangle := (rect_001010000.half true false)

private def rect_00101000000 : RayRectangle := (rect_0010100000.half false false)

private def power_148 : FarPower := ⟨(25/64:ℚ), ⟨⟨(2254002283141/10000000000000:ℚ), (1127005379137/5000000000000:ℚ)⟩, ⟨25, 16, -2⟩, ⟨2254002283141, 1250000000000, -3⟩, ⟨1127005379137, 625000000000, -3⟩⟩, by decide +kernel⟩

private def far_node_00101000000_ranges : Fin (2+4) → FarPower × FarPower := ![(power_110,power_148),(power_41,power_19),(power_75,power_102),(power_103,power_76),(power_97,power_66),(power_65,power_96)]

private def far_node_00101000000 : UniformFarTree := .leaf (farRanges far_node_00101000000_ranges)

private theorem far_node_00101000000_valid : far_node_00101000000.Valid rect_00101000000 := farRanges_valid rect_00101000000 far_node_00101000000_ranges (by decide +kernel) (by decide +kernel)

private def rect_00101000001 : RayRectangle := (rect_0010100000.half false true)

private def far_node_00101000001_ranges : Fin (2+4) → FarPower × FarPower := ![(power_148,power_146),(power_41,power_19),(power_96,power_104),(power_105,power_97),(power_101,power_74),(power_73,power_100)]

private def far_node_00101000001 : UniformFarTree := .leaf (farRanges far_node_00101000001_ranges)

private theorem far_node_00101000001_valid : far_node_00101000001.Valid rect_00101000001 := farRanges_valid rect_00101000001 far_node_00101000001_ranges (by decide +kernel) (by decide +kernel)

private def far_node_0010100000 : UniformFarTree := .split false far_node_00101000000 far_node_00101000001

private theorem far_node_0010100000_valid : far_node_0010100000.Valid rect_0010100000 := ⟨far_node_00101000000_valid, far_node_00101000001_valid⟩

private def rect_0010100001 : RayRectangle := (rect_001010000.half true true)

private def rect_00101000010 : RayRectangle := (rect_0010100001.half false false)

private def far_node_00101000010_ranges : Fin (2+4) → FarPower × FarPower := ![(power_110,power_148),(power_19,power_56),(power_100,power_111),(power_112,power_101),(power_74,power_46),(power_45,power_73)]

private def far_node_00101000010 : UniformFarTree := .leaf (farRanges far_node_00101000010_ranges)

private theorem far_node_00101000010_valid : far_node_00101000010.Valid rect_00101000010 := farRanges_valid rect_00101000010 far_node_00101000010_ranges (by decide +kernel) (by decide +kernel)

private def rect_00101000011 : RayRectangle := (rect_0010100001.half false true)

private def far_node_00101000011_ranges : Fin (2+4) → FarPower × FarPower := ![(power_148,power_146),(power_19,power_56),(power_102,power_113),(power_114,power_103),(power_76,power_62),(power_61,power_75)]

private def far_node_00101000011 : UniformFarTree := .leaf (farRanges far_node_00101000011_ranges)

private theorem far_node_00101000011_valid : far_node_00101000011.Valid rect_00101000011 := farRanges_valid rect_00101000011 far_node_00101000011_ranges (by decide +kernel) (by decide +kernel)

private def far_node_0010100001 : UniformFarTree := .split false far_node_00101000010 far_node_00101000011

private theorem far_node_0010100001_valid : far_node_0010100001.Valid rect_0010100001 := ⟨far_node_00101000010_valid, far_node_00101000011_valid⟩

private def far_node_001010000 : UniformFarTree := .split true far_node_0010100000 far_node_0010100001

private theorem far_node_001010000_valid : far_node_001010000.Valid rect_001010000 := ⟨far_node_0010100000_valid, far_node_0010100001_valid⟩

private def rect_001010001 : RayRectangle := (rect_00101000.half false true)

private def rect_0010100010 : RayRectangle := (rect_001010001.half true false)

private def rect_00101000100 : RayRectangle := (rect_0010100010.half false false)

private def power_149 : FarPower := ⟨(27/64:ℚ), ⟨⟨(1273209308607/5000000000000:ℚ), (127321370397/500000000000:ℚ)⟩, ⟨27, 16, -2⟩, ⟨1273209308607, 1250000000000, -2⟩, ⟨127321370397, 125000000000, -2⟩⟩, by decide +kernel⟩

private def far_node_00101000100_ranges : Fin (2+4) → FarPower × FarPower := ![(power_146,power_149),(power_41,power_19),(power_100,power_111),(power_112,power_101),(power_103,power_76),(power_75,power_102)]

private def far_node_00101000100 : UniformFarTree := .leaf (farRanges far_node_00101000100_ranges)

private theorem far_node_00101000100_valid : far_node_00101000100.Valid rect_00101000100 := farRanges_valid rect_00101000100 far_node_00101000100_ranges (by decide +kernel) (by decide +kernel)

private def rect_00101000101 : RayRectangle := (rect_0010100010.half false true)

private def far_node_00101000101_ranges : Fin (2+4) → FarPower × FarPower := ![(power_149,power_144),(power_41,power_19),(power_102,power_113),(power_114,power_103),(power_105,power_97),(power_96,power_104)]

private def far_node_00101000101 : UniformFarTree := .leaf (farRanges far_node_00101000101_ranges)

private theorem far_node_00101000101_valid : far_node_00101000101.Valid rect_00101000101 := farRanges_valid rect_00101000101 far_node_00101000101_ranges (by decide +kernel) (by decide +kernel)

private def far_node_0010100010 : UniformFarTree := .split false far_node_00101000100 far_node_00101000101

private theorem far_node_0010100010_valid : far_node_0010100010.Valid rect_0010100010 := ⟨far_node_00101000100_valid, far_node_00101000101_valid⟩

private def rect_0010100011 : RayRectangle := (rect_001010001.half true true)

private def far_node_0010100011_ranges : Fin (2+4) → FarPower × FarPower := ![(power_146,power_144),(power_19,power_56),(power_104,power_117),(power_118,power_105),(power_101,power_66),(power_65,power_100)]

private def far_node_0010100011 : UniformFarTree := .leaf (farRanges far_node_0010100011_ranges)

private theorem far_node_0010100011_valid : far_node_0010100011.Valid rect_0010100011 := farRanges_valid rect_0010100011 far_node_0010100011_ranges (by decide +kernel) (by decide +kernel)

private def far_node_001010001 : UniformFarTree := .split true far_node_0010100010 far_node_0010100011

private theorem far_node_001010001_valid : far_node_001010001.Valid rect_001010001 := ⟨far_node_0010100010_valid, far_node_0010100011_valid⟩

private def far_node_00101000 : UniformFarTree := .split false far_node_001010000 far_node_001010001

private theorem far_node_00101000_valid : far_node_00101000.Valid rect_00101000 := ⟨far_node_001010000_valid, far_node_001010001_valid⟩

private def rect_00101001 : RayRectangle := (rect_0010100.half true true)

private def rect_001010010 : RayRectangle := (rect_00101001.half false false)

private def rect_0010100100 : RayRectangle := (rect_001010010.half true false)

private def rect_00101001000 : RayRectangle := (rect_0010100100.half false false)

private def far_node_00101001000_ranges : Fin (2+4) → FarPower × FarPower := ![(power_110,power_148),(power_56,power_83),(power_104,power_115),(power_116,power_105),(power_62,power_6),(power_5,power_61)]

private def far_node_00101001000 : UniformFarTree := .leaf (farRanges far_node_00101001000_ranges)

private theorem far_node_00101001000_valid : far_node_00101001000.Valid rect_00101001000 := farRanges_valid rect_00101001000 far_node_00101001000_ranges (by decide +kernel) (by decide +kernel)

private def rect_00101001001 : RayRectangle := (rect_0010100100.half false true)

private def far_node_00101001001_ranges : Fin (2+4) → FarPower × FarPower := ![(power_148,power_146),(power_56,power_83),(power_111,power_117),(power_118,power_112),(power_66,power_37),(power_36,power_65)]

private def far_node_00101001001 : UniformFarTree := .leaf (farRanges far_node_00101001001_ranges)

private theorem far_node_00101001001_valid : far_node_00101001001.Valid rect_00101001001 := farRanges_valid rect_00101001001 far_node_00101001001_ranges (by decide +kernel) (by decide +kernel)

private def far_node_0010100100 : UniformFarTree := .split false far_node_00101001000 far_node_00101001001

private theorem far_node_0010100100_valid : far_node_0010100100.Valid rect_0010100100 := ⟨far_node_00101001000_valid, far_node_00101001001_valid⟩

private def rect_0010100101 : RayRectangle := (rect_001010010.half true true)

private def far_node_0010100101_ranges : Fin (2+4) → FarPower × FarPower := ![(power_110,power_146),(power_83,power_95),(power_113,power_139),(power_140,power_114),(power_46,power_34),(power_35,power_45)]

private def far_node_0010100101 : UniformFarTree := .leaf (farRanges far_node_0010100101_ranges)

private theorem far_node_0010100101_valid : far_node_0010100101.Valid rect_0010100101 := farRanges_valid rect_0010100101 far_node_0010100101_ranges (by decide +kernel) (by decide +kernel)

private def far_node_001010010 : UniformFarTree := .split true far_node_0010100100 far_node_0010100101

private theorem far_node_001010010_valid : far_node_001010010.Valid rect_001010010 := ⟨far_node_0010100100_valid, far_node_0010100101_valid⟩

private def rect_001010011 : RayRectangle := (rect_00101001.half false true)

private def rect_0010100110 : RayRectangle := (rect_001010011.half true false)

private def far_node_0010100110_ranges : Fin (2+4) → FarPower × FarPower := ![(power_146,power_144),(power_56,power_83),(power_113,power_139),(power_140,power_114),(power_76,power_46),(power_45,power_75)]

private def far_node_0010100110 : UniformFarTree := .leaf (farRanges far_node_0010100110_ranges)

private theorem far_node_0010100110_valid : far_node_0010100110.Valid rect_0010100110 := farRanges_valid rect_0010100110 far_node_0010100110_ranges (by decide +kernel) (by decide +kernel)

private def rect_0010100111 : RayRectangle := (rect_001010011.half true true)

private def far_node_0010100111_ranges : Fin (2+4) → FarPower × FarPower := ![(power_146,power_144),(power_83,power_95),(power_117,power_143),(power_144,power_118),(power_66,power_6),(power_5,power_65)]

private def far_node_0010100111 : UniformFarTree := .leaf (farRanges far_node_0010100111_ranges)

private theorem far_node_0010100111_valid : far_node_0010100111.Valid rect_0010100111 := farRanges_valid rect_0010100111 far_node_0010100111_ranges (by decide +kernel) (by decide +kernel)

private def far_node_001010011 : UniformFarTree := .split true far_node_0010100110 far_node_0010100111

private theorem far_node_001010011_valid : far_node_001010011.Valid rect_001010011 := ⟨far_node_0010100110_valid, far_node_0010100111_valid⟩

private def far_node_00101001 : UniformFarTree := .split false far_node_001010010 far_node_001010011

private theorem far_node_00101001_valid : far_node_00101001.Valid rect_00101001 := ⟨far_node_001010010_valid, far_node_001010011_valid⟩

private def far_node_0010100 : UniformFarTree := .split true far_node_00101000 far_node_00101001

private theorem far_node_0010100_valid : far_node_0010100.Valid rect_0010100 := ⟨far_node_00101000_valid, far_node_00101001_valid⟩

private def rect_0010101 : RayRectangle := (rect_001010.half false true)

private def rect_00101010 : RayRectangle := (rect_0010101.half true false)

private def rect_001010100 : RayRectangle := (rect_00101010.half false false)

private def rect_0010101000 : RayRectangle := (rect_001010100.half true false)

private def far_node_0010101000_ranges : Fin (2+4) → FarPower × FarPower := ![(power_144,power_140),(power_41,power_19),(power_104,power_117),(power_118,power_105),(power_114,power_101),(power_100,power_113)]

private def far_node_0010101000 : UniformFarTree := .leaf (farRanges far_node_0010101000_ranges)

private theorem far_node_0010101000_valid : far_node_0010101000.Valid rect_0010101000 := farRanges_valid rect_0010101000 far_node_0010101000_ranges (by decide +kernel) (by decide +kernel)

private def rect_0010101001 : RayRectangle := (rect_001010100.half true true)

private def far_node_0010101001_ranges : Fin (2+4) → FarPower × FarPower := ![(power_144,power_140),(power_19,power_56),(power_113,power_139),(power_140,power_114),(power_105,power_76),(power_75,power_104)]

private def far_node_0010101001 : UniformFarTree := .leaf (farRanges far_node_0010101001_ranges)

private theorem far_node_0010101001_valid : far_node_0010101001.Valid rect_0010101001 := farRanges_valid rect_0010101001 far_node_0010101001_ranges (by decide +kernel) (by decide +kernel)

private def far_node_001010100 : UniformFarTree := .split true far_node_0010101000 far_node_0010101001

private theorem far_node_001010100_valid : far_node_001010100.Valid rect_001010100 := ⟨far_node_0010101000_valid, far_node_0010101001_valid⟩

private def rect_001010101 : RayRectangle := (rect_00101010.half false true)

private def rect_0010101010 : RayRectangle := (rect_001010101.half true false)

private def far_node_0010101010_ranges : Fin (2+4) → FarPower × FarPower := ![(power_140,power_118),(power_41,power_19),(power_113,power_139),(power_140,power_114),(power_118,power_105),(power_104,power_117)]

private def far_node_0010101010 : UniformFarTree := .leaf (farRanges far_node_0010101010_ranges)

private theorem far_node_0010101010_valid : far_node_0010101010.Valid rect_0010101010 := farRanges_valid rect_0010101010 far_node_0010101010_ranges (by decide +kernel) (by decide +kernel)

private def rect_0010101011 : RayRectangle := (rect_001010101.half true true)

private def far_node_0010101011_ranges : Fin (2+4) → FarPower × FarPower := ![(power_140,power_118),(power_19,power_56),(power_117,power_143),(power_144,power_118),(power_114,power_101),(power_100,power_113)]

private def far_node_0010101011 : UniformFarTree := .leaf (farRanges far_node_0010101011_ranges)

private theorem far_node_0010101011_valid : far_node_0010101011.Valid rect_0010101011 := farRanges_valid rect_0010101011 far_node_0010101011_ranges (by decide +kernel) (by decide +kernel)

private def far_node_001010101 : UniformFarTree := .split true far_node_0010101010 far_node_0010101011

private theorem far_node_001010101_valid : far_node_001010101.Valid rect_001010101 := ⟨far_node_0010101010_valid, far_node_0010101011_valid⟩

private def far_node_00101010 : UniformFarTree := .split false far_node_001010100 far_node_001010101

private theorem far_node_00101010_valid : far_node_00101010.Valid rect_00101010 := ⟨far_node_001010100_valid, far_node_001010101_valid⟩

private def rect_00101011 : RayRectangle := (rect_0010101.half true true)

private def rect_001010110 : RayRectangle := (rect_00101011.half false false)

private def rect_0010101100 : RayRectangle := (rect_001010110.half true false)

private def far_node_0010101100_ranges : Fin (2+4) → FarPower × FarPower := ![(power_144,power_140),(power_56,power_83),(power_117,power_143),(power_144,power_118),(power_101,power_66),(power_65,power_100)]

private def far_node_0010101100 : UniformFarTree := .leaf (farRanges far_node_0010101100_ranges)

private theorem far_node_0010101100_valid : far_node_0010101100.Valid rect_0010101100 := farRanges_valid rect_0010101100 far_node_0010101100_ranges (by decide +kernel) (by decide +kernel)

private def rect_0010101101 : RayRectangle := (rect_001010110.half true true)

private def far_node_0010101101_ranges : Fin (2+4) → FarPower × FarPower := ![(power_144,power_140),(power_83,power_95),(power_139,power_145),(power_146,power_140),(power_76,power_46),(power_45,power_75)]

private def far_node_0010101101 : UniformFarTree := .leaf (farRanges far_node_0010101101_ranges)

private theorem far_node_0010101101_valid : far_node_0010101101.Valid rect_0010101101 := farRanges_valid rect_0010101101 far_node_0010101101_ranges (by decide +kernel) (by decide +kernel)

private def far_node_001010110 : UniformFarTree := .split true far_node_0010101100 far_node_0010101101

private theorem far_node_001010110_valid : far_node_001010110.Valid rect_001010110 := ⟨far_node_0010101100_valid, far_node_0010101101_valid⟩

private def rect_001010111 : RayRectangle := (rect_00101011.half false true)

private def rect_0010101110 : RayRectangle := (rect_001010111.half true false)

private def far_node_0010101110_ranges : Fin (2+4) → FarPower × FarPower := ![(power_140,power_118),(power_56,power_83),(power_139,power_145),(power_146,power_140),(power_105,power_76),(power_75,power_104)]

private def far_node_0010101110 : UniformFarTree := .leaf (farRanges far_node_0010101110_ranges)

private theorem far_node_0010101110_valid : far_node_0010101110.Valid rect_0010101110 := farRanges_valid rect_0010101110 far_node_0010101110_ranges (by decide +kernel) (by decide +kernel)

private def rect_0010101111 : RayRectangle := (rect_001010111.half true true)

private def far_node_0010101111_ranges : Fin (2+4) → FarPower × FarPower := ![(power_140,power_118),(power_83,power_95),(power_143,power_147),(power_110,power_144),(power_101,power_66),(power_65,power_100)]

private def far_node_0010101111 : UniformFarTree := .leaf (farRanges far_node_0010101111_ranges)

private theorem far_node_0010101111_valid : far_node_0010101111.Valid rect_0010101111 := farRanges_valid rect_0010101111 far_node_0010101111_ranges (by decide +kernel) (by decide +kernel)

private def far_node_001010111 : UniformFarTree := .split true far_node_0010101110 far_node_0010101111

private theorem far_node_001010111_valid : far_node_001010111.Valid rect_001010111 := ⟨far_node_0010101110_valid, far_node_0010101111_valid⟩

private def far_node_00101011 : UniformFarTree := .split false far_node_001010110 far_node_001010111

private theorem far_node_00101011_valid : far_node_00101011.Valid rect_00101011 := ⟨far_node_001010110_valid, far_node_001010111_valid⟩

private def far_node_0010101 : UniformFarTree := .split true far_node_00101010 far_node_00101011

private theorem far_node_0010101_valid : far_node_0010101.Valid rect_0010101 := ⟨far_node_00101010_valid, far_node_00101011_valid⟩

private def far_node_001010 : UniformFarTree := .split false far_node_0010100 far_node_0010101

private theorem far_node_001010_valid : far_node_001010.Valid rect_001010 := ⟨far_node_0010100_valid, far_node_0010101_valid⟩

private def rect_001011 : RayRectangle := (rect_00101.half true true)

private def rect_0010110 : RayRectangle := (rect_001011.half false false)

private def rect_00101100 : RayRectangle := (rect_0010110.half true false)

private def rect_001011000 : RayRectangle := (rect_00101100.half false false)

private def rect_0010110000 : RayRectangle := (rect_001011000.half true false)

private def far_node_0010110000_ranges : Fin (2+4) → FarPower × FarPower := ![(power_110,power_146),(power_95,power_122),(power_117,power_143),(power_144,power_118),(power_6,power_24),(power_25,power_5)]

private def far_node_0010110000 : UniformFarTree := .leaf (farRanges far_node_0010110000_ranges)

private theorem far_node_0010110000_valid : far_node_0010110000.Valid rect_0010110000 := farRanges_valid rect_0010110000 far_node_0010110000_ranges (by decide +kernel) (by decide +kernel)

private def rect_0010110001 : RayRectangle := (rect_001011000.half true true)

private def far_node_0010110001_ranges : Fin (2+4) → FarPower × FarPower := ![(power_110,power_146),(power_122,power_128),(power_139,power_145),(power_146,power_140),(power_34,power_59),(power_60,power_35)]

private def far_node_0010110001 : UniformFarTree := .leaf (farRanges far_node_0010110001_ranges)

private theorem far_node_0010110001_valid : far_node_0010110001.Valid rect_0010110001 := farRanges_valid rect_0010110001 far_node_0010110001_ranges (by decide +kernel) (by decide +kernel)

private def far_node_001011000 : UniformFarTree := .split true far_node_0010110000 far_node_0010110001

private theorem far_node_001011000_valid : far_node_001011000.Valid rect_001011000 := ⟨far_node_0010110000_valid, far_node_0010110001_valid⟩

private def rect_001011001 : RayRectangle := (rect_00101100.half false true)

private def rect_0010110010 : RayRectangle := (rect_001011001.half true false)

private def far_node_0010110010_ranges : Fin (2+4) → FarPower × FarPower := ![(power_146,power_144),(power_95,power_122),(power_139,power_145),(power_146,power_140),(power_46,power_34),(power_35,power_45)]

private def far_node_0010110010 : UniformFarTree := .leaf (farRanges far_node_0010110010_ranges)

private theorem far_node_0010110010_valid : far_node_0010110010.Valid rect_0010110010 := farRanges_valid rect_0010110010 far_node_0010110010_ranges (by decide +kernel) (by decide +kernel)

private def rect_0010110011 : RayRectangle := (rect_001011001.half true true)

private def far_node_0010110011_ranges : Fin (2+4) → FarPower × FarPower := ![(power_146,power_144),(power_122,power_128),(power_143,power_147),(power_110,power_144),(power_6,power_24),(power_25,power_5)]

private def far_node_0010110011 : UniformFarTree := .leaf (farRanges far_node_0010110011_ranges)

private theorem far_node_0010110011_valid : far_node_0010110011.Valid rect_0010110011 := farRanges_valid rect_0010110011 far_node_0010110011_ranges (by decide +kernel) (by decide +kernel)

private def far_node_001011001 : UniformFarTree := .split true far_node_0010110010 far_node_0010110011

private theorem far_node_001011001_valid : far_node_001011001.Valid rect_001011001 := ⟨far_node_0010110010_valid, far_node_0010110011_valid⟩

private def far_node_00101100 : UniformFarTree := .split false far_node_001011000 far_node_001011001

private theorem far_node_00101100_valid : far_node_00101100.Valid rect_00101100 := ⟨far_node_001011000_valid, far_node_001011001_valid⟩

private def rect_00101101 : RayRectangle := (rect_0010110.half true true)

private def rect_001011010 : RayRectangle := (rect_00101101.half false false)

private def rect_0010110100 : RayRectangle := (rect_001011010.half true false)

private def far_node_0010110100_ranges : Fin (2+4) → FarPower × FarPower := ![(power_110,power_146),(power_128,power_131),(power_143,power_147),(power_110,power_144),(power_24,power_84),(power_85,power_25)]

private def far_node_0010110100 : UniformFarTree := .leaf (farRanges far_node_0010110100_ranges)

private theorem far_node_0010110100_valid : far_node_0010110100.Valid rect_0010110100 := farRanges_valid rect_0010110100 far_node_0010110100_ranges (by decide +kernel) (by decide +kernel)

private def rect_0010110101 : RayRectangle := (rect_001011010.half true true)

private def power_150 : FarPower := ⟨(53/32:ℚ), ⟨⟨(4449751604301/2000000000000:ℚ), (5562200731133/2500000000000:ℚ)⟩, ⟨53, 32, 0⟩, ⟨4449751604301, 4000000000000, 1⟩, ⟨5562200731133, 5000000000000, 1⟩⟩, by decide +kernel⟩

private def far_node_0010110101_ranges : Fin (2+4) → FarPower × FarPower := ![(power_110,power_146),(power_131,power_18),(power_145,power_150),(power_108,power_146),(power_59,power_98),(power_99,power_60)]

private def far_node_0010110101 : UniformFarTree := .leaf (farRanges far_node_0010110101_ranges)

private theorem far_node_0010110101_valid : far_node_0010110101.Valid rect_0010110101 := farRanges_valid rect_0010110101 far_node_0010110101_ranges (by decide +kernel) (by decide +kernel)

private def far_node_001011010 : UniformFarTree := .split true far_node_0010110100 far_node_0010110101

private theorem far_node_001011010_valid : far_node_001011010.Valid rect_001011010 := ⟨far_node_0010110100_valid, far_node_0010110101_valid⟩

private def rect_001011011 : RayRectangle := (rect_00101101.half false true)

private def power_151 : FarPower := ⟨(27/16:ℚ), ⟨⟨(2291776722147/1000000000000:ℚ), (286472689853/125000000000:ℚ)⟩, ⟨27, 16, 0⟩, ⟨2291776722147, 2000000000000, 1⟩, ⟨286472689853, 250000000000, 1⟩⟩, by decide +kernel⟩

private def far_node_001011011_ranges : Fin (2+4) → FarPower × FarPower := ![(power_146,power_144),(power_128,power_18),(power_145,power_151),(power_70,power_146),(power_34,power_84),(power_85,power_35)]

private def far_node_001011011 : UniformFarTree := .leaf (farRanges far_node_001011011_ranges)

private theorem far_node_001011011_valid : far_node_001011011.Valid rect_001011011 := farRanges_valid rect_001011011 far_node_001011011_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00101101 : UniformFarTree := .split false far_node_001011010 far_node_001011011

private theorem far_node_00101101_valid : far_node_00101101.Valid rect_00101101 := ⟨far_node_001011010_valid, far_node_001011011_valid⟩

private def far_node_0010110 : UniformFarTree := .split true far_node_00101100 far_node_00101101

private theorem far_node_0010110_valid : far_node_0010110.Valid rect_0010110 := ⟨far_node_00101100_valid, far_node_00101101_valid⟩

private def rect_0010111 : RayRectangle := (rect_001011.half false true)

private def rect_00101110 : RayRectangle := (rect_0010111.half true false)

private def rect_001011100 : RayRectangle := (rect_00101110.half false false)

private def far_node_001011100_ranges : Fin (2+4) → FarPower × FarPower := ![(power_144,power_140),(power_95,power_128),(power_143,power_150),(power_108,power_144),(power_66,power_34),(power_35,power_65)]

private def far_node_001011100 : UniformFarTree := .leaf (farRanges far_node_001011100_ranges)

private theorem far_node_001011100_valid : far_node_001011100.Valid rect_001011100 := farRanges_valid rect_001011100 far_node_001011100_ranges (by decide +kernel) (by decide +kernel)

private def rect_001011101 : RayRectangle := (rect_00101110.half false true)

private def far_node_001011101_ranges : Fin (2+4) → FarPower × FarPower := ![(power_140,power_118),(power_95,power_128),(power_145,power_151),(power_70,power_146),(power_76,power_6),(power_5,power_75)]

private def far_node_001011101 : UniformFarTree := .leaf (farRanges far_node_001011101_ranges)

private theorem far_node_001011101_valid : far_node_001011101.Valid rect_001011101 := farRanges_valid rect_001011101 far_node_001011101_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00101110 : UniformFarTree := .split false far_node_001011100 far_node_001011101

private theorem far_node_00101110_valid : far_node_00101110.Valid rect_00101110 := ⟨far_node_001011100_valid, far_node_001011101_valid⟩

private def rect_00101111 : RayRectangle := (rect_0010111.half true true)

private def rect_001011110 : RayRectangle := (rect_00101111.half false false)

private def power_152 : FarPower := ⟨(55/32:ℚ), ⟨⟨(23594063216407/10000000000000:ℚ), (5898528582597/2500000000000:ℚ)⟩, ⟨55, 32, 0⟩, ⟨23594063216407, 20000000000000, 1⟩, ⟨5898528582597, 5000000000000, 1⟩⟩, by decide +kernel⟩

private def far_node_001011110_ranges : Fin (2+4) → FarPower × FarPower := ![(power_144,power_140),(power_128,power_18),(power_147,power_152),(power_42,power_110),(power_6,power_59),(power_60,power_5)]

private def far_node_001011110 : UniformFarTree := .leaf (farRanges far_node_001011110_ranges)

private theorem far_node_001011110_valid : far_node_001011110.Valid rect_001011110 := farRanges_valid rect_001011110 far_node_001011110_ranges (by decide +kernel) (by decide +kernel)

private def rect_001011111 : RayRectangle := (rect_00101111.half false true)

private def power_153 : FarPower := ⟨(7/4:ℚ), ⟨⟨(3034698839901/1250000000000:ℚ), (6069411265941/2500000000000:ℚ)⟩, ⟨7, 4, 0⟩, ⟨3034698839901, 2500000000000, 1⟩, ⟨6069411265941, 5000000000000, 1⟩⟩, by decide +kernel⟩

private def far_node_001011111_ranges : Fin (2+4) → FarPower × FarPower := ![(power_140,power_118),(power_128,power_18),(power_150,power_153),(power_18,power_108),(power_46,power_24),(power_25,power_45)]

private def far_node_001011111 : UniformFarTree := .leaf (farRanges far_node_001011111_ranges)

private theorem far_node_001011111_valid : far_node_001011111.Valid rect_001011111 := farRanges_valid rect_001011111 far_node_001011111_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00101111 : UniformFarTree := .split false far_node_001011110 far_node_001011111

private theorem far_node_00101111_valid : far_node_00101111.Valid rect_00101111 := ⟨far_node_001011110_valid, far_node_001011111_valid⟩

private def far_node_0010111 : UniformFarTree := .split true far_node_00101110 far_node_00101111

private theorem far_node_0010111_valid : far_node_0010111.Valid rect_0010111 := ⟨far_node_00101110_valid, far_node_00101111_valid⟩

private def far_node_001011 : UniformFarTree := .split false far_node_0010110 far_node_0010111

private theorem far_node_001011_valid : far_node_001011.Valid rect_001011 := ⟨far_node_0010110_valid, far_node_0010111_valid⟩

private def far_node_00101 : UniformFarTree := .split true far_node_001010 far_node_001011

private theorem far_node_00101_valid : far_node_00101.Valid rect_00101 := ⟨far_node_001010_valid, far_node_001011_valid⟩

private def far_node_0010 : UniformFarTree := .split false far_node_00100 far_node_00101

private theorem far_node_0010_valid : far_node_0010.Valid rect_0010 := ⟨far_node_00100_valid, far_node_00101_valid⟩

private def rect_0011 : RayRectangle := (rect_001.half true true)

private def rect_00110 : RayRectangle := (rect_0011.half false false)

private def rect_001100 : RayRectangle := (rect_00110.half true false)

private def rect_0011000 : RayRectangle := (rect_001100.half false false)

private def rect_00110000 : RayRectangle := (rect_0011000.half true false)

private def rect_001100000 : RayRectangle := (rect_00110000.half false false)

private def rect_0011000000 : RayRectangle := (rect_001100000.half true false)

private def far_node_0011000000_ranges : Fin (2+4) → FarPower × FarPower := ![(power_18,power_42),(power_18,power_42),(power_117,power_143),(power_144,power_118),(power_132,power_133),(power_132,power_133)]

private def far_node_0011000000 : UniformFarTree := .leaf (farRanges far_node_0011000000_ranges)

private theorem far_node_0011000000_valid : far_node_0011000000.Valid rect_0011000000 := farRanges_valid rect_0011000000 far_node_0011000000_ranges (by decide +kernel) (by decide +kernel)

private def rect_0011000001 : RayRectangle := (rect_001100000.half true true)

private def far_node_0011000001_ranges : Fin (2+4) → FarPower × FarPower := ![(power_18,power_42),(power_42,power_70),(power_139,power_145),(power_146,power_140),(power_138,power_130),(power_129,power_138)]

private def far_node_0011000001 : UniformFarTree := .leaf (farRanges far_node_0011000001_ranges)

private theorem far_node_0011000001_valid : far_node_0011000001.Valid rect_0011000001 := farRanges_valid rect_0011000001 far_node_0011000001_ranges (by decide +kernel) (by decide +kernel)

private def far_node_001100000 : UniformFarTree := .split true far_node_0011000000 far_node_0011000001

private theorem far_node_001100000_valid : far_node_001100000.Valid rect_001100000 := ⟨far_node_0011000000_valid, far_node_0011000001_valid⟩

private def rect_001100001 : RayRectangle := (rect_00110000.half false true)

private def rect_0011000010 : RayRectangle := (rect_001100001.half true false)

private def far_node_0011000010_ranges : Fin (2+4) → FarPower × FarPower := ![(power_42,power_70),(power_18,power_42),(power_139,power_145),(power_146,power_140),(power_129,power_138),(power_138,power_130)]

private def far_node_0011000010 : UniformFarTree := .leaf (farRanges far_node_0011000010_ranges)

private theorem far_node_0011000010_valid : far_node_0011000010.Valid rect_0011000010 := farRanges_valid rect_0011000010 far_node_0011000010_ranges (by decide +kernel) (by decide +kernel)

private def rect_0011000011 : RayRectangle := (rect_001100001.half true true)

private def far_node_0011000011_ranges : Fin (2+4) → FarPower × FarPower := ![(power_42,power_70),(power_42,power_70),(power_143,power_147),(power_110,power_144),(power_132,power_133),(power_132,power_133)]

private def far_node_0011000011 : UniformFarTree := .leaf (farRanges far_node_0011000011_ranges)

private theorem far_node_0011000011_valid : far_node_0011000011.Valid rect_0011000011 := farRanges_valid rect_0011000011 far_node_0011000011_ranges (by decide +kernel) (by decide +kernel)

private def far_node_001100001 : UniformFarTree := .split true far_node_0011000010 far_node_0011000011

private theorem far_node_001100001_valid : far_node_001100001.Valid rect_001100001 := ⟨far_node_0011000010_valid, far_node_0011000011_valid⟩

private def far_node_00110000 : UniformFarTree := .split false far_node_001100000 far_node_001100001

private theorem far_node_00110000_valid : far_node_00110000.Valid rect_00110000 := ⟨far_node_001100000_valid, far_node_001100001_valid⟩

private def rect_00110001 : RayRectangle := (rect_0011000.half true true)

private def rect_001100010 : RayRectangle := (rect_00110001.half false false)

private def far_node_001100010 : UniformFarTree := .excluded

private theorem far_node_001100010_valid : far_node_001100010.Valid rect_001100010 := by decide +kernel

private def rect_001100011 : RayRectangle := (rect_00110001.half false true)

private def far_node_001100011_ranges : Fin (2+4) → FarPower × FarPower := ![(power_42,power_70),(power_70,power_110),(power_145,power_151),(power_70,power_146),(power_138,power_124),(power_123,power_138)]

private def far_node_001100011 : UniformFarTree := .leaf (farRanges far_node_001100011_ranges)

private theorem far_node_001100011_valid : far_node_001100011.Valid rect_001100011 := farRanges_valid rect_001100011 far_node_001100011_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00110001 : UniformFarTree := .split false far_node_001100010 far_node_001100011

private theorem far_node_00110001_valid : far_node_00110001.Valid rect_00110001 := ⟨far_node_001100010_valid, far_node_001100011_valid⟩

private def far_node_0011000 : UniformFarTree := .split true far_node_00110000 far_node_00110001

private theorem far_node_0011000_valid : far_node_0011000.Valid rect_0011000 := ⟨far_node_00110000_valid, far_node_00110001_valid⟩

private def rect_0011001 : RayRectangle := (rect_001100.half false true)

private def rect_00110010 : RayRectangle := (rect_0011001.half true false)

private def rect_001100100 : RayRectangle := (rect_00110010.half false false)

private def rect_0011001000 : RayRectangle := (rect_001100100.half true false)

private def far_node_0011001000_ranges : Fin (2+4) → FarPower × FarPower := ![(power_70,power_108),(power_18,power_42),(power_143,power_147),(power_110,power_144),(power_123,power_132),(power_133,power_124)]

private def far_node_0011001000 : UniformFarTree := .leaf (farRanges far_node_0011001000_ranges)

private theorem far_node_0011001000_valid : far_node_0011001000.Valid rect_0011001000 := farRanges_valid rect_0011001000 far_node_0011001000_ranges (by decide +kernel) (by decide +kernel)

private def rect_0011001001 : RayRectangle := (rect_001100100.half true true)

private def far_node_0011001001_ranges : Fin (2+4) → FarPower × FarPower := ![(power_70,power_108),(power_42,power_70),(power_145,power_150),(power_108,power_146),(power_129,power_138),(power_138,power_130)]

private def far_node_0011001001 : UniformFarTree := .leaf (farRanges far_node_0011001001_ranges)

private theorem far_node_0011001001_valid : far_node_0011001001.Valid rect_0011001001 := farRanges_valid rect_0011001001 far_node_0011001001_ranges (by decide +kernel) (by decide +kernel)

private def far_node_001100100 : UniformFarTree := .split true far_node_0011001000 far_node_0011001001

private theorem far_node_001100100_valid : far_node_001100100.Valid rect_001100100 := ⟨far_node_0011001000_valid, far_node_0011001001_valid⟩

private def rect_001100101 : RayRectangle := (rect_00110010.half false true)

private def far_node_001100101_ranges : Fin (2+4) → FarPower × FarPower := ![(power_108,power_110),(power_18,power_70),(power_145,power_151),(power_70,power_146),(power_98,power_132),(power_133,power_99)]

private def far_node_001100101 : UniformFarTree := .leaf (farRanges far_node_001100101_ranges)

private theorem far_node_001100101_valid : far_node_001100101.Valid rect_001100101 := farRanges_valid rect_001100101 far_node_001100101_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00110010 : UniformFarTree := .split false far_node_001100100 far_node_001100101

private theorem far_node_00110010_valid : far_node_00110010.Valid rect_00110010 := ⟨far_node_001100100_valid, far_node_001100101_valid⟩

private def rect_00110011 : RayRectangle := (rect_0011001.half true true)

private def rect_001100110 : RayRectangle := (rect_00110011.half false false)

private def far_node_001100110_ranges : Fin (2+4) → FarPower × FarPower := ![(power_70,power_108),(power_70,power_110),(power_147,power_152),(power_42,power_110),(power_132,power_130),(power_129,power_133)]

private def far_node_001100110 : UniformFarTree := .leaf (farRanges far_node_001100110_ranges)

private theorem far_node_001100110_valid : far_node_001100110.Valid rect_001100110 := farRanges_valid rect_001100110 far_node_001100110_ranges (by decide +kernel) (by decide +kernel)

private def rect_001100111 : RayRectangle := (rect_00110011.half false true)

private def far_node_001100111_ranges : Fin (2+4) → FarPower × FarPower := ![(power_108,power_110),(power_70,power_110),(power_150,power_153),(power_18,power_108),(power_129,power_133),(power_132,power_130)]

private def far_node_001100111 : UniformFarTree := .leaf (farRanges far_node_001100111_ranges)

private theorem far_node_001100111_valid : far_node_001100111.Valid rect_001100111 := farRanges_valid rect_001100111 far_node_001100111_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00110011 : UniformFarTree := .split false far_node_001100110 far_node_001100111

private theorem far_node_00110011_valid : far_node_00110011.Valid rect_00110011 := ⟨far_node_001100110_valid, far_node_001100111_valid⟩

private def far_node_0011001 : UniformFarTree := .split true far_node_00110010 far_node_00110011

private theorem far_node_0011001_valid : far_node_0011001.Valid rect_0011001 := ⟨far_node_00110010_valid, far_node_00110011_valid⟩

private def far_node_001100 : UniformFarTree := .split false far_node_0011000 far_node_0011001

private theorem far_node_001100_valid : far_node_001100.Valid rect_001100 := ⟨far_node_0011000_valid, far_node_0011001_valid⟩

private def rect_001101 : RayRectangle := (rect_00110.half true true)

private def rect_0011010 : RayRectangle := (rect_001101.half false false)

private def far_node_0011010 : UniformFarTree := .excluded

private theorem far_node_0011010_valid : far_node_0011010.Valid rect_0011010 := by decide +kernel

private def rect_0011011 : RayRectangle := (rect_001101.half false true)

private def rect_00110110 : RayRectangle := (rect_0011011.half true false)

private def rect_001101100 : RayRectangle := (rect_00110110.half false false)

private def far_node_001101100 : UniformFarTree := .excluded

private theorem far_node_001101100_valid : far_node_001101100.Valid rect_001101100 := by decide +kernel

private def rect_001101101 : RayRectangle := (rect_00110110.half false true)

private def power_154 : FarPower := ⟨(29/16:ℚ), ⟨⟨(25666126063127/10000000000000:ℚ), (25666187118513/10000000000000:ℚ)⟩, ⟨29, 16, 0⟩, ⟨25666126063127, 20000000000000, 1⟩, ⟨25666187118513, 20000000000000, 1⟩⟩, by decide +kernel⟩

private def far_node_001101101_ranges : Fin (2+4) → FarPower × FarPower := ![(power_108,power_110),(power_110,power_144),(power_152,power_154),(power_128,power_42),(power_138,power_124),(power_123,power_138)]

private def far_node_001101101 : UniformFarTree := .leaf (farRanges far_node_001101101_ranges)

private theorem far_node_001101101_valid : far_node_001101101.Valid rect_001101101 := farRanges_valid rect_001101101 far_node_001101101_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00110110 : UniformFarTree := .split false far_node_001101100 far_node_001101101

private theorem far_node_00110110_valid : far_node_00110110.Valid rect_00110110 := ⟨far_node_001101100_valid, far_node_001101101_valid⟩

private def rect_00110111 : RayRectangle := (rect_0011011.half true true)

private def far_node_00110111 : UniformFarTree := .excluded

private theorem far_node_00110111_valid : far_node_00110111.Valid rect_00110111 := by decide +kernel

private def far_node_0011011 : UniformFarTree := .split true far_node_00110110 far_node_00110111

private theorem far_node_0011011_valid : far_node_0011011.Valid rect_0011011 := ⟨far_node_00110110_valid, far_node_00110111_valid⟩

private def far_node_001101 : UniformFarTree := .split false far_node_0011010 far_node_0011011

private theorem far_node_001101_valid : far_node_001101.Valid rect_001101 := ⟨far_node_0011010_valid, far_node_0011011_valid⟩

private def far_node_00110 : UniformFarTree := .split true far_node_001100 far_node_001101

private theorem far_node_00110_valid : far_node_00110.Valid rect_00110 := ⟨far_node_001100_valid, far_node_001101_valid⟩

private def rect_00111 : RayRectangle := (rect_0011.half false true)

private def rect_001110 : RayRectangle := (rect_00111.half true false)

private def rect_0011100 : RayRectangle := (rect_001110.half false false)

private def rect_00111000 : RayRectangle := (rect_0011100.half true false)

private def rect_001110000 : RayRectangle := (rect_00111000.half false false)

private def far_node_001110000_ranges : Fin (2+4) → FarPower × FarPower := ![(power_110,power_146),(power_18,power_70),(power_147,power_152),(power_42,power_110),(power_84,power_129),(power_130,power_85)]

private def far_node_001110000 : UniformFarTree := .leaf (farRanges far_node_001110000_ranges)

private theorem far_node_001110000_valid : far_node_001110000.Valid rect_001110000 := farRanges_valid rect_001110000 far_node_001110000_ranges (by decide +kernel) (by decide +kernel)

private def rect_001110001 : RayRectangle := (rect_00111000.half false true)

private def far_node_001110001_ranges : Fin (2+4) → FarPower × FarPower := ![(power_146,power_144),(power_18,power_70),(power_150,power_153),(power_18,power_108),(power_59,power_123),(power_124,power_60)]

private def far_node_001110001 : UniformFarTree := .leaf (farRanges far_node_001110001_ranges)

private theorem far_node_001110001_valid : far_node_001110001.Valid rect_001110001 := farRanges_valid rect_001110001 far_node_001110001_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00111000 : UniformFarTree := .split false far_node_001110000 far_node_001110001

private theorem far_node_00111000_valid : far_node_00111000.Valid rect_00111000 := ⟨far_node_001110000_valid, far_node_001110001_valid⟩

private def rect_00111001 : RayRectangle := (rect_0011100.half true true)

private def rect_001110010 : RayRectangle := (rect_00111001.half false false)

private def power_155 : FarPower := ⟨(57/32:ℚ), ⟨⟨(24968295847363/10000000000000:ℚ), (4993670701151/2000000000000:ℚ)⟩, ⟨57, 32, 0⟩, ⟨24968295847363, 20000000000000, 1⟩, ⟨4993670701151, 4000000000000, 1⟩⟩, by decide +kernel⟩

private def far_node_001110010_ranges : Fin (2+4) → FarPower × FarPower := ![(power_110,power_146),(power_70,power_110),(power_151,power_155),(power_131,power_70),(power_123,power_138),(power_138,power_124)]

private def far_node_001110010 : UniformFarTree := .leaf (farRanges far_node_001110010_ranges)

private theorem far_node_001110010_valid : far_node_001110010.Valid rect_001110010 := farRanges_valid rect_001110010 far_node_001110010_ranges (by decide +kernel) (by decide +kernel)

private def rect_001110011 : RayRectangle := (rect_00111001.half false true)

private def far_node_001110011_ranges : Fin (2+4) → FarPower × FarPower := ![(power_146,power_144),(power_70,power_110),(power_152,power_154),(power_128,power_42),(power_98,power_132),(power_133,power_99)]

private def far_node_001110011 : UniformFarTree := .leaf (farRanges far_node_001110011_ranges)

private theorem far_node_001110011_valid : far_node_001110011.Valid rect_001110011 := farRanges_valid rect_001110011 far_node_001110011_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00111001 : UniformFarTree := .split false far_node_001110010 far_node_001110011

private theorem far_node_00111001_valid : far_node_00111001.Valid rect_00111001 := ⟨far_node_001110010_valid, far_node_001110011_valid⟩

private def far_node_0011100 : UniformFarTree := .split true far_node_00111000 far_node_00111001

private theorem far_node_0011100_valid : far_node_0011100.Valid rect_0011100 := ⟨far_node_00111000_valid, far_node_00111001_valid⟩

private def rect_0011101 : RayRectangle := (rect_001110.half false true)

private def rect_00111010 : RayRectangle := (rect_0011101.half true false)

private def rect_001110100 : RayRectangle := (rect_00111010.half false false)

private def far_node_001110100_ranges : Fin (2+4) → FarPower × FarPower := ![(power_144,power_140),(power_18,power_70),(power_151,power_155),(power_131,power_70),(power_24,power_98),(power_99,power_25)]

private def far_node_001110100 : UniformFarTree := .leaf (farRanges far_node_001110100_ranges)

private theorem far_node_001110100_valid : far_node_001110100.Valid rect_001110100 := farRanges_valid rect_001110100 far_node_001110100_ranges (by decide +kernel) (by decide +kernel)

private def rect_001110101 : RayRectangle := (rect_00111010.half false true)

private def far_node_001110101_ranges : Fin (2+4) → FarPower × FarPower := ![(power_140,power_118),(power_18,power_70),(power_152,power_154),(power_128,power_42),(power_34,power_84),(power_85,power_35)]

private def far_node_001110101 : UniformFarTree := .leaf (farRanges far_node_001110101_ranges)

private theorem far_node_001110101_valid : far_node_001110101.Valid rect_001110101 := farRanges_valid rect_001110101 far_node_001110101_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00111010 : UniformFarTree := .split false far_node_001110100 far_node_001110101

private theorem far_node_00111010_valid : far_node_00111010.Valid rect_00111010 := ⟨far_node_001110100_valid, far_node_001110101_valid⟩

private def rect_00111011 : RayRectangle := (rect_0011101.half true true)

private def power_156 : FarPower := ⟨(15/8:ℚ), ⟨⟨(27082957995881/10000000000000:ℚ), (27083026094297/10000000000000:ℚ)⟩, ⟨15, 8, 0⟩, ⟨27082957995881, 20000000000000, 1⟩, ⟨27083026094297, 20000000000000, 1⟩⟩, by decide +kernel⟩

private def far_node_00111011_ranges : Fin (2+4) → FarPower × FarPower := ![(power_144,power_118),(power_70,power_110),(power_153,power_156),(power_95,power_18),(power_59,power_129),(power_130,power_60)]

private def far_node_00111011 : UniformFarTree := .leaf (farRanges far_node_00111011_ranges)

private theorem far_node_00111011_valid : far_node_00111011.Valid rect_00111011 := farRanges_valid rect_00111011 far_node_00111011_ranges (by decide +kernel) (by decide +kernel)

private def far_node_0011101 : UniformFarTree := .split true far_node_00111010 far_node_00111011

private theorem far_node_0011101_valid : far_node_0011101.Valid rect_0011101 := ⟨far_node_00111010_valid, far_node_00111011_valid⟩

private def far_node_001110 : UniformFarTree := .split false far_node_0011100 far_node_0011101

private theorem far_node_001110_valid : far_node_001110.Valid rect_001110 := ⟨far_node_0011100_valid, far_node_0011101_valid⟩

private def rect_001111 : RayRectangle := (rect_00111.half true true)

private def rect_0011110 : RayRectangle := (rect_001111.half false false)

private def rect_00111100 : RayRectangle := (rect_0011110.half true false)

private def far_node_00111100_ranges : Fin (2+4) → FarPower × FarPower := ![(power_110,power_144),(power_110,power_144),(power_153,power_156),(power_95,power_18),(power_129,power_130),(power_129,power_130)]

private def far_node_00111100 : UniformFarTree := .leaf (farRanges far_node_00111100_ranges)

private theorem far_node_00111100_valid : far_node_00111100.Valid rect_00111100 := farRanges_valid rect_00111100 far_node_00111100_ranges (by decide +kernel) (by decide +kernel)

private def rect_00111101 : RayRectangle := (rect_0011110.half true true)

private def power_157 : FarPower := ⟨(31/16:ℚ), ⟨⟨(28527691051787/10000000000000:ℚ), (891492703893/312500000000:ℚ)⟩, ⟨31, 16, 0⟩, ⟨28527691051787, 20000000000000, 1⟩, ⟨891492703893, 625000000000, 1⟩⟩, by decide +kernel⟩

private def far_node_00111101_ranges : Fin (2+4) → FarPower × FarPower := ![(power_110,power_144),(power_144,power_118),(power_154,power_157),(power_56,power_128),(power_138,power_99),(power_98,power_138)]

private def far_node_00111101 : UniformFarTree := .leaf (farRanges far_node_00111101_ranges)

private theorem far_node_00111101_valid : far_node_00111101.Valid rect_00111101 := farRanges_valid rect_00111101 far_node_00111101_ranges (by decide +kernel) (by decide +kernel)

private def far_node_0011110 : UniformFarTree := .split true far_node_00111100 far_node_00111101

private theorem far_node_0011110_valid : far_node_0011110.Valid rect_0011110 := ⟨far_node_00111100_valid, far_node_00111101_valid⟩

private def rect_0011111 : RayRectangle := (rect_001111.half false true)

private def rect_00111110 : RayRectangle := (rect_0011111.half true false)

private def far_node_00111110_ranges : Fin (2+4) → FarPower × FarPower := ![(power_144,power_118),(power_110,power_144),(power_154,power_157),(power_56,power_128),(power_98,power_138),(power_138,power_99)]

private def far_node_00111110 : UniformFarTree := .leaf (farRanges far_node_00111110_ranges)

private theorem far_node_00111110_valid : far_node_00111110.Valid rect_00111110 := farRanges_valid rect_00111110 far_node_00111110_ranges (by decide +kernel) (by decide +kernel)

private def rect_00111111 : RayRectangle := (rect_0011111.half true true)

private def power_158 : FarPower := ⟨(2:ℚ), ⟨⟨(29999947999009/10000000000000:ℚ), (6000006235329/2000000000000:ℚ)⟩, ⟨1, 1, 1⟩, ⟨29999947999009, 20000000000000, 1⟩, ⟨6000006235329, 4000000000000, 1⟩⟩, by decide +kernel⟩

private def far_node_00111111_ranges : Fin (2+4) → FarPower × FarPower := ![(power_144,power_118),(power_144,power_118),(power_156,power_158),(power_41,power_95),(power_129,power_130),(power_129,power_130)]

private def far_node_00111111 : UniformFarTree := .leaf (farRanges far_node_00111111_ranges)

private theorem far_node_00111111_valid : far_node_00111111.Valid rect_00111111 := farRanges_valid rect_00111111 far_node_00111111_ranges (by decide +kernel) (by decide +kernel)

private def far_node_0011111 : UniformFarTree := .split true far_node_00111110 far_node_00111111

private theorem far_node_0011111_valid : far_node_0011111.Valid rect_0011111 := ⟨far_node_00111110_valid, far_node_00111111_valid⟩

private def far_node_001111 : UniformFarTree := .split false far_node_0011110 far_node_0011111

private theorem far_node_001111_valid : far_node_001111.Valid rect_001111 := ⟨far_node_0011110_valid, far_node_0011111_valid⟩

private def far_node_00111 : UniformFarTree := .split true far_node_001110 far_node_001111

private theorem far_node_00111_valid : far_node_00111.Valid rect_00111 := ⟨far_node_001110_valid, far_node_001111_valid⟩

private def far_node_0011 : UniformFarTree := .split false far_node_00110 far_node_00111

private theorem far_node_0011_valid : far_node_0011.Valid rect_0011 := ⟨far_node_00110_valid, far_node_00111_valid⟩

private def far_node_001 : UniformFarTree := .split true far_node_0010 far_node_0011

private theorem far_node_001_valid : far_node_001.Valid rect_001 := ⟨far_node_0010_valid, far_node_0011_valid⟩

theorem uniform_far_subtree_certificate {x y : ℝ}
    (hx₀ : ((1/4:ℚ):ℝ)≤x) (hx₁ : x≤((1/2:ℚ):ℝ))
    (hy₀ : ((0:ℚ):ℝ)≤y) (hy₁ : y≤((1/2:ℚ):ℝ))
    (hOrder : y≤x) (hTail : (uniformTailSplit:ℝ)≤x+y) :
    0≤farSlack criticalQ x y ∧
      (uniformRadius:ℝ)^2*farVariance criticalQ x y≤(farSlack criticalQ x y)^2 := by
  have ax : (rect_001).horizontal.lo=(1/4:ℚ) := by decide +kernel
  have bx : (rect_001).horizontal.hi=(1/2:ℚ) := by decide +kernel
  have ay : (rect_001).vertical.lo=(0:ℚ) := by decide +kernel
  have by' : (rect_001).vertical.hi=(1/2:ℚ) := by decide +kernel
  exact UniformFarTree.sound far_node_001_valid
    (by simpa only [RatInterval.Contains,ax,bx] using And.intro hx₀ hx₁)
    (by simpa only [RatInterval.Contains,ay,by'] using And.intro hy₀ hy₁) hOrder hTail
end

section
open HlawkaSchatten.Threshold

private theorem uniform_moments_explicit (q x y : ℝ) :
    farMoments q x y=![|1+x+y|^q/3,|1-x-y|^q/3,|-1+x-y|^q/3,|-1-x+y|^q/3] := by
  funext i
  fin_cases i <;> rfl
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, 1/4≤x → x≤1/2 → 0≤y → y≤x → 7/25≤x+y →
      let q := Real.log 3 / Real.log 2
      let A := |1+x+y|^q/3
      let B := |1-x-y|^q/3
      let C := |-1+x-y|^q/3
      let D := |-1-x+y|^q/3
      let s := (1+x^q+y^q)/3-(A+B+C+D)/4-(67/50)*(13/200)^2
      let v := ((A-B)^2+(A-C)^2+(A-D)^2+(B-C)^2+(B-D)^2+(C-D)^2)/4
      0≤s ∧ (13/200)^2*v≤s^2 := by
  intro x y hx₀ hx₁ hy₀ hOrd hTail
  have hy₁ : y≤(1/2:ℝ) := by linarith only [hOrd,hx₁]
  have htail : (uniformTailSplit:ℝ)≤x+y := by norm_num [uniformTailSplit]; exact hTail
  have H := uniform_far_subtree_certificate (x:=x) (y:=y)
    (by simpa only [Rat.cast_div,Rat.cast_zero,Rat.cast_one,Rat.cast_ofNat] using hx₀)
    (by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using hx₁)
    (by simpa only [Rat.cast_zero] using hy₀)
    (by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using hy₁) hOrd htail
  simpa [farSlack,farVariance,uniform_moments_explicit,allPairs,criticalQ,uniformRadius,
    uniformAxisGain,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three] using H

#print axioms solution
