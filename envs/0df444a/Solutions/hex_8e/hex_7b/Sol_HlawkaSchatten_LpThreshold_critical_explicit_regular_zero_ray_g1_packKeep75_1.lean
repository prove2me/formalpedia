-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g1_packKeep75_1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:42:48.138506+00:00
-- url     : https://prove2.me/submissions/bd778200-8ee3-436a-8196-c41f7cab3c65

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

namespace HlawkaExplicitZeroBox010010Ray1PackedKeep75_1P0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(109/800:ℚ), (499/1200:ℚ), (43/96:ℚ), (0:ℚ)],![(43/96:ℚ), (499/1200:ℚ), (109/800:ℚ)]⟩,
  ⟨![(10791/80000:ℚ), (16467/40000:ℚ), (1419/3200:ℚ), (1/100:ℚ)],![(2714047357591/6144000000000:ℚ), (158976866587051/384000000000000:ℚ), (110790347127023/768000000000000:ℚ)]⟩,
  ⟨![(109/800:ℚ), (63/160:ℚ), (47/100:ℚ), (0:ℚ)],![(47/100:ℚ), (63/160:ℚ), (109/800:ℚ)]⟩,
  ⟨![(10791/80000:ℚ), (6237/16000:ℚ), (4653/10000:ℚ), (1/100:ℚ)],![(44224507480499/96000000000000:ℚ), (60636422302211/153600000000000:ℚ), (111021828644953/768000000000000:ℚ)]⟩,
  ⟨![(137/1200:ℚ), (499/1200:ℚ), (47/100:ℚ), (0:ℚ)],![(47/100:ℚ), (499/1200:ℚ), (137/1200:ℚ)]⟩,
  ⟨![(4521/40000:ℚ), (16467/40000:ℚ), (4653/10000:ℚ), (1/100:ℚ)],![(11084056014343/24000000000000:ℚ), (39884868413377/96000000000000:ℚ), (11778907529251/96000000000000:ℚ)]⟩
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

private theorem qloStrict : 1 < qLo := by norm_num [qLo]

private theorem hOmitted : rayProfiles.Forall RayProfile.OmittedCoherent := by decide +kernel

private def box_000 : RayRectangle := ⟨⟨(-1:ℚ),(-1/2:ℚ)⟩,⟨(-1:ℚ),(0:ℚ)⟩⟩

private def box_0000 : RayRectangle := box_000.half true false

private def box_00000 : RayRectangle := box_0000.half false false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (30120655/33554432:ℚ) (8427296470972,8427296470985) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (36988209/33554432:ℚ) (11669847216345,11669847216360) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw2,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (7989093/16777216:ℚ) (3085244229524,3085244229552) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (16377701/16777216:ℚ) (9625211125946,9625211125951) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (17176731/16777216:ℚ) (10380046448846,10380046448852) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (26355573/33554432:ℚ) (6819824645740,6819824645760) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (32364683/33554432:ℚ) (9443872423109,9443872423116) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (34744181/33554432:ℚ) (10567784519591,10567784519598) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (1532841/4194304:ℚ) (2028212061624,2028212061649) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (3629993/4194304:ℚ) (7953111619791,7953111619806) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (3710039/4194304:ℚ) (8232863824052,8232863824066) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (2581417/4194304:ℚ) (4633265090244,4633265090271) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw11,pw12,pw13,pw14]⟩

private def pw15 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw16.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw17 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw18 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap1Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw18.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw19 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw20 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw21 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def pw22 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def shift_00000 : Fin 3 → ℚ := ![(264235/2097152:ℚ), (3949597/16777216:ℚ), (-5555365/8388608:ℚ)]

private def mixed_00000 : ℚ := (6203/262144:ℚ)

private def form_00000 : CornerBilinear := cornerBilinearOf 1 shift_00000 mixed_00000

private theorem check_00000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00000) (cross:=mixed_00000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00000) (ps:=profiles) box_00000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw19,pw20,pw21,pw22] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_00001 : RayRectangle := box_0000.half false true

private def pw23 := cornerPower qLo qHi (22034301/33554432:ℚ) (5134588294944,5134588294970) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (28297347/33554432:ℚ) (7633191601609,7633191601626) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (38811517/33554432:ℚ) (12594665310052,12594665310074) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw23,pw23,pw24,pw25]⟩

private def pw26 := cornerPower qLo qHi (8305587/33554432:ℚ) (1093732548370,1093732548389) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (25082803/33554432:ℚ) (6305248787446,6305248787468) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (25248845/33554432:ℚ) (6371531822882,6371531822904) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw26,pw27,pw28,pw27]⟩

private def gap2Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw18.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw29 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw30 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw31 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw32 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private def shift_00001 : Fin 3 → ℚ := ![(300647/2097152:ℚ), (4168069/16777216:ℚ), (-1152961/2097152:ℚ)]

private def mixed_00001 : ℚ := (364131/2097152:ℚ)

private def form_00001 : CornerBilinear := cornerBilinearOf 1 shift_00001 mixed_00001

private theorem check_00001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00001) (cross:=mixed_00001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00001) (ps:=profiles) box_00001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt3 pt4 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw30,pw31,pw32] (by decide +kernel) (gx:=gap2Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private theorem check_0000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_split box_0000 false check_00000 check_00001

private def box_0001 : RayRectangle := box_000.half true true

private def box_00010 : RayRectangle := box_0001.half false false

private def box_000100 : RayRectangle := box_00010.half true false

private def box_0001000 : RayRectangle := box_000100.half false false

private def box_00010000 : RayRectangle := box_0001000.half true false

private def box_000100000 : RayRectangle := box_00010000.half false false

private def box_0001000000 : RayRectangle := box_000100000.half false false

private def box_00010000000 : RayRectangle := box_0001000000.half true false

private theorem check_00010000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000000 :=
  adaptiveCornerCheck_omitted (r:=box_00010000000) (main:=1) ![⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3009222285514,3009222285541),
    (6666666666663,6666666666715),
    (6165745954114,6165745954171)⟩,⟨(3169748692871,3169748692899),
    (6907329645557,6907329645606),
    (6165745954114,6165745954171)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010000001 : RayRectangle := box_0001000000.half true true

private theorem check_00010000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000001 :=
  adaptiveCornerCheck_omitted (r:=box_00010000001) (main:=1) ![⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2398568731244,2398568731270),
    (6165745954114,6165745954171),
    (5634096291049,5634096291111)⟩,⟨(2546421912146,2546421912172),
    (6419674209098,6419674209153),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000000 :=
  adaptiveCornerCheck_split box_0001000000 true check_00010000000 check_00010000001

private def box_0001000001 : RayRectangle := box_000100000.half false true

private def pw33 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (15512839/33554432:ℚ) (2944046554737,2944046554764) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (32290055/33554432:ℚ) (9409381369556,9409381369563) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (33770233/33554432:ℚ) (10102126393035,10102126393039) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (16561415/33554432:ℚ) (3265632904944,3265632904971) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw33,pw3,![pw34,pw35,pw36,pw37]⟩

private def pw38 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (12094487/33554432:ℚ) (1984285466895,1984285466920) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (33066007/33554432:ℚ) (9770273917212,9770273917217) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (32994281/33554432:ℚ) (9736704416324,9736704416329) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (13143063/33554432:ℚ) (2263788141552,2263788141578) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw33,pw38,![pw39,pw40,pw41,pw42]⟩

private def pw43 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (1880965/4194304:ℚ) (2805372554603,2805372554630) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (3978117/4194304:ℚ) (9195467904530,9195467904538) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (4148347/4194304:ℚ) (9826893009230,9826893009234) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (2143109/4194304:ℚ) (3449849416698,3449849416726) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw43,pw3,![pw44,pw45,pw46,pw47]⟩

private def pw48 := cornerPower qLo qHi (11634159/33554432:ℚ) (1865922660118,1865922660142) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (32605679/33554432:ℚ) (9555571974383,9555571974389) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (32406033/33554432:ℚ) (9463003326934,9463003326941) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (13731311/33554432:ℚ) (2426467610959,2426467610986) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw43,pw38,![pw48,pw49,pw50,pw51]⟩

private def pw52 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def pw53 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-31/32:ℚ) (-15/16:ℚ) pw53.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-31/32:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw53 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw54 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw55 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def gap4Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-3/8:ℚ) pw55.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw55 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw56 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def pw57 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def pw58 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def shift_0001000001 : Fin 3 → ℚ := ![(78333/524288:ℚ), (2396021/8388608:ℚ), (-1172679/2097152:ℚ)]

private def mixed_0001000001 : ℚ := (4791/65536:ℚ)

private def form_0001000001 : CornerBilinear := cornerBilinearOf 1 shift_0001000001 mixed_0001000001

private theorem check_0001000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001000001) (cross:=mixed_0001000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001000001) (ps:=profiles) box_0001000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt7 pt8 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw56,pw20,pw57,pw58] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private theorem check_000100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100000 :=
  adaptiveCornerCheck_split box_000100000 false check_0001000000 check_0001000001

private def box_000100001 : RayRectangle := box_00010000.half false true

private def pw59 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (14118223/33554432:ℚ) (2535723407405,2535723407431) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (30895439/33554432:ℚ) (8773448754816,8773448754826) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (32019121/33554432:ℚ) (9284554974154,9284554974162) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (18312527/33554432:ℚ) (3829590215382,3829590215410) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw59,pw3,![pw60,pw61,pw62,pw63]⟩

private def pw64 := cornerPower qLo qHi (10715079/33554432:ℚ) (1637750291305,1637750291328) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (31686599/33554432:ℚ) (9132196014248,9132196014257) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (31227961/33554432:ℚ) (8923582495401,8923582495411) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (14909383/33554432:ℚ) (2764605778323,2764605778350) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw59,pw38,![pw64,pw65,pw66,pw67]⟩

private def pw68 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw30.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw30 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw69 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def shift_000100001 : Fin 3 → ℚ := ![(160747/1048576:ℚ), (4853257/16777216:ℚ), (-580077/1048576:ℚ)]

private def mixed_000100001 : ℚ := (10417/131072:ℚ)

private def form_000100001 : CornerBilinear := cornerBilinearOf 1 shift_000100001 mixed_000100001

private theorem check_000100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100001) (cross:=mixed_000100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100001) (ps:=profiles) box_000100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt9 pt10 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw56,pw20,pw20,pw69] (by decide +kernel) (gx:=gap5Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private theorem check_00010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000 :=
  adaptiveCornerCheck_split box_00010000 false check_000100000 check_000100001

private def box_00010001 : RayRectangle := box_0001000.half true true

private def box_000100010 : RayRectangle := box_00010001.half false false

private def box_0001000100 : RayRectangle := box_000100010.half true false

private def box_00010001000 : RayRectangle := box_0001000100.half false false

private theorem check_00010001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010001000 :=
  adaptiveCornerCheck_omitted (r:=box_00010001000) (main:=1) ![⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1840611287094,1840611287117),
    (5634096291049,5634096291111),
    (5064145854069,5064145854135)⟩,⟨(1974967839573,1974967839597),
    (5904169184603,5904169184663),
    (5064145854069,5064145854135)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010001001 : RayRectangle := box_0001000100.half false true

private def pw70 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (650769/2097152:ℚ) (1565010369603,1565010369625) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (2092561/2097152:ℚ) (9965324867570,9965324867573) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (2036207/2097152:ℚ) (9543327492649,9543327492655) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (716305/2097152:ℚ) (1822067205133,1822067205157) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw33,pw70,![pw71,pw72,pw73,pw74]⟩

private def pw75 := cornerPower qLo qHi (4977755/16777216:ℚ) (1457595026193,1457595026215) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (16512091/16777216:ℚ) (9750693623641,9750693623646) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (15993765/16777216:ℚ) (9270040253166,9270040253174) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (6026331/16777216:ℚ) (1973420411661,1973420411685) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw43,pw70,![pw75,pw76,pw77,pw78]⟩

private def pw79 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def gap6Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-5/16:ℚ) pw79.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-5/16:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw79 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw80 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def shift_00010001001 : Fin 3 → ℚ := ![(21291/131072:ℚ), (5165761/16777216:ℚ), (-524053/1048576:ℚ)]

private def mixed_00010001001 : ℚ := (1767/16384:ℚ)

private def form_00010001001 : CornerBilinear := cornerBilinearOf 1 shift_00010001001 mixed_00010001001

private theorem check_00010001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010001001) (cross:=mixed_00010001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010001001) (ps:=profiles) box_00010001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt12 pt9 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw55,pw20,pw20,pw80] (by decide +kernel) (gx:=gap3Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_0001000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000100 :=
  adaptiveCornerCheck_split box_0001000100 false check_00010001000 check_00010001001

private def box_0001000101 : RayRectangle := box_000100010.half true true

private theorem check_0001000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000101 :=
  adaptiveCornerCheck_omitted (r:=box_0001000101) (main:=1) ![⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1339159542896,1339159542917),
    (5064145854069,5064145854135),
    (4444444444440,4444444444509)⟩,⟨(1582545579396,1582545579418),
    (5634096291049,5634096291111),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000100010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100010 :=
  adaptiveCornerCheck_split box_000100010 true check_0001000100 check_0001000101

private def box_000100011 : RayRectangle := box_00010001.half false true

private def box_0001000110 : RayRectangle := box_000100011.half true false

private def pw81 := cornerPower qLo qHi (9044211/33554432:ℚ) (1251858694966,1251858694986) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (32112883/33554432:ℚ) (9327683954849,9327683954856) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (30801677/33554432:ℚ) (8731285318137,8731285318148) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (13238515/33554432:ℚ) (2289901565739,2289901565765) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw59,pw70,![pw81,pw82,pw83,pw84]⟩

private def shift_0001000110 : Fin 3 → ℚ := ![(88091/524288:ℚ), (5253571/16777216:ℚ), (-256679/524288:ℚ)]

private def mixed_0001000110 : ℚ := (7781/65536:ℚ)

private def form_0001000110 : CornerBilinear := cornerBilinearOf 1 shift_0001000110 mixed_0001000110

private theorem check_0001000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001000110) (cross:=mixed_0001000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001000110) (ps:=profiles) box_0001000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt13 pt11 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw55,pw20,pw31,pw56] (by decide +kernel) (gx:=gap5Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_0001000111 : RayRectangle := box_000100011.half true true

private def pw85 := cornerPower qLo qHi (8300529/33554432:ℚ) (1092677041043,1092677041062) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (33466353/33554432:ℚ) (9958427341697,9958427341700) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (31545359/33554432:ℚ) (9067762861102,9067762861111) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (10397681/33554432:ℚ) (1561528220289,1561528220311) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw43,pw17,![pw85,pw86,pw87,pw88]⟩

private def pw89 := cornerPower qLo qHi (7399677/33554432:ℚ) (910779550098,910779550116) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (32565501/33554432:ℚ) (9536916161906,9536916161912) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (30349059/33554432:ℚ) (8528806206689,8528806206701) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (11593981/33554432:ℚ) (1855719684460,1855719684484) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw59,pw17,![pw89,pw90,pw91,pw92]⟩

private def pw93 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap7Cap : ℚ := cornerBlendUpper qHi (-5/16:ℚ) (-1/4:ℚ) pw93.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-5/16:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw93 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw94 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def shift_0001000111 : Fin 3 → ℚ := ![(23689/131072:ℚ), (5571861/16777216:ℚ), (-112425/262144:ℚ)]

private def mixed_0001000111 : ℚ := (10447/65536:ℚ)

private def form_0001000111 : CornerBilinear := cornerBilinearOf 1 shift_0001000111 mixed_0001000111

private theorem check_0001000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001000111) (cross:=mixed_0001000111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001000111) (ps:=profiles) box_0001000111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt15 pt14 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw20,pw31,pw94] (by decide +kernel) (gx:=gap5Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private theorem check_000100011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100011 :=
  adaptiveCornerCheck_split box_000100011 true check_0001000110 check_0001000111

private theorem check_00010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010001 :=
  adaptiveCornerCheck_split box_00010001 false check_000100010 check_000100011

private theorem check_0001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000 :=
  adaptiveCornerCheck_split box_0001000 true check_00010000 check_00010001

private def box_0001001 : RayRectangle := box_000100.half false true

private def pw95 := cornerPower qLo qHi (5615081/33554432:ℚ) (588091410806,588091410820) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (30780905/33554432:ℚ) (8721954591948,8721954591959) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (27939351/33554432:ℚ) (7480700396439,7480700396456) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (14003689/33554432:ℚ) (2503196527830,2503196527857) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw7,pw17,![pw95,pw96,pw97,pw98]⟩

private def gap8Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw16.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap9Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw93.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw93 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw99 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def shift_0001001 : Fin 3 → ℚ := ![(383455/2097152:ℚ), (1365617/4194304:ℚ), (-2027949/4194304:ℚ)]

private def mixed_0001001 : ℚ := (70899/524288:ℚ)

private def form_0001001 : CornerBilinear := cornerBilinearOf 1 shift_0001001 mixed_0001001

private theorem check_0001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001001) (cross:=mixed_0001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001001) (ps:=profiles) box_0001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt16 pt3 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw20,pw31,pw99] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100 :=
  adaptiveCornerCheck_split box_000100 false check_0001000 check_0001001

private def box_000101 : RayRectangle := box_00010.half true true

private def box_0001010 : RayRectangle := box_000101.half true false

private def box_00010100 : RayRectangle := box_0001010.half false false

private def box_000101000 : RayRectangle := box_00010100.half false false

private def box_0001010000 : RayRectangle := box_000101000.half true false

private theorem check_0001010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010000 :=
  adaptiveCornerCheck_omitted (r:=box_0001010000) (main:=1) ![⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(899171284973,899171284991),
    (4444444444440,4444444444509),
    (3756064194031,3756064194101)⟩,⟨(1111111111109,1111111111128),
    (5064145854069,5064145854135),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001010001 : RayRectangle := box_000101000.half true true

private theorem check_0001010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010001 :=
  adaptiveCornerCheck_omitted (r:=box_0001010001) (main:=1) ![⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(527515193131,527515193144),
    (3756064194031,3756064194101),
    (2962962962958,2962962963027)⟩,⟨(704262036380,704262036395),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000101000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101000 :=
  adaptiveCornerCheck_split box_000101000 true check_0001010000 check_0001010001

private def box_000101001 : RayRectangle := box_00010100.half false true

private def box_0001010010 : RayRectangle := box_000101001.half true false

private def box_00010100100 : RayRectangle := box_0001010010.half false false

private theorem check_00010100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010100100 :=
  adaptiveCornerCheck_omitted (r:=box_00010100100) (main:=1) ![⟨(8790356821163,8790356821174),
    (9629511313651,9629511313660),
    (9440428223900,9440428223913)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(899171284973,899171284991),
    (4444444444440,4444444444509),
    (3756064194031,3756064194101)⟩,⟨(1458978784957,1458978784979),
    (5354505562457,5354505562521),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010100101 : RayRectangle := box_0001010010.half false true

private def pw100 := cornerPower qLo qHi (29/32:ℚ) (8555388077909,8555388077921) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (3924753/16777216:ℚ) (1000080977653,1000080977671) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (16507665/16777216:ℚ) (9746551435817,9746551435821) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (15473903/16777216:ℚ) (8797030060956,8797030060966) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (5497617/16777216:ℚ) (1706136158079,1706136158102) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw100,pw17,![pw101,pw102,pw103,pw104]⟩

private def pw105 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (3115325/16777216:ℚ) (693504384351,693504384366) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (16746813/16777216:ℚ) (9971293170471,9971293170474) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (15234755/16777216:ℚ) (8582518783186,8582518783198) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (4688189/16777216:ℚ) (1325509457116,1325509457137) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw100,pw105,![pw106,pw107,pw108,pw109]⟩

private def pw110 := cornerPower qLo qHi (5788351/33554432:ℚ) (617112710724,617112710739) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (33051327/33554432:ℚ) (9763399852233,9763399852238) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (29863233/33554432:ℚ) (8313428841775,8313428841788) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (9982655/33554432:ℚ) (1463899201457,1463899201479) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw59,pw105,![pw110,pw111,pw112,pw113]⟩

private def gap10Cap : ℚ := cornerBlendUpper qHi (-29/32:ℚ) (-7/8:ℚ) pw30.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-29/32:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw30 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw114 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def gap11Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-3/16:ℚ) pw114.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-3/16:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw114 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00010100101 : Fin 3 → ℚ := ![(104579/524288:ℚ), (5979737/16777216:ℚ), (-175955/524288:ℚ)]

private def mixed_00010100101 : ℚ := (3765/16384:ℚ)

private def form_00010100101 : CornerBilinear := cornerBilinearOf 1 shift_00010100101 mixed_00010100101

private theorem check_00010100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010100101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010100101) (cross:=mixed_00010100101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010100101) (ps:=profiles) box_00010100101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt19 pt16 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw93,pw20,pw53,pw55] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_0001010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010010 :=
  adaptiveCornerCheck_split box_0001010010 false check_00010100100 check_00010100101

private def box_0001010011 : RayRectangle := box_000101001.half true true

private def box_00010100110 : RayRectangle := box_0001010011.half false false

private theorem check_00010100110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010100110 :=
  adaptiveCornerCheck_omitted (r:=box_00010100110) (main:=1) ![⟨(8790356821163,8790356821174),
    (9629511313651,9629511313660),
    (9440428223900,9440428223913)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(527515193131,527515193144),
    (3756064194031,3756064194101),
    (2962962962958,2962962963027)⟩,⟨(1003074095170,1003074095188),
    (4761456152524,4761456152591),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010100111 : RayRectangle := box_0001010011.half false true

private def box_000101001110 : RayRectangle := box_00010100111.half true false

private theorem check_000101001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101001110 :=
  adaptiveCornerCheck_omitted (r:=box_000101001110) (main:=1) ![⟨(8322777298077,8322777298090),
    (9440428223900,9440428223913),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(613537095697,613537095711),
    (3756064194031,3756064194101),
    (3376097236044,3376097236114)⟩,⟨(1339159542896,1339159542917),
    (5064145854069,5064145854135),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000101001111 : RayRectangle := box_00010100111.half true true

private theorem check_000101001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101001111 :=
  adaptiveCornerCheck_omitted (r:=box_000101001111) (main:=1) ![⟨(8322777298077,8322777298090),
    (9440428223900,9440428223913),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(446386514298,446386514310),
    (3376097236044,3376097236114),
    (2962962962958,2962962963027)⟩,⟨(1111111111109,1111111111128),
    (4761456152524,4761456152591),
    (4110497302741,4110497302810)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00010100111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010100111 :=
  adaptiveCornerCheck_split box_00010100111 true check_000101001110 check_000101001111

private theorem check_0001010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010011 :=
  adaptiveCornerCheck_split box_0001010011 false check_00010100110 check_00010100111

private theorem check_000101001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101001 :=
  adaptiveCornerCheck_split box_000101001 true check_0001010010 check_0001010011

private theorem check_00010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010100 :=
  adaptiveCornerCheck_split box_00010100 false check_000101000 check_000101001

private def box_00010101 : RayRectangle := box_0001010.half false true

private def box_000101010 : RayRectangle := box_00010101.half false false

private def box_0001010100 : RayRectangle := box_000101010.half true false

private def pw115 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (6504115/33554432:ℚ) (742363238263,742363238279) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (31669939/33554432:ℚ) (9124587028161,9124587028169) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (29147469/33554432:ℚ) (7999835572303,7999835572318) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (12795571/33554432:ℚ) (2169660092428,2169660092453) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw115,pw17,![pw116,pw117,pw118,pw119]⟩

private def pw120 := cornerPower qLo qHi (4910133/33554432:ℚ) (475445270401,475445270414) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (32173109/33554432:ℚ) (9355425818624,9355425818632) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (28644299/33554432:ℚ) (7782059426972,7782059426988) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (11201589/33554432:ℚ) (1757164856437,1757164856460) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw115,pw105,![pw120,pw121,pw122,pw123]⟩

private def gap12Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-13/16:ℚ) pw29.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw29 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0001010100 : Fin 3 → ℚ := ![(111195/524288:ℚ), (6164985/16777216:ℚ), (-159967/524288:ℚ)]

private def mixed_0001010100 : ℚ := (271/1024:ℚ)

private def form_0001010100 : CornerBilinear := cornerBilinearOf 1 shift_0001010100 mixed_0001010100

private theorem check_0001010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001010100) (cross:=mixed_0001010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001010100) (ps:=profiles) box_0001010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt20 pt21 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw93,pw20,pw19,pw94] (by decide +kernel) (gx:=gap12Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_0001010101 : RayRectangle := box_000101010.half true true

private def box_00010101010 : RayRectangle := box_0001010101.half false false

private def box_000101010100 : RayRectangle := box_00010101010.half true false

private def pw124 := cornerPower qLo qHi (5/32:ℚ) (527515193131,527515193144) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (39049/262144:ℚ) (489042891688,489042891701) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (260233/262144:ℚ) (9884704635523,9884704635527) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (231287/262144:ℚ) (8199662019684,8199662019698) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (71817/262144:ℚ) (1284563318365,1284563318386) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw59,pw124,![pw125,pw126,pw127,pw128]⟩

private def pw129 := cornerPower qLo qHi (27/32:ℚ) (7639265736443,7639265736460) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (1337023/8388608:ℚ) (544391753260,544391753274) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (8152767/8388608:ℚ) (9558075266937,9558075266943) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (7313729/8388608:ℚ) (8046626456779,8046626456794) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (2647743/8388608:ℚ) (1607786865554,1607786865576) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw129,pw105,![pw130,pw131,pw132,pw133]⟩

private def pw134 := cornerPower qLo qHi (2281749/16777216:ℚ) (423356301457,423356301469) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (16437525/16777216:ℚ) (9680995847539,9680995847544) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (14495467/16777216:ℚ) (7931848326941,7931848326956) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (4903189/16777216:ℚ) (1423140026431,1423140026453) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw129,pw124,![pw134,pw135,pw136,pw137]⟩

private def pw138 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def gap13Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-27/32:ℚ) pw138.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-27/32:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw138 (B:=(27/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw139 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def gap14Cap : ℚ := cornerBlendUpper qHi (-3/16:ℚ) (-5/32:ℚ) pw139.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((-3/16:ℚ):ℝ) ((-5/32:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw139 (B:=(5/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw140 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def shift_000101010100 : Fin 3 → ℚ := ![(116939/524288:ℚ), (6419321/16777216:ℚ), (-112211/524288:ℚ)]

private def mixed_000101010100 : ℚ := (5485/16384:ℚ)

private def form_000101010100 : CornerBilinear := cornerBilinearOf 1 shift_000101010100 mixed_000101010100

private theorem check_000101010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101010100) (cross:=mixed_000101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101010100) (ps:=profiles) box_000101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt23 pt24 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw114,pw20,pw19,pw140] (by decide +kernel) (gx:=gap13Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_000101010101 : RayRectangle := box_00010101010.half true true

private def box_0001010101010 : RayRectangle := box_000101010101.half false false

private theorem check_0001010101010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010101010 :=
  adaptiveCornerCheck_omitted (r:=box_0001010101010) (main:=1) ![⟨(7978319795984,7978319795999),
    (9248618931175,9248618931191),
    (9151649036351,9151649036368)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(446386514298,446386514310),
    (3376097236044,3376097236114),
    (2962962962958,2962962963027)⟩,⟨(1280681587941,1280681587962),
    (4914454854596,4914454854663),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001010101011 : RayRectangle := box_000101010101.half false true

private def pw141 := cornerPower qLo qHi (55/64:ℚ) (7864698390614,7864698390629) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (1195135/8388608:ℚ) (455710601862,455710601875) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (8273023/8388608:ℚ) (9782492898561,9782492898565) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (7324545/8388608:ℚ) (8065495436484,8065495436499) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (2374783/8388608:ℚ) (1353118997018,1353118997040) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw141,pw124,![pw142,pw143,pw144,pw145]⟩

private def pw146 := cornerPower qLo qHi (1001645/8388608:ℚ) (344443136711,344443136721) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (8341677/8388608:ℚ) (9911472719919,9911472719923) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (7255891/8388608:ℚ) (7946002717694,7946002717710) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (2181293/8388608:ℚ) (1182592562224,1182592562244) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw141,pw15,![pw146,pw147,pw148,pw149]⟩

private def pw150 := cornerPower qLo qHi (948263/8388608:ℚ) (315805120400,315805120411) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (8288295/8388608:ℚ) (9811130363985,9811130363989) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (7178201/8388608:ℚ) (7811578395991,7811578396007) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (2258983/8388608:ℚ) (1250042906754,1250042906774) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw129,pw15,![pw150,pw151,pw152,pw153]⟩

private def pw154 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def gap15Cap : ℚ := cornerBlendUpper qHi (-55/64:ℚ) (-27/32:ℚ) pw138.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((-55/64:ℚ):ℝ) ((-27/32:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw138 (B:=(27/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw155 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap16Cap : ℚ := cornerBlendUpper qHi (-5/32:ℚ) (-1/8:ℚ) pw155.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((-5/32:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw155 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0001010101011 : Fin 3 → ℚ := ![(3917/16384:ℚ), (1679249/4194304:ℚ), (-28201/262144:ℚ)]

private def mixed_0001010101011 : ℚ := (1757/4096:ℚ)

private def form_0001010101011 : CornerBilinear := cornerBilinearOf 1 shift_0001010101011 mixed_0001010101011

private theorem check_0001010101011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001010101011) (cross:=mixed_0001010101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001010101011) (ps:=profiles) box_0001010101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt27 pt25 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw139,pw20,pw30,pw79] (by decide +kernel) (gx:=gap15Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_000101010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101010101 :=
  adaptiveCornerCheck_split box_000101010101 false check_0001010101010 check_0001010101011

private theorem check_00010101010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010101010 :=
  adaptiveCornerCheck_split box_00010101010 true check_000101010100 check_000101010101

private def box_00010101011 : RayRectangle := box_0001010101.half false true

private def pw156 := cornerPower qLo qHi (3368983/33554432:ℚ) (261703472012,261703472021) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (32729111/33554432:ℚ) (9612969152040,9612969152045) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (28088297/33554432:ℚ) (7544007132706,7544007132724) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (9660439/33554432:ℚ) (1389718141230,1389718141251) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw115,pw15,![pw156,pw157,pw158,pw159]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (-27/32:ℚ) (-13/16:ℚ) pw29.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((-27/32:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw29 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap18Cap : ℚ := cornerBlendUpper qHi (-3/16:ℚ) (-1/8:ℚ) pw155.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((-3/16:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw155 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00010101011 : Fin 3 → ℚ := ![(127999/524288:ℚ), (6760385/16777216:ℚ), (-65717/524288:ℚ)]

private def mixed_00010101011 : ℚ := (6945/16384:ℚ)

private def form_00010101011 : CornerBilinear := cornerBilinearOf 1 shift_00010101011 mixed_00010101011

private theorem check_00010101011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010101011) (cross:=mixed_00010101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010101011) (ps:=profiles) box_00010101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt28 pt22 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw114,pw20,pw30,pw140] (by decide +kernel) (gx:=gap17Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_0001010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010101 :=
  adaptiveCornerCheck_split box_0001010101 false check_00010101010 check_00010101011

private theorem check_000101010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101010 :=
  adaptiveCornerCheck_split box_000101010 true check_0001010100 check_0001010101

private def box_000101011 : RayRectangle := box_00010101.half false true

private def pw160 := cornerPower qLo qHi (2535413/33554432:ℚ) (166780662468,166780662476) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (31895541/33554432:ℚ) (9227822976565,9227822976573) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (26824715/33554432:ℚ) (7013232342220,7013232342240) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (10924021/33554432:ℚ) (1688655278879,1688655278902) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw160,pw161,pw162,pw163]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-3/4:ℚ) pw16.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap20Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw155.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw155 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw164 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def shift_000101011 : Fin 3 → ℚ := ![(135235/524288:ℚ), (6895689/16777216:ℚ), (-79237/524288:ℚ)]

private def mixed_000101011 : ℚ := (6933/16384:ℚ)

private def form_000101011 : CornerBilinear := cornerBilinearOf 1 shift_000101011 mixed_000101011

private theorem check_000101011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101011) (cross:=mixed_000101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101011) (ps:=profiles) box_000101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt29 pt17 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw164,pw20,pw30,pw80] (by decide +kernel) (gx:=gap19Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_00010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010101 :=
  adaptiveCornerCheck_split box_00010101 false check_000101010 check_000101011

private theorem check_0001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010 :=
  adaptiveCornerCheck_split box_0001010 false check_00010100 check_00010101

private def box_0001011 : RayRectangle := box_000101.half true true

private def box_00010110 : RayRectangle := box_0001011.half false false

private def box_000101100 : RayRectangle := box_00010110.half true false

private theorem check_000101100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101100 :=
  adaptiveCornerCheck_omitted (r:=box_000101100) (main:=1) ![⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (2962962962958,2962962963027),
    (1975308641971,1975308642033)⟩,⟨(527515193131,527515193144),
    (4444444444440,4444444444509),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000101101 : RayRectangle := box_00010110.half true true

private def box_0001011010 : RayRectangle := box_000101101.half true false

private theorem check_0001011010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011010 :=
  adaptiveCornerCheck_omitted (r:=box_0001011010) (main:=1) ![⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(78251337374,78251337380),
    (1975308641971,1975308642033),
    (1316872427980,1316872428031)⟩,⟨(299723761657,299723761667),
    (3756064194031,3756064194101),
    (1316872427980,1316872428031)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001011011 : RayRectangle := box_000101101.half true true

private theorem check_0001011011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011011 :=
  adaptiveCornerCheck_omitted (r:=box_0001011011) (main:=1) ![⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(13717421123,13717421127),
    (1316872427980,1316872428031),
    (0,0)⟩,⟨(175838397709,175838397717),
    (3376097236044,3376097236114),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000101101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101101 :=
  adaptiveCornerCheck_split box_000101101 true check_0001011010 check_0001011011

private theorem check_00010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010110 :=
  adaptiveCornerCheck_split box_00010110 true check_000101100 check_000101101

private def box_00010111 : RayRectangle := box_0001011.half false true

private def box_000101110 : RayRectangle := box_00010111.half true false

private def box_0001011100 : RayRectangle := box_000101110.half false false

private def box_00010111000 : RayRectangle := box_0001011100.half false false

private def box_000101110000 : RayRectangle := box_00010111000.half true false

private theorem check_000101110000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101110000 :=
  adaptiveCornerCheck_omitted (r:=box_000101110000) (main:=1) ![⟨(7864698390614,7864698390629),
    (9248618931175,9248618931191),
    (9053944576526,9053944576545)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(299723761657,299723761667),
    (2962962962958,2962962963027),
    (2504042796019,2504042796085)⟩,⟨(1111111111109,1111111111128),
    (4761456152524,4761456152591),
    (4110497302741,4110497302810)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000101110001 : RayRectangle := box_00010111000.half true true

private theorem check_000101110001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101110001 :=
  adaptiveCornerCheck_omitted (r:=box_000101110001) (main:=1) ![⟨(7864698390614,7864698390629),
    (9248618931175,9248618931191),
    (9053944576526,9053944576545)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(175838397709,175838397717),
    (2504042796019,2504042796085),
    (1975308641971,1975308642033)⟩,⟨(899171284973,899171284991),
    (4444444444440,4444444444509),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00010111000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010111000 :=
  adaptiveCornerCheck_split box_00010111000 true check_000101110000 check_000101110001

private def box_00010111001 : RayRectangle := box_0001011100.half false true

private def box_000101110010 : RayRectangle := box_00010111001.half true false

private def pw165 := cornerPower qLo qHi (3/32:ℚ) (234754012125,234754012134) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (3039929/33554432:ℚ) (222363797564,222363797573) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (33448633/33554432:ℚ) (9950071353588,9950071353591) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (28417351/33554432:ℚ) (7684562030310,7684562030326) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (8282809/33554432:ℚ) (1088982185856,1088982185875) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw129,pw165,![pw166,pw167,pw168,pw169]⟩

private def pw170 := cornerPower qLo qHi (656491/8388608:ℚ) (176319607537,176319607545) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (8258667/8388608:ℚ) (9755601262718,9755601262723) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (6945685/8388608:ℚ) (7414348391568,7414348391586) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (2229355/8388608:ℚ) (1224157139311,1224157139331) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw115,pw165,![pw170,pw171,pw172,pw173]⟩

private def pw174 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def gap21Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-3/32:ℚ) pw174.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-3/32:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw174 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000101110010 : Fin 3 → ℚ := ![(140635/524288:ℚ), (7199145/16777216:ℚ), (43973/524288:ℚ)]

private def mixed_000101110010 : ℚ := (1263/2048:ℚ)

private def form_000101110010 : CornerBilinear := cornerBilinearOf 1 shift_000101110010 mixed_000101110010

private theorem check_000101110010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101110010) (cross:=mixed_000101110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101110010) (ps:=profiles) box_000101110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt31 pt29 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw155,pw20,pw30,pw79] (by decide +kernel) (gx:=gap17Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_000101110011 : RayRectangle := box_00010111001.half true true

private def box_0001011100110 : RayRectangle := box_000101110011.half false false

private theorem check_0001011100110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011100110 :=
  adaptiveCornerCheck_omitted (r:=box_0001011100110) (main:=1) ![⟨(7527459094576,7527459094594),
    (9053944576526,9053944576545),
    (8955486226506,8955486226527)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(175838397709,175838397717),
    (2504042796019,2504042796085),
    (1975308641971,1975308642033)⟩,⟨(1056582897622,1056582897641),
    (4604886430369,4604886430437),
    (4110497302741,4110497302810)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001011100111 : RayRectangle := box_000101110011.half false true

private def box_00010111001110 : RayRectangle := box_0001011100111.half true false

private def pw175 := cornerPower qLo qHi (53/64:ℚ) (7416262031325,7416262031343) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (2832225/33554432:ℚ) (198769236139,198769236147) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (33240929/33554432:ℚ) (9852320286075,9852320286079) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (28100767/33554432:ℚ) (7549316203450,7549316203467) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (8599393/33554432:ℚ) (1155686533634,1155686533654) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw175,pw165,![pw176,pw177,pw178,pw179]⟩

private def pw180 := cornerPower qLo qHi (5/64:ℚ) (175838397709,175838397717) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (2466551/33554432:ℚ) (159658388402,159658388409) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (33399543/33554432:ℚ) (9926936148940,9926936148944) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (27942153/33554432:ℚ) (7481889516781,7481889516799) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (8233719/33554432:ℚ) (1078770415306,1078770415325) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw175,pw180,![pw181,pw182,pw183,pw184]⟩

private def pw185 := cornerPower qLo qHi (2263587/33554432:ℚ) (139342590294,139342590301) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (33196579/33554432:ℚ) (9831494162240,9831494162244) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (27620829/33554432:ℚ) (7345980565351,7345980565370) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (8555043/33554432:ℚ) (1146253990345,1146253990365) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw115,pw180,![pw185,pw186,pw187,pw188]⟩

private def gap22Cap : ℚ := cornerBlendUpper qHi (-53/64:ℚ) (-13/16:ℚ) pw29.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((-53/64:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw29 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw189 := cornerPower (2-qHi) (2-qLo) (64/5:ℚ) (28809363080913,28809363081699) (by decide +kernel)

private def gap23Cap : ℚ := cornerBlendUpper qHi (-3/32:ℚ) (-5/64:ℚ) pw189.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((-3/32:ℚ):ℝ) ((-5/64:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw189 (B:=(5/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw190 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def shift_00010111001110 : Fin 3 → ℚ := ![(75665/262144:ℚ), (3766005/8388608:ℚ), (71211/262144:ℚ)]

private def mixed_00010111001110 : ℚ := (3297/4096:ℚ)

private def form_00010111001110 : CornerBilinear := cornerBilinearOf 1 shift_00010111001110 mixed_00010111001110

private theorem check_00010111001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010111001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010111001110) (cross:=mixed_00010111001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010111001110) (ps:=profiles) box_00010111001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt34 pt32 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw174,pw20,pw138,pw190] (by decide +kernel) (gx:=gap22Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private def box_00010111001111 : RayRectangle := box_0001011100111.half true true

private theorem check_00010111001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010111001111 :=
  adaptiveCornerCheck_omitted (r:=box_00010111001111) (main:=1) ![⟨(7305676926959,7305676926977),
    (8955486226506,8955486226527),
    (8856253776909,8856253776931)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(148795504765,148795504772),
    (2250731490695,2250731490759),
    (1975308641971,1975308642033)⟩,⟨(1111111111109,1111111111128),
    (4604886430369,4604886430437),
    (4279782806063,4279782806133)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001011100111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011100111 :=
  adaptiveCornerCheck_split box_0001011100111 true check_00010111001110 check_00010111001111

private theorem check_000101110011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101110011 :=
  adaptiveCornerCheck_split box_000101110011 false check_0001011100110 check_0001011100111

private theorem check_00010111001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010111001 :=
  adaptiveCornerCheck_split box_00010111001 true check_000101110010 check_000101110011

private theorem check_0001011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011100 :=
  adaptiveCornerCheck_split box_0001011100 false check_00010111000 check_00010111001

private def box_0001011101 : RayRectangle := box_000101110.half false true

private def pw191 := cornerPower qLo qHi (1908633/33554432:ℚ) (106335470868,106335470875) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (33365913/33554432:ℚ) (9911098430179,9911098430182) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (27451495/33554432:ℚ) (7274728718222,7274728718241) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (8200089/33554432:ℚ) (1071795170967,1071795170986) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw115,pw54,![pw191,pw192,pw193,pw194]⟩

private def pw195 := cornerPower qLo qHi (1139629/33554432:ℚ) (46958221796,46958221801) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (32596909/33554432:ℚ) (9551498660700,9551498660706) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (26123347/33554432:ℚ) (6724827943741,6724827943762) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (9528237/33554432:ℚ) (1359695992125,1359695992147) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw7,pw54,![pw195,pw196,pw197,pw198]⟩

private def pw199 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap24Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw199.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw199 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0001011101 : Fin 3 → ℚ := ![(172069/524288:ℚ), (8067805/16777216:ℚ), (6681/16384:ℚ)]

private def mixed_0001011101 : ℚ := (32283/32768:ℚ)

private def form_0001011101 : CornerBilinear := cornerBilinearOf 1 shift_0001011101 mixed_0001011101

private theorem check_0001011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001011101) (cross:=mixed_0001011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001011101) (ps:=profiles) box_0001011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt36 pt30 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw155,pw20,pw138,pw140] (by decide +kernel) (gx:=gap19Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_000101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101110 :=
  adaptiveCornerCheck_split box_000101110 false check_0001011100 check_0001011101

private def box_000101111 : RayRectangle := box_00010111.half true true

private def box_0001011110 : RayRectangle := box_000101111.half true false

private def box_00010111100 : RayRectangle := box_0001011110.half false false

private theorem check_00010111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010111100 :=
  adaptiveCornerCheck_omitted (r:=box_00010111100) (main:=1) ![⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(78251337374,78251337380),
    (1975308641971,1975308642033),
    (1316872427980,1316872428031)⟩,⟨(799522910413,799522910430),
    (4444444444440,4444444444509),
    (3376097236044,3376097236114)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010111101 : RayRectangle := box_0001011110.half false true

private def box_000101111010 : RayRectangle := box_00010111101.half false false

private def box_0001011110100 : RayRectangle := box_000101111010.half true false

private def box_00010111101000 : RayRectangle := box_0001011110100.half false false

private theorem check_00010111101000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010111101000 :=
  adaptiveCornerCheck_omitted (r:=box_00010111101000) (main:=1) ![⟨(7086352276654,7086352276674),
    (8856253776909,8856253776931),
    (8756226075852,8756226075877)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(99907920551,99907920557),
    (1975308641971,1975308642033),
    (1669361864012,1669361864069)⟩,⟨(1111111111109,1111111111128),
    (4604886430369,4604886430437),
    (4279782806063,4279782806133)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010111101001 : RayRectangle := box_0001011110100.half false true

private def pw200 := cornerPower qLo qHi (51/64:ℚ) (6977617654195,6977617654214) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (106997/2097152:ℚ) (89499176790,89499176796) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (2073077/2097152:ℚ) (9818660511611,9818660511615) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (1695243/2097152:ℚ) (7137608373734,7137608373753) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (532981/2097152:ℚ) (1140451947452,1140451947471) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw200,pw54,![pw201,pw202,pw203,pw204]⟩

private def pw205 := cornerPower qLo qHi (3/64:ℚ) (78251337374,78251337380) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (1371227/33554432:ℚ) (62958855449,62958855454) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (33352795/33554432:ℚ) (9904923167317,9904923167321) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (26940325/33554432:ℚ) (7061199532561,7061199532580) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (8186971/33554432:ℚ) (1069078878359,1069078878378) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw200,pw205,![pw206,pw207,pw208,pw209]⟩

private def pw210 := cornerPower qLo qHi (25/32:ℚ) (6762016379352,6762016379372) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (758973/16777216:ℚ) (73965314777,73965314782) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (16487613/16777216:ℚ) (9727793386628,9727793386633) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (13396803/16777216:ℚ) (7000345669651,7000345669671) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (4428989/16777216:ℚ) (1211249048013,1211249048033) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw210,pw54,![pw211,pw212,pw213,pw214]⟩

private def pw215 := cornerPower qLo qHi (1183379/33554432:ℚ) (49847365399,49847365404) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (33164947/33554432:ℚ) (9816650168270,9816650168274) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (26603885/33554432:ℚ) (6921944693638,6921944693658) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (8523411/33554432:ℚ) (1139543810676,1139543810695) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw210,pw205,![pw215,pw216,pw217,pw218]⟩

private def pw219 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def gap25Cap : ℚ := cornerBlendUpper qHi (-51/64:ℚ) (-25/32:ℚ) pw219.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((-51/64:ℚ):ℝ) ((-25/32:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw219 (B:=(25/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw220 := cornerPower (2-qHi) (2-qLo) (64/3:ℚ) (35613053098947,35613053100112) (by decide +kernel)

private def gap26Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-3/64:ℚ) pw220.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-3/64:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw220 (B:=(3/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00010111101001 : Fin 3 → ℚ := ![(46385/131072:ℚ), (4244097/8388608:ℚ), (235477/262144:ℚ)]

private def mixed_00010111101001 : ℚ := (3079/2048:ℚ)

private def form_00010111101001 : CornerBilinear := cornerBilinearOf 1 shift_00010111101001 mixed_00010111101001

private theorem check_00010111101001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010111101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010111101001) (cross:=mixed_00010111101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010111101001) (ps:=profiles) box_00010111101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt39 pt40 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw199,pw20,pw29,pw190] (by decide +kernel) (gx:=gap25Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private theorem check_0001011110100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011110100 :=
  adaptiveCornerCheck_split box_0001011110100 false check_00010111101000 check_00010111101001

private def box_0001011110101 : RayRectangle := box_000101111010.half true true

private theorem check_0001011110101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011110101 :=
  adaptiveCornerCheck_omitted (r:=box_0001011110101) (main:=1) ![⟨(6977617654195,6977617654214),
    (8856253776909,8856253776931),
    (8655380965571,8655380965596)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(58612799235,58612799240),
    (1669361864012,1669361864069),
    (1316872427980,1316872428031)⟩,⟨(1056582897622,1056582897641),
    (4604886430369,4604886430437),
    (4110497302741,4110497302810)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000101111010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101111010 :=
  adaptiveCornerCheck_split box_000101111010 true check_0001011110100 check_0001011110101

private def box_000101111011 : RayRectangle := box_00010111101.half false true

private def pw221 := cornerPower qLo qHi (863003/33554432:ℚ) (30222162745,30222162749) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (33368859/33554432:ℚ) (9912485446991,9912485446995) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (26399973/33554432:ℚ) (6838043312582,6838043312602) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (8203035/33554432:ℚ) (1072405537333,1072405537353) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw210,pw68,![pw221,pw222,pw223,pw224]⟩

private def pw225 := cornerPower qLo qHi (260831/16777216:ℚ) (13608683675,13608683678) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (16513759/16777216:ℚ) (9752254833576,9752254833581) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (12846369/16777216:ℚ) (6549983934884,6549983934905) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (4455135/16777216:ℚ) (1222601814462,1222601814482) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw7,pw68,![pw225,pw226,pw227,pw228]⟩

private def gap27Cap : ℚ := cornerBlendUpper qHi (-25/32:ℚ) (-3/4:ℚ) pw16.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((-25/32:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw229 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap28Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw229.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw229 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000101111011 : Fin 3 → ℚ := ![(219923/524288:ℚ), (9376151/16777216:ℚ), (793745/524288:ℚ)]

private def mixed_000101111011 : ℚ := (2311/1024:ℚ)

private def form_000101111011 : CornerBilinear := cornerBilinearOf 1 shift_000101111011 mixed_000101111011

private theorem check_000101111011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101111011) (cross:=mixed_000101111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101111011) (ps:=profiles) box_000101111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt42 pt37 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw199,pw20,pw29,pw79] (by decide +kernel) (gx:=gap27Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private theorem check_00010111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010111101 :=
  adaptiveCornerCheck_split box_00010111101 false check_000101111010 check_000101111011

private theorem check_0001011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011110 :=
  adaptiveCornerCheck_split box_0001011110 false check_00010111100 check_00010111101

private def box_0001011111 : RayRectangle := box_000101111.half true true

private def box_00010111110 : RayRectangle := box_0001011111.half false false

private theorem check_00010111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010111110 :=
  adaptiveCornerCheck_omitted (r:=box_00010111110) (main:=1) ![⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(13717421123,13717421127),
    (1316872427980,1316872428031),
    (0,0)⟩,⟨(613537095697,613537095711),
    (4110497302741,4110497302810),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010111111 : RayRectangle := box_0001011111.half false true

private def box_000101111110 : RayRectangle := box_00010111111.half true false

private def box_0001011111100 : RayRectangle := box_000101111110.half false false

private theorem check_0001011111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011111100 :=
  adaptiveCornerCheck_omitted (r:=box_0001011111100) (main:=1) ![⟨(6977617654195,6977617654214),
    (8856253776909,8856253776931),
    (8655380965571,8655380965596)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(26083779124,26083779128),
    (1316872427980,1316872428031),
    (877914951986,877914952028)⟩,⟨(950598675321,950598675339),
    (4444444444440,4444444444509),
    (3936112789734,3936112789804)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001011111101 : RayRectangle := box_000101111110.half false true

private def box_00010111111010 : RayRectangle := box_0001011111101.half false false

private theorem check_00010111111010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010111111010 :=
  adaptiveCornerCheck_omitted (r:=box_00010111111010) (main:=1) ![⟨(6655154858678,6655154858699),
    (8655380965571,8655380965596),
    (8553695213410,8553695213437)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(26083779124,26083779128),
    (1316872427980,1316872428031),
    (877914951986,877914952028)⟩,⟨(1111111111109,1111111111128),
    (4604886430369,4604886430437),
    (4279782806063,4279782806133)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010111111011 : RayRectangle := box_0001011111101.half false true

private def pw230 := cornerPower qLo qHi (49/64:ℚ) (6548922897766,6548922897788) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (688825/33554432:ℚ) (21142304090,21142304094) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (33194681/33554432:ℚ) (9830603251628,9830603251633) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (26049863/33554432:ℚ) (6694870376640,6694870376662) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (8553145/33554432:ℚ) (1145850952637,1145850952657) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw230,pw68,![pw231,pw232,pw233,pw234]⟩

private def pw235 := cornerPower qLo qHi (200865/16777216:ℚ) (8994857720,8994857723) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (16715937/16777216:ℚ) (9942170913902,9942170913905) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (12906335/16777216:ℚ) (6598510110205,6598510110226) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (4133025/16777216:ℚ) (1085491963778,1085491963797) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw230,pw52,![pw235,pw236,pw237,pw238]⟩

private def pw239 := cornerPower qLo qHi (253229/33554432:ℚ) (4328473932,4328473935) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (33283373/33554432:ℚ) (9872266606804,9872266606808) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (25436883/33554432:ℚ) (6446903980238,6446903980260) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (8641837/33554432:ℚ) (1164740390437,1164740390457) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw7,pw52,![pw239,pw240,pw241,pw242]⟩

private def gap29Cap : ℚ := cornerBlendUpper qHi (-49/64:ℚ) (-3/4:ℚ) pw16.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((-49/64:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw243 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap30Cap : ℚ := cornerBlendUpper qHi (-1/32:ℚ) (-1/64:ℚ) pw243.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw243 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00010111111011 : Fin 3 → ℚ := ![(132305/262144:ℚ), (2632435/4194304:ℚ), (889487/262144:ℚ)]

private def mixed_00010111111011 : ℚ := (9331/2048:ℚ)

private def form_00010111111011 : CornerBilinear := cornerBilinearOf 1 shift_00010111111011 mixed_00010111111011

private theorem check_00010111111011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010111111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010111111011) (cross:=mixed_00010111111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010111111011) (ps:=profiles) box_00010111111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt45 pt43 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw229,pw20,pw219,pw190] (by decide +kernel) (gx:=gap29Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private theorem check_0001011111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011111101 :=
  adaptiveCornerCheck_split box_0001011111101 false check_00010111111010 check_00010111111011

private theorem check_000101111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101111110 :=
  adaptiveCornerCheck_split box_000101111110 false check_0001011111100 check_0001011111101

private def box_000101111111 : RayRectangle := box_00010111111.half true true

private theorem check_000101111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101111111 :=
  adaptiveCornerCheck_omitted (r:=box_000101111111) (main:=1) ![⟨(6762016379352,6762016379372),
    (8856253776909,8856253776931),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4572473707,4572473710),
    (877914951986,877914952028),
    (0,0)⟩,⟨(950598675321,950598675339),
    (4604886430369,4604886430437),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00010111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010111111 :=
  adaptiveCornerCheck_split box_00010111111 true check_000101111110 check_000101111111

private theorem check_0001011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011111 :=
  adaptiveCornerCheck_split box_0001011111 false check_00010111110 check_00010111111

private theorem check_000101111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101111 :=
  adaptiveCornerCheck_split box_000101111 true check_0001011110 check_0001011111

private theorem check_00010111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010111 :=
  adaptiveCornerCheck_split box_00010111 true check_000101110 check_000101111

private theorem check_0001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011 :=
  adaptiveCornerCheck_split box_0001011 false check_00010110 check_00010111

private theorem check_000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101 :=
  adaptiveCornerCheck_split box_000101 true check_0001010 check_0001011

private theorem check_00010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010 :=
  adaptiveCornerCheck_split box_00010 true check_000100 check_000101

private def box_00011 : RayRectangle := box_0001.half false true

private def box_000110 : RayRectangle := box_00011.half true false

private def pw244 := cornerPower qLo qHi (2173211/33554432:ℚ) (130628367146,130628367153) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (27339035/33554432:ℚ) (7227549918031,7227549918050) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (22992613/33554432:ℚ) (5493006084733,5493006084758) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (18950427/33554432:ℚ) (4043168506847,4043168506875) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw3,pw17,![pw244,pw245,pw246,pw247]⟩

private def shift_000110 : Fin 3 → ℚ := ![(1267705/4194304:ℚ), (6964853/16777216:ℚ), (-453765/2097152:ℚ)]

private def mixed_000110 : ℚ := (515271/1048576:ℚ)

private def form_000110 : CornerBilinear := cornerBilinearOf 1 shift_000110 mixed_000110

private theorem check_000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000110) (cross:=mixed_000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000110) (ps:=profiles) box_000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt17 pt5 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw55,pw53,pw19,pw16] (by decide +kernel) (gx:=gap2Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_000111 : RayRectangle := box_00011.half true true

private def box_0001110 : RayRectangle := box_000111.half true false

private def pw248 := cornerPower qLo qHi (60339/16777216:ℚ) (1337083775,1337083778) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (14619725/16777216:ℚ) (8039885138683,8039885138698) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (10546099/16777216:ℚ) (4791010232553,4791010232579) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (8328269/16777216:ℚ) (3295411406454,3295411406481) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw248,pw249,pw250,pw251]⟩

private def pw252 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def shift_0001110 : Fin 3 → ℚ := ![(290499/524288:ℚ), (10622025/16777216:ℚ), (1374821/2097152:ℚ)]

private def mixed_0001110 : ℚ := (785779/524288:ℚ)

private def form_0001110 : CornerBilinear := cornerBilinearOf 1 shift_0001110 mixed_0001110

private theorem check_0001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001110) (cross:=mixed_0001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001110) (ps:=profiles) box_0001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt30 pt47 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw114,pw31,pw138,pw252] (by decide +kernel) (gx:=gap2Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_0001111 : RayRectangle := box_000111.half true true

private def box_00011110 : RayRectangle := box_0001111.half false false

private def box_000111100 : RayRectangle := box_00011110.half true false

private def pw253 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (120679/4194304:ℚ) (36101736122,36101736126) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (3790695/4194304:ℚ) (8518341838430,8518341838442) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (3025049/4194304:ℚ) (5957310674805,5957310674829) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (1693543/4194304:ℚ) (2375422371714,2375422371740) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw253,pw15,![pw254,pw255,pw256,pw257]⟩

private def pw258 := cornerPower qLo qHi (13999/33554432:ℚ) (43992324,43992327) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (31443281/33554432:ℚ) (9021300164751,9021300164760) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (23082671/33554432:ℚ) (5527145809297,5527145809322) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (12568913/33554432:ℚ) (2109061771765,2109061771790) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw253,pw54,![pw258,pw259,pw260,pw261]⟩

private def gap31Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-5/8:ℚ) pw99.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw99 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000111100 : Fin 3 → ℚ := ![(1359877/2097152:ℚ), (12097411/16777216:ℚ), (1075455/524288:ℚ)]

private def mixed_000111100 : ℚ := (416353/131072:ℚ)

private def form_000111100 : CornerBilinear := cornerBilinearOf 1 shift_000111100 mixed_000111100

private theorem check_000111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000111100) (cross:=mixed_000111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000111100) (ps:=profiles) box_000111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt37 pt49 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw174,pw20,pw29,pw94] (by decide +kernel) (gx:=gap31Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_000111101 : RayRectangle := box_00011110.half true true

private def box_0001111010 : RayRectangle := box_000111101.half false false

private def box_00011110100 : RayRectangle := box_0001111010.half true false

private def pw262 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (110613/8388608:ℚ) (10482256526,10482256529) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (7974933/8388608:ℚ) (9229744840442,9229744840450) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (6180843/8388608:ℚ) (6162644361689,6162644361712) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (2732053/8388608:ℚ) (1689682216005,1689682216028) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw262,pw54,![pw263,pw264,pw265,pw266]⟩

private def pw267 := cornerPower qLo qHi (5601/33554432:ℚ) (10299804,10299807) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (32511457/33554432:ℚ) (9511843192116,9511843192122) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (24111647/33554432:ℚ) (5922722755092,5922722755116) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (10491361/33554432:ℚ) (1583885591488,1583885591510) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw262,pw68,![pw267,pw268,pw269,pw270]⟩

private def pw271 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def gap32Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-11/16:ℚ) pw271.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-11/16:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw271 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00011110100 : Fin 3 → ℚ := ![(713631/1048576:ℚ), (12661571/16777216:ℚ), (2079713/524288:ℚ)]

private def mixed_00011110100 : ℚ := (45279/8192:ℚ)

private def form_00011110100 : CornerBilinear := cornerBilinearOf 1 shift_00011110100 mixed_00011110100

private theorem check_00011110100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011110100) (cross:=mixed_00011110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011110100) (ps:=profiles) box_00011110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt43 pt51 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw199,pw20,pw219,pw140] (by decide +kernel) (gx:=gap32Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private def box_00011110101 : RayRectangle := box_0001111010.half true true

private def box_000111101010 : RayRectangle := box_00011110101.half true false

private def pw272 := cornerPower qLo qHi (67881/16777216:ℚ) (1611497538,1611497541) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (16447191/16777216:ℚ) (9690020366723,9690020366728) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (11864361/16777216:ℚ) (5774334076471,5774334076495) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (5174999/16777216:ℚ) (1550193452396,1550193452419) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw262,pw52,![pw272,pw273,pw274,pw275]⟩

private def shift_000111101010 : Fin 3 → ℚ := ![(786655/1048576:ℚ), (851185/1048576:ℚ), (1518551/262144:ℚ)]

private def mixed_000111101010 : ℚ := (63535/8192:ℚ)

private def form_000111101010 : CornerBilinear := cornerBilinearOf 1 shift_000111101010 mixed_000111101010

private theorem check_000111101010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000111101010) (cross:=mixed_000111101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000111101010) (ps:=profiles) box_000111101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt46 pt52 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw229,pw20,pw219,pw140] (by decide +kernel) (gx:=gap32Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private def box_000111101011 : RayRectangle := box_00011110101.half true true

private def box_0001111010110 : RayRectangle := box_000111101011.half false false

private def box_00011110101100 : RayRectangle := box_0001111010110.half true false

private def pw276 := cornerPower qLo qHi (137307/33554432:ℚ) (1640661047,1640661050) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (33429595/33554432:ℚ) (9941096738604,9941096738607) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (25290661/33554432:ℚ) (6388264833613,6388264833636) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (8525915/33554432:ℚ) (1140074460745,1140074460765) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw7,pw154,![pw276,pw277,pw278,pw279]⟩

private def pw280 := cornerPower qLo qHi (23/32:ℚ) (5924903518724,5924903518747) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (10805/16777216:ℚ) (87545511,87545514) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (16525877/16777216:ℚ) (9763599774277,9763599774281) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (12309963/16777216:ℚ) (6121825585436,6121825585459) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (4729397/16777216:ℚ) (1344023103523,1344023103544) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw280,pw52,![pw281,pw282,pw283,pw284]⟩

private def pw285 := cornerPower qLo qHi (4845/8388608:ℚ) (73665405,73665408) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (8318227/8388608:ℚ) (9867347255644,9867347255648) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (6099693/8388608:ℚ) (6034896710473,6034896710496) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (2354451/8388608:ℚ) (1334803404614,1334803404635) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw280,pw154,![pw285,pw286,pw287,pw288]⟩

private def pw289 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def gap33Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-23/32:ℚ) pw289.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-23/32:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw289 (B:=(23/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw290 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def pw291 := cornerPower (2-qHi) (2-qLo) (128:ℚ) (74915409236218,74915409240096) (by decide +kernel)

private def gap34Cap : ℚ := cornerBlendUpper qHi (-1/64:ℚ) (-1/128:ℚ) pw291.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((-1/128:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw291 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00011110101100 : Fin 3 → ℚ := ![(442533/524288:ℚ), (14836481/16777216:ℚ), (906759/65536:ℚ)]

private def mixed_00011110101100 : ℚ := (18733/1024:ℚ)

private def form_00011110101100 : CornerBilinear := cornerBilinearOf 1 shift_00011110101100 mixed_00011110101100

private theorem check_00011110101100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011110101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011110101100) (cross:=mixed_00011110101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011110101100) (ps:=profiles) box_00011110101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt54 pt55 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw229,pw20,pw219,pw79] (by decide +kernel) (gx:=gap33Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private def box_00011110101101 : RayRectangle := box_0001111010110.half true true

private def box_000111101011010 : RayRectangle := box_00011110101101.half true false

private def pw292 := cornerPower qLo qHi (86551/33554432:ℚ) (789513844,789513847) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (33509911/33554432:ℚ) (9978978417377,9978978417380) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (25210345/33554432:ℚ) (6356140062639,6356140062661) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (8475159/33554432:ℚ) (1129336022396,1129336022415) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw7,pw290,![pw292,pw293,pw294,pw295]⟩

private def pw296 := cornerPower qLo qHi (14197/8388608:ℚ) (404843358,404843361) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (8341643/8388608:ℚ) (9911408690110,9911408690113) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (6076277/8388608:ℚ) (5998218730827,5998218730850) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (2345099/8388608:ℚ) (1326409847966,1326409847987) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw280,pw290,![pw296,pw297,pw298,pw299]⟩

private def pw300 := cornerPower qLo qHi (1/512:ℚ) (508052633,508052636) (by decide +kernel)

private def pw301 := cornerPower (2-qHi) (2-qLo) (256:ℚ) (99887212314924,99887212320832) (by decide +kernel)

private def gap35Cap : ℚ := cornerBlendUpper qHi (-1/128:ℚ) (-1/256:ℚ) pw301.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((-1/128:ℚ):ℝ) ((-1/256:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw301 (B:=(1/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000111101011010 : Fin 3 → ℚ := ![(394297/524288:ℚ), (13693227/16777216:ℚ), (83783/16384:ℚ)]

private def mixed_000111101011010 : ℚ := (3337/512:ℚ)

private def form_000111101011010 : CornerBilinear := cornerBilinearOf 1 shift_000111101011010 mixed_000111101011010

private theorem check_000111101011010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111101011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000111101011010) (cross:=mixed_000111101011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000111101011010) (ps:=profiles) box_000111101011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt54 pt57 pt56 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw229,pw20,pw219,pw190] (by decide +kernel) (gx:=gap33Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private def box_000111101011011 : RayRectangle := box_00011110101101.half true true

private def box_0001111010110110 : RayRectangle := box_000111101011011.half false false

private theorem check_0001111010110110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001111010110110 :=
  adaptiveCornerCheck_omitted (r:=box_0001111010110110) (main:=1) ![⟨(6234031151745,6234031151768),
    (8451144436577,8451144436606),
    (8347703019937,8347703019968)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(508052633,508052636),
    (390184423104,390184423130),
    (0,0)⟩,⟨(1180684645939,1180684645959),
    (4644379400302,4644379400370),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001111010110111 : RayRectangle := box_000111101011011.half false true

private def box_00011110101101110 : RayRectangle := box_0001111010110111.half true false

private def pw302 := cornerPower qLo qHi (47/64:ℚ) (6130344405266,6130344405289) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (3637/33554432:ℚ) (5195330,5195333) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (33426997/33554432:ℚ) (9939872259294,9939872259297) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (24768971/33554432:ℚ) (6180669054285,6180669054308) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (8916533/33554432:ℚ) (1223964152369,1223964152390) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw302,pw290,![pw303,pw304,pw305,pw306]⟩

private def pw307 := cornerPower qLo qHi (565/16777216:ℚ) (814672,814675) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (16743883/16777216:ℚ) (9968528243267,9968528243270) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (12354101/16777216:ℚ) (6156652165541,6156652165564) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (4455883/16777216:ℚ) (1222927175903,1222927175923) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw302,pw300,![pw307,pw308,pw309,pw310]⟩

private def pw311 := cornerPower qLo qHi (39607/16777216:ℚ) (686097775,686097778) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (16704841/16777216:ℚ) (9931712842439,9931712842442) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (12130999/16777216:ℚ) (5981364988756,5981364988780) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (4678985/16777216:ℚ) (1321387306978,1321387306999) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw280,pw300,![pw311,pw312,pw313,pw314]⟩

private def gap36Cap : ℚ := cornerBlendUpper qHi (-47/64:ℚ) (-23/32:ℚ) pw289.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((-47/64:ℚ):ℝ) ((-23/32:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw289 (B:=(23/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw315 := cornerPower qLo qHi (1/1024:ℚ) (169350877,169350880) (by decide +kernel)

private def pw316 := cornerPower (2-qHi) (2-qLo) (512:ℚ) (133182949753187,133182949762048) (by decide +kernel)

private def gap37Cap : ℚ := cornerBlendUpper qHi (-1/256:ℚ) (-1/512:ℚ) pw316.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((-1/256:ℚ):ℝ) ((-1/512:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw316 (B:=(1/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00011110101101110 : Fin 3 → ℚ := ![(166401/262144:ℚ), (6135699/8388608:ℚ), (-200493/8192:ℚ)]

private def mixed_00011110101101110 : ℚ := (-17659/512:ℚ)

private def form_00011110101101110 : CornerBilinear := cornerBilinearOf 1 shift_00011110101101110 mixed_00011110101101110

private theorem check_00011110101101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011110101101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011110101101110) (cross:=mixed_00011110101101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011110101101110) (ps:=profiles) box_00011110101101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt59 pt60 pt58 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw229,pw20,pw16,pw190] (by decide +kernel) (gx:=gap36Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private def box_00011110101101111 : RayRectangle := box_0001111010110111.half true true

private def box_000111101011011110 : RayRectangle := box_00011110101101111.half false false

private theorem check_000111101011011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111101011011110 :=
  adaptiveCornerCheck_omitted (r:=box_000111101011011110) (main:=1) ![⟨(6078742072262,6078742072285),
    (8347703019937,8347703019968),
    (8295639958026,8295639958057)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(169350877,169350880),
    (260122948735,260122948755),
    (0,0)⟩,⟨(1259001639163,1259001639183),
    (4703176262341,4703176262409),
    (4604886430369,4604886430437)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000111101011011111 : RayRectangle := box_00011110101101111.half false true

private def pw317 := cornerPower qLo qHi (93/128:ℚ) (6027300907003,6027300907026) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (7759/8388608:ℚ) (155384391,155384394) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (8364465/8388608:ℚ) (9954422085979,9954422085982) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (6118991/8388608:ℚ) (6065186389223,6065186389246) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (2286001/8388608:ℚ) (1273822160840,1273822160861) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw317,pw300,![pw318,pw319,pw320,pw321]⟩

private def pw322 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (25181/16777216:ℚ) (334676725,334676728) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (16752035/16777216:ℚ) (9976221670668,9976221670672) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (12214877/16777216:ℚ) (6047047137784,6047047137808) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (4562339/16777216:ℚ) (1269557694089,1269557694109) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw317,pw322,![pw323,pw324,pw325,pw326]⟩

private def pw327 := cornerPower qLo qHi (103497/33554432:ℚ) (1048192570,1048192573) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (33450935/33554432:ℚ) (9951156731237,9951156731241) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (24220745/33554432:ℚ) (5965253629324,5965253629348) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (9333687/33554432:ℚ) (1315956805230,1315956805251) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw280,pw322,![pw327,pw328,pw329,pw330]⟩

private def gap38Cap : ℚ := cornerBlendUpper qHi (-93/128:ℚ) (-23/32:ℚ) pw289.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((-93/128:ℚ):ℝ) ((-23/32:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw289 (B:=(23/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap39Cap : ℚ := 4*(pw315.cert.values.hi)

private theorem gap39 : MomentBlendGap criticalQ ((-1/512:ℚ):ℝ) ((0:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_uniform pw315 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_000111101011011111 : Fin 3 → ℚ := ![(77937/131072:ℚ), (11785299/16777216:ℚ), (-447559/32768:ℚ)]

private def mixed_000111101011011111 : ℚ := (-4957/256:ℚ)

private def form_000111101011011111 : CornerBilinear := cornerBilinearOf 1 shift_000111101011011111 mixed_000111101011011111

private theorem check_000111101011011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111101011011111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000111101011011111) (cross:=mixed_000111101011011111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000111101011011111) (ps:=profiles) box_000111101011011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt62 pt63 pt61 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw229,pw20,pw16,pw190] (by decide +kernel) (gx:=gap38Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel) hx hy)

private theorem check_00011110101101111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011110101101111 :=
  adaptiveCornerCheck_split box_00011110101101111 false check_000111101011011110 check_000111101011011111

private theorem check_0001111010110111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001111010110111 :=
  adaptiveCornerCheck_split box_0001111010110111 true check_00011110101101110 check_00011110101101111

private theorem check_000111101011011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111101011011 :=
  adaptiveCornerCheck_split box_000111101011011 false check_0001111010110110 check_0001111010110111

private theorem check_00011110101101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011110101101 :=
  adaptiveCornerCheck_split box_00011110101101 true check_000111101011010 check_000111101011011

private theorem check_0001111010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001111010110 :=
  adaptiveCornerCheck_split box_0001111010110 true check_00011110101100 check_00011110101101

private def box_0001111010111 : RayRectangle := box_000111101011.half false true

private def pw331 := cornerPower qLo qHi (191721/16777216:ℚ) (8354553452,8354553456) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (16585495/16777216:ℚ) (9819485335865,9819485335869) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (11726057/16777216:ℚ) (5668011466010,5668011466035) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (5051159/16777216:ℚ) (1491809305629,1491809305651) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw262,pw322,![pw331,pw332,pw333,pw334]⟩

private def gap40Cap : ℚ := cornerBlendUpper qHi (-23/32:ℚ) (-11/16:ℚ) pw271.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((-23/32:ℚ):ℝ) ((-11/16:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw271 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap41Cap : ℚ := 4*(pw154.cert.values.hi)

private theorem gap41 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((0:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_uniform pw154 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0001111010111 : Fin 3 → ℚ := ![(244343/524288:ℚ), (1279373/2097152:ℚ), (-1341071/131072:ℚ)]

private def mixed_0001111010111 : ℚ := (-122573/8192:ℚ)

private def form_0001111010111 : CornerBilinear := cornerBilinearOf 1 shift_0001111010111 mixed_0001111010111

private theorem check_0001111010111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001111010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001111010111) (cross:=mixed_0001111010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001111010111) (ps:=profiles) box_0001111010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt55 pt64 pt53 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw229,pw20,pw16,pw79] (by decide +kernel) (gx:=gap40Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel) hx hy)

private theorem check_000111101011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111101011 :=
  adaptiveCornerCheck_split box_000111101011 false check_0001111010110 check_0001111010111

private theorem check_00011110101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011110101 :=
  adaptiveCornerCheck_split box_00011110101 true check_000111101010 check_000111101011

private theorem check_0001111010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001111010 :=
  adaptiveCornerCheck_split box_0001111010 true check_00011110100 check_00011110101

private def box_0001111011 : RayRectangle := box_000111101.half false true

private def pw335 := cornerPower qLo qHi (546887/16777216:ℚ) (43998960440,43998960445) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (16230329/16777216:ℚ) (9488297913021,9488297913027) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (11032647/16777216:ℚ) (5146039931411,5146039931437) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (5744569/16777216:ℚ) (1829192778358,1829192778382) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw253,pw322,![pw335,pw336,pw337,pw338]⟩

private def gap42Cap : ℚ := cornerBlendUpper qHi (-11/16:ℚ) (-5/8:ℚ) pw99.cert.values.hi

private theorem gap42 : MomentBlendGap criticalQ ((-11/16:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_separated pw99 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap43Cap : ℚ := 4*(pw68.cert.values.hi)

private theorem gap43 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_uniform pw68 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0001111011 : Fin 3 → ℚ := ![(84561/262144:ℚ), (4290061/8388608:ℚ), (-2570009/1048576:ℚ)]

private def mixed_0001111011 : ℚ := (-253881/65536:ℚ)

private def form_0001111011 : CornerBilinear := cornerBilinearOf 1 shift_0001111011 mixed_0001111011

private theorem check_0001111011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001111011) (cross:=mixed_0001111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001111011) (ps:=profiles) box_0001111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt51 pt65 pt50 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw199,pw20,pw16,pw55] (by decide +kernel) (gx:=gap42Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel) hx hy)

private theorem check_000111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111101 :=
  adaptiveCornerCheck_split box_000111101 false check_0001111010 check_0001111011

private theorem check_00011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011110 :=
  adaptiveCornerCheck_split box_00011110 true check_000111100 check_000111101

private def box_00011111 : RayRectangle := box_0001111.half false true

private def pw339 := cornerPower qLo qHi (2773897/33554432:ℚ) (192320329852,192320329860) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (30780535/33554432:ℚ) (8721788422328,8721788422339) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (19551113/33554432:ℚ) (4248171327218,4248171327245) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (14003319/33554432:ℚ) (2503091701629,2503091701655) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw3,pw322,![pw339,pw340,pw341,pw342]⟩

private def gap44Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw18.cert.values.hi

private theorem gap44 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap45Cap : ℚ := 4*(pw54.cert.values.hi)

private theorem gap45 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_uniform pw54 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_00011111 : Fin 3 → ℚ := ![(417029/2097152:ℚ), (7282827/16777216:ℚ), (-2932119/2097152:ℚ)]

private def mixed_00011111 : ℚ := (-594013/262144:ℚ)

private def form_00011111 : CornerBilinear := cornerBilinearOf 1 shift_00011111 mixed_00011111

private theorem check_00011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011111) (cross:=mixed_00011111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011111) (ps:=profiles) box_00011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt66 pt48 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw174,pw31,pw16,pw18] (by decide +kernel) (gx:=gap44Cap) (gy:=gap45Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel) hx hy)

private theorem check_0001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001111 :=
  adaptiveCornerCheck_split box_0001111 false check_00011110 check_00011111

private theorem check_000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111 :=
  adaptiveCornerCheck_split box_000111 true check_0001110 check_0001111

private theorem check_00011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011 :=
  adaptiveCornerCheck_split box_00011 true check_000110 check_000111

private theorem check_0001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001 :=
  adaptiveCornerCheck_split box_0001 false check_00010 check_00011

private theorem check_000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_split box_000 true check_0000 check_0001

def weights : Fin 6 → Fin 4 → ℚ := ![![(109/800:ℚ), (499/1200:ℚ), (43/96:ℚ), (0:ℚ)], ![(10791/80000:ℚ), (16467/40000:ℚ), (1419/3200:ℚ), (1/100:ℚ)], ![(109/800:ℚ), (63/160:ℚ), (47/100:ℚ), (0:ℚ)], ![(10791/80000:ℚ), (6237/16000:ℚ), (4653/10000:ℚ), (1/100:ℚ)], ![(137/1200:ℚ), (499/1200:ℚ), (47/100:ℚ), (0:ℚ)], ![(4521/40000:ℚ), (16467/40000:ℚ), (4653/10000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(43/96:ℚ), (499/1200:ℚ), (109/800:ℚ)], ![(2714047357591/6144000000000:ℚ), (158976866587051/384000000000000:ℚ), (110790347127023/768000000000000:ℚ)], ![(47/100:ℚ), (63/160:ℚ), (109/800:ℚ)], ![(44224507480499/96000000000000:ℚ), (60636422302211/153600000000000:ℚ), (111021828644953/768000000000000:ℚ)], ![(47/100:ℚ), (499/1200:ℚ), (137/1200:ℚ)], ![(11084056014343/24000000000000:ℚ), (39884868413377/96000000000000:ℚ), (11778907529251/96000000000000:ℚ)]]

theorem verified (x y : ℝ) (hx : ((-1:ℚ):ℝ)≤x ∧ x≤((-1/2:ℚ):ℝ)) (hy : ((-1:ℚ):ℝ)≤y ∧ y≤((0:ℚ):ℝ)) :
    ∃ h, ∀ j : Fin 6, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 1 x y) h := by
  have hX : box_000.horizontal.Contains x := hx
  have hY : box_000.vertical.Contains y := hy
  obtain ⟨h,H⟩ := check_000 x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaExplicitZeroBox010010Ray1PackedKeep75_1P0
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaExplicitZeroBox010010Ray1PackedKeep75_1P1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(109/800:ℚ), (499/1200:ℚ), (43/96:ℚ), (0:ℚ)],![(43/96:ℚ), (499/1200:ℚ), (109/800:ℚ)]⟩,
  ⟨![(10791/80000:ℚ), (16467/40000:ℚ), (1419/3200:ℚ), (1/100:ℚ)],![(2714047357591/6144000000000:ℚ), (158976866587051/384000000000000:ℚ), (110790347127023/768000000000000:ℚ)]⟩,
  ⟨![(109/800:ℚ), (63/160:ℚ), (47/100:ℚ), (0:ℚ)],![(47/100:ℚ), (63/160:ℚ), (109/800:ℚ)]⟩,
  ⟨![(10791/80000:ℚ), (6237/16000:ℚ), (4653/10000:ℚ), (1/100:ℚ)],![(44224507480499/96000000000000:ℚ), (60636422302211/153600000000000:ℚ), (111021828644953/768000000000000:ℚ)]⟩,
  ⟨![(137/1200:ℚ), (499/1200:ℚ), (47/100:ℚ), (0:ℚ)],![(47/100:ℚ), (499/1200:ℚ), (137/1200:ℚ)]⟩,
  ⟨![(4521/40000:ℚ), (16467/40000:ℚ), (4653/10000:ℚ), (1/100:ℚ)],![(11084056014343/24000000000000:ℚ), (39884868413377/96000000000000:ℚ), (11778907529251/96000000000000:ℚ)]⟩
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

private theorem qloStrict : 1 < qLo := by norm_num [qLo]

private theorem hOmitted : rayProfiles.Forall RayProfile.OmittedCoherent := by decide +kernel

private def box_01 : RayRectangle := ⟨⟨(-1/2:ℚ),(0:ℚ)⟩,⟨(-1:ℚ),(1:ℚ)⟩⟩

private def box_010 : RayRectangle := box_01.half true false

private def box_0100 : RayRectangle := box_010.half false false

private def box_01000 : RayRectangle := box_0100.half true false

private def pw0 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (22034301/33554432:ℚ) (5134588294944,5134588294970) (by decide +kernel)

private def pw3 := cornerPower qLo qHi (28297347/33554432:ℚ) (7633191601609,7633191601626) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (38811517/33554432:ℚ) (12594665310052,12594665310074) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw1,![pw2,pw2,pw3,pw4]⟩

private def pw5 := cornerPower qLo qHi (8305587/33554432:ℚ) (1093732548370,1093732548389) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (25082803/33554432:ℚ) (6305248787446,6305248787468) (by decide +kernel)

private def pw7 := cornerPower qLo qHi (25248845/33554432:ℚ) (6371531822882,6371531822904) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw5,pw6,pw7,pw6]⟩

private def pw8 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (18274731/33554432:ℚ) (3817070151742,3817070151770) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (23668309/33554432:ℚ) (5751050305486,5751050305511) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (43440555/33554432:ℚ) (15057274584760,15057274584804) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw8,pw1,![pw9,pw9,pw10,pw11]⟩

private def pw12 := cornerPower qLo qHi (2267943/16777216:ℚ) (419303501897,419303501909) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (10656551/16777216:ℚ) (4870782920637,4870782920663) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (10314969/16777216:ℚ) (4625658333707,4625658333734) (by decide +kernel)

private def pw15 := cornerPower qLo qHi (14850855/16777216:ℚ) (8242273316610,8242273316624) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw8,pw0,![pw12,pw13,pw14,pw15]⟩

private def pw16 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw17 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw17.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw18 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap1Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw18.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw19 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def pw20 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def pw21 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw22 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (by decide +kernel)

private def shift_01000 : Fin 3 → ℚ := ![(51809/524288:ℚ), (3794425/16777216:ℚ), (-335023/524288:ℚ)]

private def mixed_01000 : ℚ := (-10131/2097152:ℚ)

private def form_01000 : CornerBilinear := cornerBilinearOf 1 shift_01000 mixed_01000

private theorem check_01000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01000) (cross:=mixed_01000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01000) (ps:=profiles) box_01000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw19,pw20,pw21,pw22] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_01001 : RayRectangle := box_0100.half true true

private def pw23 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (2773897/33554432:ℚ) (192320329852,192320329860) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (30780535/33554432:ℚ) (8721788422328,8721788422339) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (19551113/33554432:ℚ) (4248171327218,4248171327245) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (14003319/33554432:ℚ) (2503091701629,2503091701655) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw23,![pw24,pw25,pw26,pw27]⟩

private def pw28 := cornerPower qLo qHi (3309175/16777216:ℚ) (763134664649,763134664666) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (13468041/16777216:ℚ) (7059436957301,7059436957320) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (7503479/16777216:ℚ) (2793337447294,2793337447321) (by decide +kernel)

private def pw31 := cornerPower qLo qHi (9273737/16777216:ℚ) (3907755999626,3907755999653) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw8,pw23,![pw28,pw29,pw30,pw31]⟩

private def gap2Cap : ℚ := 4*(pw8.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw8 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw32 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw33 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def pw34 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def shift_01001 : Fin 3 → ℚ := ![(349851/4194304:ℚ), (6314413/16777216:ℚ), (-710095/2097152:ℚ)]

private def mixed_01001 : ℚ := (-73/2048:ℚ)

private def form_01001 : CornerBilinear := cornerBilinearOf 1 shift_01001 mixed_01001

private theorem check_01001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01001) (cross:=mixed_01001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01001) (ps:=profiles) box_01001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt3 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw32,pw33,pw34] (by decide +kernel) (gx:=gap0Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private theorem check_0100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0100 :=
  adaptiveCornerCheck_split box_0100 true check_01000 check_01001

private def box_0101 : RayRectangle := box_010.half false true

private def pw35 := cornerPower qLo qHi (14527789/33554432:ℚ) (2653299648944,2653299648971) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (19026643/33554432:ℚ) (4068971986210,4068971986238) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (48082221/33554432:ℚ) (17685853683624,17685853683695) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw23,pw1,![pw35,pw35,pw36,pw37]⟩

private def pw38 := cornerPower qLo qHi (11174853/33554432:ℚ) (1750522152235,1750522152259) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (22379579/33554432:ℚ) (5262696185925,5262696185950) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw23,pw23,![pw38,pw39,pw38,pw39]⟩

private def gap3Cap : ℚ := 4*(pw16.cert.values.hi)

private theorem gap3 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_uniform pw16 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap4Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw40 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def pw41 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw42 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def pw43 := cornerPower (2-qHi) (2-qLo) (16/23:ℚ) (8601750288023,8601750288059) (by decide +kernel)

private def shift_0101 : Fin 3 → ℚ := ![(-362199/4194304:ℚ), (5602363/16777216:ℚ), (-4462713/8388608:ℚ)]

private def mixed_0101 : ℚ := (-809561/4194304:ℚ)

private def form_0101 : CornerBilinear := cornerBilinearOf 1 shift_0101 mixed_0101

private theorem check_0101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101) (cross:=mixed_0101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101) (ps:=profiles) box_0101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt5 pt6 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw40,pw41,pw42,pw43] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private theorem check_010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_split box_010 false check_0100 check_0101

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def box_011000 : RayRectangle := box_01100.half true false

private def box_0110000 : RayRectangle := box_011000.half false false

private def box_01100000 : RayRectangle := box_0110000.half true false

private def pw44 := cornerPower qLo qHi (5946175/33554432:ℚ) (643993281093,643993281108) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (31802561/33554432:ℚ) (9185223210171,9185223210179) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (18529087/33554432:ℚ) (3901617721313,3901617721341) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (10831041/33554432:ℚ) (1665931360409,1665931360432) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw0,pw16,![pw44,pw45,pw46,pw47]⟩

private def pw48 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (1159121/8388608:ℚ) (434138046708,434138046720) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (7229487/8388608:ℚ) (7900221856077,7900221856092) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (4304849/8388608:ℚ) (3473646980090,3473646980118) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (4083759/8388608:ℚ) (3195166522866,3195166522894) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw48,pw23,![pw49,pw50,pw51,pw52]⟩

private def pw53 := cornerPower qLo qHi (1989037/8388608:ℚ) (1021701151954,1021701151973) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (7448147/8388608:ℚ) (8282279914720,8282279914734) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (4086189/8388608:ℚ) (3198180460274,3198180460301) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (3253843/8388608:ℚ) (2229028046374,2229028046400) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw48,pw16,![pw53,pw54,pw55,pw56]⟩

private def pw57 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw58 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-3/8:ℚ) pw58.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw58 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap6Cap : ℚ := 4*(pw57.cert.values.hi)

private theorem gap6 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_uniform pw57 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw59 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw60 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def shift_01100000 : Fin 3 → ℚ := ![(234565/2097152:ℚ), (6552971/16777216:ℚ), (-832335/1048576:ℚ)]

private def mixed_01100000 : ℚ := (-73693/131072:ℚ)

private def form_01100000 : CornerBilinear := cornerBilinearOf 1 shift_01100000 mixed_01100000

private theorem check_01100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100000) (cross:=mixed_01100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100000) (ps:=profiles) box_01100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt8 pt9 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw59,pw60,pw18] (by decide +kernel) (gx:=gap5Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_01100001 : RayRectangle := box_0110000.half true true

private def pw61 := cornerPower qLo qHi (9297969/33554432:ℚ) (1307984059639,1307984059660) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (32645071/33554432:ℚ) (9573875884316,9573875884322) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (17686577/33554432:ℚ) (3624200837741,3624200837769) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (7479247/33554432:ℚ) (926351055333,926351055351) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw0,pw8,![pw61,pw62,pw63,pw64]⟩

private def pw65 := cornerPower qLo qHi (11400231/33554432:ℚ) (1806808563830,1806808563854) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (30542809/33554432:ℚ) (8615265796597,8615265796609) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (15594535/33554432:ℚ) (2968658226792,2968658226819) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (9571289/33554432:ℚ) (1369446220509,1369446220530) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw48,pw8,![pw65,pw66,pw67,pw68]⟩

private def pw69 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap7Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw69.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw69 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw70 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def pw71 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw72 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def shift_01100001 : Fin 3 → ℚ := ![(44867/524288:ℚ), (6512099/16777216:ℚ), (-811899/1048576:ℚ)]

private def mixed_01100001 : ℚ := (-92289/262144:ℚ)

private def form_01100001 : CornerBilinear := cornerBilinearOf 1 shift_01100001 mixed_01100001

private theorem check_01100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100001) (cross:=mixed_01100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100001) (ps:=profiles) box_01100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt11 pt10 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw71,pw40,pw72] (by decide +kernel) (gx:=gap5Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private theorem check_0110000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110000 :=
  adaptiveCornerCheck_split box_0110000 true check_01100000 check_01100001

private def box_0110001 : RayRectangle := box_011000.half false true

private def pw73 := cornerPower qLo qHi (1696013/4194304:ℚ) (2380915828882,2380915828908) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (3546867/4194304:ℚ) (7666390800533,7666390800550) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (1449715/4194304:ℚ) (1856668310861,1856668310885) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw8,pw8,![pw73,pw74,pw73,pw75]⟩

private def gap8Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-1/4:ℚ) pw17.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap9Cap : ℚ := 4*(pw16.cert.values.hi)

private theorem gap9 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_uniform pw16 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw76 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def shift_0110001 : Fin 3 → ℚ := ![(57643/1048576:ℚ), (3097567/8388608:ℚ), (-390933/524288:ℚ)]

private def mixed_0110001 : ℚ := (-186007/524288:ℚ)

private def form_0110001 : CornerBilinear := cornerBilinearOf 1 shift_0110001 mixed_0110001

private theorem check_0110001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110001) (cross:=mixed_0110001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110001) (ps:=profiles) box_0110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt12 pt5 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw72,pw32,pw76,pw40] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_011000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000 :=
  adaptiveCornerCheck_split box_011000 false check_0110000 check_0110001

private def box_011001 : RayRectangle := box_01100.half true true

private def box_0110010 : RayRectangle := box_011001.half false false

private theorem check_0110010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110010 :=
  adaptiveCornerCheck_omitted (r:=box_0110010) (main:=1) ![⟨(2697513854924,2697513854951),
    (6666666666663,6666666666715),
    (5634096291049,5634096291111)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(704262036380,704262036395),
    (5634096291049,5634096291111),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0110011 : RayRectangle := box_011001.half false true

private def pw77 := cornerPower qLo qHi (9253973/16777216:ℚ) (3894564455733,3894564455761) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (15911851/16777216:ℚ) (9194902791241,9194902791249) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (7156821/16777216:ℚ) (2591578006292,2591578006318) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (1231787/16777216:ℚ) (159353074833,159353074841) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw48,pw0,![pw77,pw78,pw79,pw80]⟩

private def pw81 := cornerPower qLo qHi (20787557/33554432:ℚ) (4681798226451,4681798226478) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (29544091/33554432:ℚ) (8173055480135,8173055480149) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (12398949/33554432:ℚ) (2064037863602,2064037863627) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (4378267/33554432:ℚ) (396445636873,396445636884) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw8,pw0,![pw81,pw82,pw83,pw84]⟩

private def gap10Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw17.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw85 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def pw86 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def shift_0110011 : Fin 3 → ℚ := ![(41017/2097152:ℚ), (6316295/16777216:ℚ), (-3248625/4194304:ℚ)]

private def mixed_0110011 : ℚ := (-55869/262144:ℚ)

private def form_0110011 : CornerBilinear := cornerBilinearOf 1 shift_0110011 mixed_0110011

private theorem check_0110011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110011) (cross:=mixed_0110011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110011) (ps:=profiles) box_0110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt14 pt13 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw85,pw59,pw86,pw58] (by decide +kernel) (gx:=gap8Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_011001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011001 :=
  adaptiveCornerCheck_split box_011001 false check_0110010 check_0110011

private theorem check_01100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_split box_01100 true check_011000 check_011001

private def box_01101 : RayRectangle := box_0110.half true true

private theorem check_01101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01101 :=
  adaptiveCornerCheck_omitted (r:=box_01101) (main:=1) ![⟨(2112786109142,2112786109167),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(370370370368,370370370380),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def box_01110 : RayRectangle := box_0111.half true false

private def pw87 := cornerPower qLo qHi (3189599/4194304:ℚ) (6479033236944,6479033236966) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (3101857/4194304:ℚ) (6198826403290,6198826403313) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (1092447/4194304:ℚ) (1185688361887,1185688361907) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (1004705/4194304:ℚ) (1038337280705,1038337280724) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw23,pw0,![pw87,pw88,pw89,pw90]⟩

private def gap11Cap : ℚ := 4*(pw8.cert.values.hi)

private theorem gap11 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_uniform pw8 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01110 : Fin 3 → ℚ := ![(-362199/4194304:ℚ), (5602363/16777216:ℚ), (-5953331/8388608:ℚ)]

private def mixed_01110 : ℚ := (-43183/524288:ℚ)

private def form_01110 : CornerBilinear := cornerBilinearOf 1 shift_01110 mixed_01110

private theorem check_01110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01110) (cross:=mixed_01110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01110) (ps:=profiles) box_01110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt15 pt7 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw33,pw34,pw86,pw19] (by decide +kernel) (gx:=gap3Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_01111 : RayRectangle := box_0111.half true true

private theorem check_01111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01111 :=
  adaptiveCornerCheck_omitted (r:=box_01111) (main:=1) ![⟨(370370370368,370370370380),
    (4444444444440,4444444444509),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(370370370368,370370370380),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_split box_0111 true check_01110 check_01111

private theorem check_011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 true check_010 check_011

def weights : Fin 6 → Fin 4 → ℚ := ![![(109/800:ℚ), (499/1200:ℚ), (43/96:ℚ), (0:ℚ)], ![(10791/80000:ℚ), (16467/40000:ℚ), (1419/3200:ℚ), (1/100:ℚ)], ![(109/800:ℚ), (63/160:ℚ), (47/100:ℚ), (0:ℚ)], ![(10791/80000:ℚ), (6237/16000:ℚ), (4653/10000:ℚ), (1/100:ℚ)], ![(137/1200:ℚ), (499/1200:ℚ), (47/100:ℚ), (0:ℚ)], ![(4521/40000:ℚ), (16467/40000:ℚ), (4653/10000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(43/96:ℚ), (499/1200:ℚ), (109/800:ℚ)], ![(2714047357591/6144000000000:ℚ), (158976866587051/384000000000000:ℚ), (110790347127023/768000000000000:ℚ)], ![(47/100:ℚ), (63/160:ℚ), (109/800:ℚ)], ![(44224507480499/96000000000000:ℚ), (60636422302211/153600000000000:ℚ), (111021828644953/768000000000000:ℚ)], ![(47/100:ℚ), (499/1200:ℚ), (137/1200:ℚ)], ![(11084056014343/24000000000000:ℚ), (39884868413377/96000000000000:ℚ), (11778907529251/96000000000000:ℚ)]]

theorem verified (x y : ℝ) (hx : ((-1/2:ℚ):ℝ)≤x ∧ x≤((0:ℚ):ℝ)) (hy : ((-1:ℚ):ℝ)≤y ∧ y≤((1:ℚ):ℝ)) :
    ∃ h, ∀ j : Fin 6, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 1 x y) h := by
  have hX : box_01.horizontal.Contains x := hx
  have hY : box_01.vertical.Contains y := hy
  obtain ⟨h,H⟩ := check_01 x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaExplicitZeroBox010010Ray1PackedKeep75_1P1
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaExplicitZeroBox010010Ray1PackedKeep75_1P2

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(109/800:ℚ), (499/1200:ℚ), (43/96:ℚ), (0:ℚ)],![(43/96:ℚ), (499/1200:ℚ), (109/800:ℚ)]⟩,
  ⟨![(10791/80000:ℚ), (16467/40000:ℚ), (1419/3200:ℚ), (1/100:ℚ)],![(2714047357591/6144000000000:ℚ), (158976866587051/384000000000000:ℚ), (110790347127023/768000000000000:ℚ)]⟩,
  ⟨![(109/800:ℚ), (63/160:ℚ), (47/100:ℚ), (0:ℚ)],![(47/100:ℚ), (63/160:ℚ), (109/800:ℚ)]⟩,
  ⟨![(10791/80000:ℚ), (6237/16000:ℚ), (4653/10000:ℚ), (1/100:ℚ)],![(44224507480499/96000000000000:ℚ), (60636422302211/153600000000000:ℚ), (111021828644953/768000000000000:ℚ)]⟩,
  ⟨![(137/1200:ℚ), (499/1200:ℚ), (47/100:ℚ), (0:ℚ)],![(47/100:ℚ), (499/1200:ℚ), (137/1200:ℚ)]⟩,
  ⟨![(4521/40000:ℚ), (16467/40000:ℚ), (4653/10000:ℚ), (1/100:ℚ)],![(11084056014343/24000000000000:ℚ), (39884868413377/96000000000000:ℚ), (11778907529251/96000000000000:ℚ)]⟩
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

private theorem qloStrict : 1 < qLo := by norm_num [qLo]

private theorem hOmitted : rayProfiles.Forall RayProfile.OmittedCoherent := by decide +kernel

private def box_00100101 : RayRectangle := ⟨⟨(-5/8:ℚ),(-1/2:ℚ)⟩,⟨(0:ℚ),(1/8:ℚ)⟩⟩

private def box_001001010 : RayRectangle := box_00100101.half true false

private def box_0010010100 : RayRectangle := box_001001010.half false false

private def box_00100101000 : RayRectangle := box_0010010100.half true false

private def pw0 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (546887/16777216:ℚ) (43998960440,43998960445) (by decide +kernel)

private def pw3 := cornerPower qLo qHi (16230329/16777216:ℚ) (9488297913021,9488297913027) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (11032647/16777216:ℚ) (5146039931411,5146039931437) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (5744569/16777216:ℚ) (1829192778358,1829192778382) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw1,![pw2,pw3,pw4,pw5]⟩

private def pw6 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw7 := cornerPower qLo qHi (444999/8388608:ℚ) (95202510863,95202510869) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (8205753/8388608:ℚ) (9656719013776,9656719013781) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (5425735/8388608:ℚ) (5012743135373,5012743135400) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (2700729/8388608:ℚ) (1659080133656,1659080133679) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw6,![pw7,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (9/16:ℚ) (4017478628693,4017478628721) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (118981/2097152:ℚ) (105899849635,105899849641) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (1978171/2097152:ℚ) (9115819502798,9115819502806) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (1298629/2097152:ℚ) (4678409990102,4678409990129) (by decide +kernel)

private def pw15 := cornerPower qLo qHi (798523/2097152:ℚ) (2164501521673,2164501521699) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw11,pw1,![pw12,pw13,pw14,pw15]⟩

private def pw16 := cornerPower qLo qHi (1319213/16777216:ℚ) (177647676354,177647676362) (by decide +kernel)

private def pw17 := cornerPower qLo qHi (15982291/16777216:ℚ) (9259501879319,9259501879327) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (10232109/16777216:ℚ) (4566903063181,4566903063208) (by decide +kernel)

private def pw19 := cornerPower qLo qHi (6020819/16777216:ℚ) (1970560328755,1970560328780) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw11,pw6,![pw16,pw17,pw18,pw19]⟩

private def pw20 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-9/16:ℚ) pw20.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-9/16:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw20 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw21 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def gap1Cap : ℚ := 4*(pw21.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw21 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw22 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def pw23 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw24 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def pw25 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def shift_00100101000 : Fin 3 → ℚ := ![(119327/524288:ℚ), (3792111/8388608:ℚ), (-323507/262144:ℚ)]

private def mixed_00100101000 : ℚ := (-12127/8192:ℚ)

private def form_00100101000 : CornerBilinear := cornerBilinearOf 1 shift_00100101000 mixed_00100101000

private theorem check_00100101000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100101000) (cross:=mixed_00100101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100101000) (ps:=profiles) box_00100101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw22,pw23,pw24,pw25] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_00100101001 : RayRectangle := box_0010010100.half true true

private def pw26 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (2505581/33554432:ℚ) (163681111762,163681111769) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (33146003/33554432:ℚ) (9807764254071,9807764254075) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (21379949/33554432:ℚ) (4895018369486,4895018369513) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (10077331/33554432:ℚ) (1485965295150,1485965295172) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw26,![pw27,pw28,pw29,pw30]⟩

private def pw31 := cornerPower qLo qHi (3399131/33554432:ℚ) (265425005822,265425005832) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (32252453/33554432:ℚ) (9392020388835,9392020388842) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (20176347/33554432:ℚ) (4465500364122,4465500364149) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (11280933/33554432:ℚ) (1776932909060,1776932909083) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw11,pw26,![pw31,pw32,pw33,pw34]⟩

private def pw35 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap2Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw35.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw35 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw36 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def pw37 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def pw38 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def shift_00100101001 : Fin 3 → ℚ := ![(112633/524288:ℚ), (7489705/16777216:ℚ), (-552497/524288:ℚ)]

private def mixed_00100101001 : ℚ := (-2195/2048:ℚ)

private def form_00100101001 : CornerBilinear := cornerBilinearOf 1 shift_00100101001 mixed_00100101001

private theorem check_00100101001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100101001) (cross:=mixed_00100101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100101001) (ps:=profiles) box_00100101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt3 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw36,pw23,pw37,pw38] (by decide +kernel) (gx:=gap0Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private theorem check_0010010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010100 :=
  adaptiveCornerCheck_split box_0010010100 true check_00100101000 check_00100101001

private def box_0010010101 : RayRectangle := box_001001010.half false true

private def pw39 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (2773897/33554432:ℚ) (192320329852,192320329860) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (30780535/33554432:ℚ) (8721788422328,8721788422339) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (19551113/33554432:ℚ) (4248171327218,4248171327245) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (14003319/33554432:ℚ) (2503091701629,2503091701655) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw39,pw1,![pw40,pw41,pw42,pw43]⟩

private def pw44 := cornerPower qLo qHi (4329251/33554432:ℚ) (389434125436,389434125448) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (31322333/33554432:ℚ) (8966362546934,8966362546944) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (19009315/33554432:ℚ) (4063100145733,4063100145761) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (12447965/33554432:ℚ) (2076985522016,2076985522040) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw39,pw26,![pw44,pw45,pw46,pw47]⟩

private def pw48 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-9/16:ℚ) (-1/2:ℚ) pw48.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-9/16:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw48 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap4Cap : ℚ := 4*(pw6.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw6 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw49 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def pw50 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw51 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def pw52 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def shift_0010010101 : Fin 3 → ℚ := ![(178375/1048576:ℚ), (7041711/16777216:ℚ), (-493065/524288:ℚ)]

private def mixed_0010010101 : ℚ := (-59919/65536:ℚ)

private def form_0010010101 : CornerBilinear := cornerBilinearOf 1 shift_0010010101 mixed_0010010101

private theorem check_0010010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010010101) (cross:=mixed_0010010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010010101) (ps:=profiles) box_0010010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt5 pt6 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw49,pw50,pw51,pw52] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private theorem check_001001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001010 :=
  adaptiveCornerCheck_split box_001001010 false check_0010010100 check_0010010101

private def box_001001011 : RayRectangle := box_00100101.half true true

private def box_0010010110 : RayRectangle := box_001001011.half false false

private def box_00100101100 : RayRectangle := box_0010010110.half false false

private def box_001001011000 : RayRectangle := box_00100101100.half true false

private def pw53 := cornerPower qLo qHi (3/32:ℚ) (234754012125,234754012134) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (3258651/33554432:ℚ) (248250076147,248250076156) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (33441509/33554432:ℚ) (9946712711943,9946712711946) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (21084443/33554432:ℚ) (4788218592987,4788218593014) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (9324261/33554432:ℚ) (1313851056672,1313851056693) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw0,pw53,![pw54,pw55,pw56,pw57]⟩

private def pw58 := cornerPower qLo qHi (19/32:ℚ) (4376936354876,4376936354903) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (1473633/16777216:ℚ) (211716973897,211716973906) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (16352159/16777216:ℚ) (9601429966188,9601429966194) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (10386529/16777216:ℚ) (4676623615933,4676623615960) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (5342111/16777216:ℚ) (1630281352478,1630281352501) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw58,pw26,![pw59,pw60,pw61,pw62]⟩

private def pw63 := cornerPower qLo qHi (3714919/33554432:ℚ) (305556820000,305556820010) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (32985241/33554432:ℚ) (9732476504377,9732476504381) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (20492135/33554432:ℚ) (4576781485605,4576781485632) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (9916569/33554432:ℚ) (1448568886481,1448568886503) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw58,pw53,![pw63,pw64,pw65,pw66]⟩

private def pw67 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-19/32:ℚ) pw67.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-19/32:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw67 (B:=(19/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw68 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap6Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (3/32:ℚ) pw68.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((3/32:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw68 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw69 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def shift_001001011000 : Fin 3 → ℚ := ![(111769/524288:ℚ), (7527395/16777216:ℚ), (-260221/262144:ℚ)]

private def mixed_001001011000 : ℚ := (-14583/16384:ℚ)

private def form_001001011000 : CornerBilinear := cornerBilinearOf 1 shift_001001011000 mixed_001001011000

private theorem check_001001011000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001001011000) (cross:=mixed_001001011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001001011000) (ps:=profiles) box_001001011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt8 pt9 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw36,pw23,pw37,pw69] (by decide +kernel) (gx:=gap5Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_001001011001 : RayRectangle := box_00100101100.half true true

private theorem check_001001011001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001011001 :=
  adaptiveCornerCheck_omitted (r:=box_001001011001) (main:=1) ![⟨(4560896427484,4560896427511),
    (7596218781107,7596218781148),
    (7371682281898,7371682281942)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(299723761657,299723761667),
    (2504042796019,2504042796085),
    (2962962962958,2962962963027)⟩,⟨(1339159542896,1339159542917),
    (5064145854069,5064145854135),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100101100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100101100 :=
  adaptiveCornerCheck_split box_00100101100 true check_001001011000 check_001001011001

private def box_00100101101 : RayRectangle := box_0010010110.half false true

private def pw70 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (4500545/33554432:ℚ) (414137289076,414137289088) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (33248191/33554432:ℚ) (9855731966578,9855731966582) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (20229185/33554432:ℚ) (4484049571390,4484049571418) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (9130943/33554432:ℚ) (1270939548082,1270939548103) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw58,pw70,![pw71,pw72,pw73,pw74]⟩

private def pw75 := cornerPower qLo qHi (4975847/33554432:ℚ) (485569866894,485569866907) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (32772889/33554432:ℚ) (9633356845149,9633356845154) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (19655911/33554432:ℚ) (4284319167666,4284319167694) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (9704217/33554432:ℚ) (1399713068979,1399713069000) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw11,pw70,![pw75,pw76,pw77,pw78]⟩

private def gap7Cap : ℚ := cornerBlendUpper qHi (-19/32:ℚ) (-9/16:ℚ) pw20.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-19/32:ℚ):ℝ) ((-9/16:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw20 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap8Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw68.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw68 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00100101101 : Fin 3 → ℚ := ![(23965/131072:ℚ), (7243097/16777216:ℚ), (-475003/524288:ℚ)]

private def mixed_00100101101 : ℚ := (-23437/32768:ℚ)

private def form_00100101101 : CornerBilinear := cornerBilinearOf 1 shift_00100101101 mixed_00100101101

private theorem check_00100101101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100101101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100101101) (cross:=mixed_00100101101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100101101) (ps:=profiles) box_00100101101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt11 pt5 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw49,pw23,pw51,pw69] (by decide +kernel) (gx:=gap7Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_0010010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010110 :=
  adaptiveCornerCheck_split box_0010010110 false check_00100101100 check_00100101101

private def box_0010010111 : RayRectangle := box_001001011.half false true

private def pw79 := cornerPower qLo qHi (5946175/33554432:ℚ) (643993281093,643993281108) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (31802561/33554432:ℚ) (9185223210171,9185223210179) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (18529087/33554432:ℚ) (3901617721313,3901617721341) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (10831041/33554432:ℚ) (1665931360409,1665931360432) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw39,pw70,![pw79,pw80,pw81,pw82]⟩

private def pw83 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def shift_0010010111 : Fin 3 → ℚ := ![(19833/131072:ℚ), (6945593/16777216:ℚ), (-222503/262144:ℚ)]

private def mixed_0010010111 : ℚ := (-2513/4096:ℚ)

private def form_0010010111 : CornerBilinear := cornerBilinearOf 1 shift_0010010111 mixed_0010010111

private theorem check_0010010111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010010111) (cross:=mixed_0010010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010010111) (ps:=profiles) box_0010010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt12 pt7 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw83,pw23,pw51,pw38] (by decide +kernel) (gx:=gap3Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_001001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001011 :=
  adaptiveCornerCheck_split box_001001011 false check_0010010110 check_0010010111

private theorem check_00100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100101 :=
  adaptiveCornerCheck_split box_00100101 true check_001001010 check_001001011

def weights : Fin 6 → Fin 4 → ℚ := ![![(109/800:ℚ), (499/1200:ℚ), (43/96:ℚ), (0:ℚ)], ![(10791/80000:ℚ), (16467/40000:ℚ), (1419/3200:ℚ), (1/100:ℚ)], ![(109/800:ℚ), (63/160:ℚ), (47/100:ℚ), (0:ℚ)], ![(10791/80000:ℚ), (6237/16000:ℚ), (4653/10000:ℚ), (1/100:ℚ)], ![(137/1200:ℚ), (499/1200:ℚ), (47/100:ℚ), (0:ℚ)], ![(4521/40000:ℚ), (16467/40000:ℚ), (4653/10000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(43/96:ℚ), (499/1200:ℚ), (109/800:ℚ)], ![(2714047357591/6144000000000:ℚ), (158976866587051/384000000000000:ℚ), (110790347127023/768000000000000:ℚ)], ![(47/100:ℚ), (63/160:ℚ), (109/800:ℚ)], ![(44224507480499/96000000000000:ℚ), (60636422302211/153600000000000:ℚ), (111021828644953/768000000000000:ℚ)], ![(47/100:ℚ), (499/1200:ℚ), (137/1200:ℚ)], ![(11084056014343/24000000000000:ℚ), (39884868413377/96000000000000:ℚ), (11778907529251/96000000000000:ℚ)]]

theorem verified (x y : ℝ) (hx : ((-5/8:ℚ):ℝ)≤x ∧ x≤((-1/2:ℚ):ℝ)) (hy : ((0:ℚ):ℝ)≤y ∧ y≤((1/8:ℚ):ℝ)) :
    ∃ h, ∀ j : Fin 6, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 1 x y) h := by
  have hX : box_00100101.horizontal.Contains x := hx
  have hY : box_00100101.vertical.Contains y := hy
  obtain ⟨h,H⟩ := check_00100101 x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaExplicitZeroBox010010Ray1PackedKeep75_1P2
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaExplicitZeroBox010010Ray1PackedKeep75_1P3

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(109/800:ℚ), (499/1200:ℚ), (43/96:ℚ), (0:ℚ)],![(43/96:ℚ), (499/1200:ℚ), (109/800:ℚ)]⟩,
  ⟨![(10791/80000:ℚ), (16467/40000:ℚ), (1419/3200:ℚ), (1/100:ℚ)],![(2714047357591/6144000000000:ℚ), (158976866587051/384000000000000:ℚ), (110790347127023/768000000000000:ℚ)]⟩,
  ⟨![(109/800:ℚ), (63/160:ℚ), (47/100:ℚ), (0:ℚ)],![(47/100:ℚ), (63/160:ℚ), (109/800:ℚ)]⟩,
  ⟨![(10791/80000:ℚ), (6237/16000:ℚ), (4653/10000:ℚ), (1/100:ℚ)],![(44224507480499/96000000000000:ℚ), (60636422302211/153600000000000:ℚ), (111021828644953/768000000000000:ℚ)]⟩,
  ⟨![(137/1200:ℚ), (499/1200:ℚ), (47/100:ℚ), (0:ℚ)],![(47/100:ℚ), (499/1200:ℚ), (137/1200:ℚ)]⟩,
  ⟨![(4521/40000:ℚ), (16467/40000:ℚ), (4653/10000:ℚ), (1/100:ℚ)],![(11084056014343/24000000000000:ℚ), (39884868413377/96000000000000:ℚ), (11778907529251/96000000000000:ℚ)]⟩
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

private theorem qloStrict : 1 < qLo := by norm_num [qLo]

private theorem hOmitted : rayProfiles.Forall RayProfile.OmittedCoherent := by decide +kernel

private def box_0010011 : RayRectangle := ⟨⟨(-3/4:ℚ),(-1/2:ℚ)⟩,⟨(1/8:ℚ),(1/4:ℚ)⟩⟩

private def box_00100110 : RayRectangle := box_0010011.half false false

private theorem check_00100110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100110 :=
  adaptiveCornerCheck_omitted (r:=box_00100110) (main:=1) ![⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(370370370368,370370370380),
    (4444444444440,4444444444509),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100111 : RayRectangle := box_0010011.half false true

private def box_001001110 : RayRectangle := box_00100111.half false false

private theorem check_001001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001110 :=
  adaptiveCornerCheck_omitted (r:=box_001001110) (main:=1) ![⟨(4376936354876,4376936354903),
    (7596218781107,7596218781148),
    (7142184228789,7142184228836)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(899171284973,899171284991),
    (5064145854069,5064145854135),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001001111 : RayRectangle := box_00100111.half false true

private def box_0010011110 : RayRectangle := box_001001111.half true false

private def pw0 := cornerPower qLo qHi (9/16:ℚ) (4017478628693,4017478628721) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (4975847/33554432:ℚ) (485569866894,485569866907) (by decide +kernel)

private def pw3 := cornerPower qLo qHi (32772889/33554432:ℚ) (9633356845149,9633356845154) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (19655911/33554432:ℚ) (4284319167666,4284319167694) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (9704217/33554432:ℚ) (1399713068979,1399713069000) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw1,![pw2,pw3,pw4,pw5]⟩

private def pw6 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw7 := cornerPower qLo qHi (12901/65536:ℚ) (760753271793,760753271809) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (64923/65536:ℚ) (9852154458131,9852154458135) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (37477/65536:ℚ) (4123876486074,4123876486102) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (15771/65536:ℚ) (1045946305140,1045946305159) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw6,![pw7,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (5946175/33554432:ℚ) (643993281093,643993281108) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (31802561/33554432:ℚ) (9185223210171,9185223210179) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (18529087/33554432:ℚ) (3901617721313,3901617721341) (by decide +kernel)

private def pw15 := cornerPower qLo qHi (10831041/33554432:ℚ) (1665931360409,1665931360432) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw11,pw1,![pw12,pw13,pw14,pw15]⟩

private def pw16 := cornerPower qLo qHi (1901485/8388608:ℚ) (951344764557,951344764575) (by decide +kernel)

private def pw17 := cornerPower qLo qHi (8059987/8388608:ℚ) (9386249406989,9386249406996) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (4522925/8388608:ℚ) (3756654849888,3756654849916) (by decide +kernel)

private def pw19 := cornerPower qLo qHi (2292819/8388608:ℚ) (1279848962476,1279848962497) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw11,pw6,![pw16,pw17,pw18,pw19]⟩

private def pw20 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw21 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-9/16:ℚ) (-1/2:ℚ) pw21.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-9/16:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw21 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw22 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap1Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (3/16:ℚ) pw22.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw22 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw23 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def pw24 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw25 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def pw26 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def shift_0010011110 : Fin 3 → ℚ := ![(4339/32768:ℚ), (6872747/16777216:ℚ), (-853589/1048576:ℚ)]

private def mixed_0010011110 : ℚ := (-7575/16384:ℚ)

private def form_0010011110 : CornerBilinear := cornerBilinearOf 1 shift_0010011110 mixed_0010011110

private theorem check_0010011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010011110) (cross:=mixed_0010011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010011110) (ps:=profiles) box_0010011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw24,pw25,pw26] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_0010011111 : RayRectangle := box_001001111.half true true

private theorem check_0010011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010011111 :=
  adaptiveCornerCheck_omitted (r:=box_0010011111) (main:=1) ![⟨(3669518874201,3669518874229),
    (7142184228789,7142184228836),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(899171284973,899171284991),
    (3756064194031,3756064194101),
    (4444444444440,4444444444509)⟩,⟨(1111111111109,1111111111128),
    (5064145854069,5064145854135),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001111 :=
  adaptiveCornerCheck_split box_001001111 true check_0010011110 check_0010011111

private theorem check_00100111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100111 :=
  adaptiveCornerCheck_split box_00100111 false check_001001110 check_001001111

private theorem check_0010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010011 :=
  adaptiveCornerCheck_split box_0010011 false check_00100110 check_00100111

def weights : Fin 6 → Fin 4 → ℚ := ![![(109/800:ℚ), (499/1200:ℚ), (43/96:ℚ), (0:ℚ)], ![(10791/80000:ℚ), (16467/40000:ℚ), (1419/3200:ℚ), (1/100:ℚ)], ![(109/800:ℚ), (63/160:ℚ), (47/100:ℚ), (0:ℚ)], ![(10791/80000:ℚ), (6237/16000:ℚ), (4653/10000:ℚ), (1/100:ℚ)], ![(137/1200:ℚ), (499/1200:ℚ), (47/100:ℚ), (0:ℚ)], ![(4521/40000:ℚ), (16467/40000:ℚ), (4653/10000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(43/96:ℚ), (499/1200:ℚ), (109/800:ℚ)], ![(2714047357591/6144000000000:ℚ), (158976866587051/384000000000000:ℚ), (110790347127023/768000000000000:ℚ)], ![(47/100:ℚ), (63/160:ℚ), (109/800:ℚ)], ![(44224507480499/96000000000000:ℚ), (60636422302211/153600000000000:ℚ), (111021828644953/768000000000000:ℚ)], ![(47/100:ℚ), (499/1200:ℚ), (137/1200:ℚ)], ![(11084056014343/24000000000000:ℚ), (39884868413377/96000000000000:ℚ), (11778907529251/96000000000000:ℚ)]]

theorem verified (x y : ℝ) (hx : ((-3/4:ℚ):ℝ)≤x ∧ x≤((-1/2:ℚ):ℝ)) (hy : ((1/8:ℚ):ℝ)≤y ∧ y≤((1/4:ℚ):ℝ)) :
    ∃ h, ∀ j : Fin 6, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 1 x y) h := by
  have hX : box_0010011.horizontal.Contains x := hx
  have hY : box_0010011.vertical.Contains y := hy
  obtain ⟨h,H⟩ := check_0010011 x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaExplicitZeroBox010010Ray1PackedKeep75_1P3
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaExplicitZeroBox010010Ray1PackedKeep75_1P4

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(109/800:ℚ), (499/1200:ℚ), (43/96:ℚ), (0:ℚ)],![(43/96:ℚ), (499/1200:ℚ), (109/800:ℚ)]⟩,
  ⟨![(10791/80000:ℚ), (16467/40000:ℚ), (1419/3200:ℚ), (1/100:ℚ)],![(2714047357591/6144000000000:ℚ), (158976866587051/384000000000000:ℚ), (110790347127023/768000000000000:ℚ)]⟩,
  ⟨![(109/800:ℚ), (63/160:ℚ), (47/100:ℚ), (0:ℚ)],![(47/100:ℚ), (63/160:ℚ), (109/800:ℚ)]⟩,
  ⟨![(10791/80000:ℚ), (6237/16000:ℚ), (4653/10000:ℚ), (1/100:ℚ)],![(44224507480499/96000000000000:ℚ), (60636422302211/153600000000000:ℚ), (111021828644953/768000000000000:ℚ)]⟩,
  ⟨![(137/1200:ℚ), (499/1200:ℚ), (47/100:ℚ), (0:ℚ)],![(47/100:ℚ), (499/1200:ℚ), (137/1200:ℚ)]⟩,
  ⟨![(4521/40000:ℚ), (16467/40000:ℚ), (4653/10000:ℚ), (1/100:ℚ)],![(11084056014343/24000000000000:ℚ), (39884868413377/96000000000000:ℚ), (11778907529251/96000000000000:ℚ)]⟩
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

private theorem qloStrict : 1 < qLo := by norm_num [qLo]

private theorem hOmitted : rayProfiles.Forall RayProfile.OmittedCoherent := by decide +kernel

private def box_001001001 : RayRectangle := ⟨⟨(-3/4:ℚ),(-5/8:ℚ)⟩,⟨(1/16:ℚ),(1/8:ℚ)⟩⟩

private def box_0010010010 : RayRectangle := box_001001001.half false false

private theorem check_0010010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010010 :=
  adaptiveCornerCheck_omitted (r:=box_0010010010) (main:=1) ![⟨(5924903518724,5924903518747),
    (8451144436577,8451144436606),
    (8031758343689,8031758343724)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(704262036380,704262036395),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010010011 : RayRectangle := box_001001001.half false true

private def box_00100100110 : RayRectangle := box_0010010011.half true false

private theorem check_00100100110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100110 :=
  adaptiveCornerCheck_omitted (r:=box_00100100110) (main:=1) ![⟨(5129342821721,5129342821747),
    (8031758343689,8031758343724),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(175838397709,175838397717),
    (1975308641971,1975308642033),
    (2504042796019,2504042796085)⟩,⟨(1223172958066,1223172958086),
    (5064145854069,5064145854135),
    (4110497302741,4110497302810)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100100111 : RayRectangle := box_0010010011.half true true

private theorem check_00100100111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100111 :=
  adaptiveCornerCheck_omitted (r:=box_00100100111) (main:=1) ![⟨(5129342821721,5129342821747),
    (8031758343689,8031758343724),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(299723761657,299723761667),
    (2504042796019,2504042796085),
    (2962962962958,2962962963027)⟩,⟨(1003074095170,1003074095188),
    (4761456152524,4761456152591),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010011 :=
  adaptiveCornerCheck_split box_0010010011 true check_00100100110 check_00100100111

private theorem check_001001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001001 :=
  adaptiveCornerCheck_split box_001001001 false check_0010010010 check_0010010011

def weights : Fin 6 → Fin 4 → ℚ := ![![(109/800:ℚ), (499/1200:ℚ), (43/96:ℚ), (0:ℚ)], ![(10791/80000:ℚ), (16467/40000:ℚ), (1419/3200:ℚ), (1/100:ℚ)], ![(109/800:ℚ), (63/160:ℚ), (47/100:ℚ), (0:ℚ)], ![(10791/80000:ℚ), (6237/16000:ℚ), (4653/10000:ℚ), (1/100:ℚ)], ![(137/1200:ℚ), (499/1200:ℚ), (47/100:ℚ), (0:ℚ)], ![(4521/40000:ℚ), (16467/40000:ℚ), (4653/10000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(43/96:ℚ), (499/1200:ℚ), (109/800:ℚ)], ![(2714047357591/6144000000000:ℚ), (158976866587051/384000000000000:ℚ), (110790347127023/768000000000000:ℚ)], ![(47/100:ℚ), (63/160:ℚ), (109/800:ℚ)], ![(44224507480499/96000000000000:ℚ), (60636422302211/153600000000000:ℚ), (111021828644953/768000000000000:ℚ)], ![(47/100:ℚ), (499/1200:ℚ), (137/1200:ℚ)], ![(11084056014343/24000000000000:ℚ), (39884868413377/96000000000000:ℚ), (11778907529251/96000000000000:ℚ)]]

theorem verified (x y : ℝ) (hx : ((-3/4:ℚ):ℝ)≤x ∧ x≤((-5/8:ℚ):ℝ)) (hy : ((1/16:ℚ):ℝ)≤y ∧ y≤((1/8:ℚ):ℝ)) :
    ∃ h, ∀ j : Fin 6, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 1 x y) h := by
  have hX : box_001001001.horizontal.Contains x := hx
  have hY : box_001001001.vertical.Contains y := hy
  obtain ⟨h,H⟩ := check_001001001 x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaExplicitZeroBox010010Ray1PackedKeep75_1P4
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaExplicitZeroBox010010Ray1PackedKeep75_1P5

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(109/800:ℚ), (499/1200:ℚ), (43/96:ℚ), (0:ℚ)],![(43/96:ℚ), (499/1200:ℚ), (109/800:ℚ)]⟩,
  ⟨![(10791/80000:ℚ), (16467/40000:ℚ), (1419/3200:ℚ), (1/100:ℚ)],![(2714047357591/6144000000000:ℚ), (158976866587051/384000000000000:ℚ), (110790347127023/768000000000000:ℚ)]⟩,
  ⟨![(109/800:ℚ), (63/160:ℚ), (47/100:ℚ), (0:ℚ)],![(47/100:ℚ), (63/160:ℚ), (109/800:ℚ)]⟩,
  ⟨![(10791/80000:ℚ), (6237/16000:ℚ), (4653/10000:ℚ), (1/100:ℚ)],![(44224507480499/96000000000000:ℚ), (60636422302211/153600000000000:ℚ), (111021828644953/768000000000000:ℚ)]⟩,
  ⟨![(137/1200:ℚ), (499/1200:ℚ), (47/100:ℚ), (0:ℚ)],![(47/100:ℚ), (499/1200:ℚ), (137/1200:ℚ)]⟩,
  ⟨![(4521/40000:ℚ), (16467/40000:ℚ), (4653/10000:ℚ), (1/100:ℚ)],![(11084056014343/24000000000000:ℚ), (39884868413377/96000000000000:ℚ), (11778907529251/96000000000000:ℚ)]⟩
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

private theorem qloStrict : 1 < qLo := by norm_num [qLo]

private theorem hOmitted : rayProfiles.Forall RayProfile.OmittedCoherent := by decide +kernel

private def box_0011 : RayRectangle := ⟨⟨(-1:ℚ),(-1/2:ℚ)⟩,⟨(1/2:ℚ),(1:ℚ)⟩⟩

private def box_00110 : RayRectangle := box_0011.half false false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (5089393/16777216:ℚ) (1509746330769,1509746330791) (by decide +kernel)

private def pw3 := cornerPower qLo qHi (20076431/16777216:ℚ) (13291505044318,13291505044346) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (13478001/16777216:ℚ) (7067713288880,7067713288899) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw1,![pw2,pw3,pw4,pw2]⟩

private def pw5 := cornerPower qLo qHi (24071101/33554432:ℚ) (5906944904800,5906944904824) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (43037763/33554432:ℚ) (14836591054297,14836591054340) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw5,pw6,pw5,pw5]⟩

private def pw7 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (14020875/33554432:ℚ) (2508067348315,2508067348341) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (36310773/33554432:ℚ) (11332908826127,11332908826140) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (22409483/33554432:ℚ) (5273846172079,5273846172105) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (5632267/33554432:ℚ) (590946837723,590946837738) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw1,![pw8,pw9,pw10,pw11]⟩

private def pw12 := cornerPower qLo qHi (28460937/33554432:ℚ) (7703251469750,7703251469766) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (38647927/33554432:ℚ) (12510629244056,12510629244078) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (20072329/33554432:ℚ) (4429067001300,4429067001328) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw12,pw13,pw14,pw14]⟩

private def pw15 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw16.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw17 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw18 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap1Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw18.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw19 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw20 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (by decide +kernel)

private def pw21 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw22 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def shift_00110 : Fin 3 → ℚ := ![(449981/2097152:ℚ), (7313377/16777216:ℚ), (-7694695/8388608:ℚ)]

private def mixed_00110 : ℚ := (-547747/2097152:ℚ)

private def form_00110 : CornerBilinear := cornerBilinearOf 1 shift_00110 mixed_00110

private theorem check_00110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110) (cross:=mixed_00110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110) (ps:=profiles) box_00110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw19,pw20,pw21,pw22] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_00111 : RayRectangle := box_0011.half false true

private def box_001110 : RayRectangle := box_00111.half false false

private theorem check_001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001110 :=
  adaptiveCornerCheck_omitted (r:=box_001110) (main:=1) ![⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(2697513854924,2697513854951),
    (2962962962958,2962962963027),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001111 : RayRectangle := box_00111.half false true

private theorem check_001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001111 :=
  adaptiveCornerCheck_omitted (r:=box_001111) (main:=1) ![⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(1582545579396,1582545579418),
    (0,0),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00111 :=
  adaptiveCornerCheck_split box_00111 false check_001110 check_001111

private theorem check_0011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0011 :=
  adaptiveCornerCheck_split box_0011 false check_00110 check_00111

def weights : Fin 6 → Fin 4 → ℚ := ![![(109/800:ℚ), (499/1200:ℚ), (43/96:ℚ), (0:ℚ)], ![(10791/80000:ℚ), (16467/40000:ℚ), (1419/3200:ℚ), (1/100:ℚ)], ![(109/800:ℚ), (63/160:ℚ), (47/100:ℚ), (0:ℚ)], ![(10791/80000:ℚ), (6237/16000:ℚ), (4653/10000:ℚ), (1/100:ℚ)], ![(137/1200:ℚ), (499/1200:ℚ), (47/100:ℚ), (0:ℚ)], ![(4521/40000:ℚ), (16467/40000:ℚ), (4653/10000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(43/96:ℚ), (499/1200:ℚ), (109/800:ℚ)], ![(2714047357591/6144000000000:ℚ), (158976866587051/384000000000000:ℚ), (110790347127023/768000000000000:ℚ)], ![(47/100:ℚ), (63/160:ℚ), (109/800:ℚ)], ![(44224507480499/96000000000000:ℚ), (60636422302211/153600000000000:ℚ), (111021828644953/768000000000000:ℚ)], ![(47/100:ℚ), (499/1200:ℚ), (137/1200:ℚ)], ![(11084056014343/24000000000000:ℚ), (39884868413377/96000000000000:ℚ), (11778907529251/96000000000000:ℚ)]]

theorem verified (x y : ℝ) (hx : ((-1:ℚ):ℝ)≤x ∧ x≤((-1/2:ℚ):ℝ)) (hy : ((1/2:ℚ):ℝ)≤y ∧ y≤((1:ℚ):ℝ)) :
    ∃ h, ∀ j : Fin 6, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 1 x y) h := by
  have hX : box_0011.horizontal.Contains x := hx
  have hY : box_0011.vertical.Contains y := hy
  obtain ⟨h,H⟩ := check_0011 x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaExplicitZeroBox010010Ray1PackedKeep75_1P5
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaExplicitZeroBox010010Ray1PackedKeep75_1P6

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(109/800:ℚ), (499/1200:ℚ), (43/96:ℚ), (0:ℚ)],![(43/96:ℚ), (499/1200:ℚ), (109/800:ℚ)]⟩,
  ⟨![(10791/80000:ℚ), (16467/40000:ℚ), (1419/3200:ℚ), (1/100:ℚ)],![(2714047357591/6144000000000:ℚ), (158976866587051/384000000000000:ℚ), (110790347127023/768000000000000:ℚ)]⟩,
  ⟨![(109/800:ℚ), (63/160:ℚ), (47/100:ℚ), (0:ℚ)],![(47/100:ℚ), (63/160:ℚ), (109/800:ℚ)]⟩,
  ⟨![(10791/80000:ℚ), (6237/16000:ℚ), (4653/10000:ℚ), (1/100:ℚ)],![(44224507480499/96000000000000:ℚ), (60636422302211/153600000000000:ℚ), (111021828644953/768000000000000:ℚ)]⟩,
  ⟨![(137/1200:ℚ), (499/1200:ℚ), (47/100:ℚ), (0:ℚ)],![(47/100:ℚ), (499/1200:ℚ), (137/1200:ℚ)]⟩,
  ⟨![(4521/40000:ℚ), (16467/40000:ℚ), (4653/10000:ℚ), (1/100:ℚ)],![(11084056014343/24000000000000:ℚ), (39884868413377/96000000000000:ℚ), (11778907529251/96000000000000:ℚ)]⟩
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

private theorem qloStrict : 1 < qLo := by norm_num [qLo]

private theorem hOmitted : rayProfiles.Forall RayProfile.OmittedCoherent := by decide +kernel

private def box_00101 : RayRectangle := ⟨⟨(-1:ℚ),(-1/2:ℚ)⟩,⟨(1/4:ℚ),(1/2:ℚ)⟩⟩

private def box_001010 : RayRectangle := box_00101.half false false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (469701/4194304:ℚ) (311140654089,311140654099) (by decide +kernel)

private def pw3 := cornerPower qLo qHi (4773179/4194304:ℚ) (12274171407347,12274171407367) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (3615429/4194304:ℚ) (7902596575694,7902596575710) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw1,![pw2,pw3,pw4,pw2]⟩

private def pw5 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (5089393/16777216:ℚ) (1509746330769,1509746330791) (by decide +kernel)

private def pw7 := cornerPower qLo qHi (20076431/16777216:ℚ) (13291505044318,13291505044346) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (13478001/16777216:ℚ) (7067713288880,7067713288899) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw5,![pw6,pw7,pw8,pw6]⟩

private def pw9 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (7250069/33554432:ℚ) (881766643428,881766643445) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (34692971/33554432:ℚ) (10543107748183,10543107748190) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (24027285/33554432:ℚ) (5889912053777,5889912053801) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (1138539/33554432:ℚ) (46887055869,46887055873) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw9,pw1,![pw10,pw11,pw12,pw13]⟩

private def pw14 := cornerPower qLo qHi (14020875/33554432:ℚ) (2508067348315,2508067348341) (by decide +kernel)

private def pw15 := cornerPower qLo qHi (36310773/33554432:ℚ) (11332908826127,11332908826140) (by decide +kernel)

private def pw16 := cornerPower qLo qHi (22409483/33554432:ℚ) (5273846172079,5273846172105) (by decide +kernel)

private def pw17 := cornerPower qLo qHi (5632267/33554432:ℚ) (590946837723,590946837738) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw9,pw5,![pw14,pw15,pw16,pw17]⟩

private def pw18 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw19 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw19.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw19 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw20 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap1Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw20.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw20 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw21 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def pw22 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (by decide +kernel)

private def pw23 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw24 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def shift_001010 : Fin 3 → ℚ := ![(1051471/4194304:ℚ), (3434727/8388608:ℚ), (-1812693/2097152:ℚ)]

private def mixed_001010 : ℚ := (-87407/262144:ℚ)

private def form_001010 : CornerBilinear := cornerBilinearOf 1 shift_001010 mixed_001010

private theorem check_001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001010) (cross:=mixed_001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001010) (ps:=profiles) box_001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw21,pw22,pw23,pw24] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_001011 : RayRectangle := box_00101.half false true

private theorem check_001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001011 :=
  adaptiveCornerCheck_omitted (r:=box_001011) (main:=1) ![⟨(4747636738191,4747636738218),
    (8451144436577,8451144436606),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(0,0),
    (4444444444440,4444444444509),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00101 :=
  adaptiveCornerCheck_split box_00101 false check_001010 check_001011

def weights : Fin 6 → Fin 4 → ℚ := ![![(109/800:ℚ), (499/1200:ℚ), (43/96:ℚ), (0:ℚ)], ![(10791/80000:ℚ), (16467/40000:ℚ), (1419/3200:ℚ), (1/100:ℚ)], ![(109/800:ℚ), (63/160:ℚ), (47/100:ℚ), (0:ℚ)], ![(10791/80000:ℚ), (6237/16000:ℚ), (4653/10000:ℚ), (1/100:ℚ)], ![(137/1200:ℚ), (499/1200:ℚ), (47/100:ℚ), (0:ℚ)], ![(4521/40000:ℚ), (16467/40000:ℚ), (4653/10000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(43/96:ℚ), (499/1200:ℚ), (109/800:ℚ)], ![(2714047357591/6144000000000:ℚ), (158976866587051/384000000000000:ℚ), (110790347127023/768000000000000:ℚ)], ![(47/100:ℚ), (63/160:ℚ), (109/800:ℚ)], ![(44224507480499/96000000000000:ℚ), (60636422302211/153600000000000:ℚ), (111021828644953/768000000000000:ℚ)], ![(47/100:ℚ), (499/1200:ℚ), (137/1200:ℚ)], ![(11084056014343/24000000000000:ℚ), (39884868413377/96000000000000:ℚ), (11778907529251/96000000000000:ℚ)]]

theorem verified (x y : ℝ) (hx : ((-1:ℚ):ℝ)≤x ∧ x≤((-1/2:ℚ):ℝ)) (hy : ((1/4:ℚ):ℝ)≤y ∧ y≤((1/2:ℚ):ℝ)) :
    ∃ h, ∀ j : Fin 6, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 1 x y) h := by
  have hX : box_00101.horizontal.Contains x := hx
  have hY : box_00101.vertical.Contains y := hy
  obtain ⟨h,H⟩ := check_00101 x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaExplicitZeroBox010010Ray1PackedKeep75_1P6
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaExplicitZeroBox010010Ray1PackedKeep75_1P7

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(109/800:ℚ), (499/1200:ℚ), (43/96:ℚ), (0:ℚ)],![(43/96:ℚ), (499/1200:ℚ), (109/800:ℚ)]⟩,
  ⟨![(10791/80000:ℚ), (16467/40000:ℚ), (1419/3200:ℚ), (1/100:ℚ)],![(2714047357591/6144000000000:ℚ), (158976866587051/384000000000000:ℚ), (110790347127023/768000000000000:ℚ)]⟩,
  ⟨![(109/800:ℚ), (63/160:ℚ), (47/100:ℚ), (0:ℚ)],![(47/100:ℚ), (63/160:ℚ), (109/800:ℚ)]⟩,
  ⟨![(10791/80000:ℚ), (6237/16000:ℚ), (4653/10000:ℚ), (1/100:ℚ)],![(44224507480499/96000000000000:ℚ), (60636422302211/153600000000000:ℚ), (111021828644953/768000000000000:ℚ)]⟩,
  ⟨![(137/1200:ℚ), (499/1200:ℚ), (47/100:ℚ), (0:ℚ)],![(47/100:ℚ), (499/1200:ℚ), (137/1200:ℚ)]⟩,
  ⟨![(4521/40000:ℚ), (16467/40000:ℚ), (4653/10000:ℚ), (1/100:ℚ)],![(11084056014343/24000000000000:ℚ), (39884868413377/96000000000000:ℚ), (11778907529251/96000000000000:ℚ)]⟩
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

private theorem qloStrict : 1 < qLo := by norm_num [qLo]

private theorem hOmitted : rayProfiles.Forall RayProfile.OmittedCoherent := by decide +kernel

private def box_1 : RayRectangle := ⟨⟨(0:ℚ),(1:ℚ)⟩,⟨(-1:ℚ),(1:ℚ)⟩⟩

private def box_10 : RayRectangle := box_1.half false false

private def pw0 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (14527789/33554432:ℚ) (2653299648944,2653299648971) (by decide +kernel)

private def pw3 := cornerPower qLo qHi (19026643/33554432:ℚ) (4068971986210,4068971986238) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (48082221/33554432:ℚ) (17685853683624,17685853683695) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw1,![pw2,pw2,pw3,pw4]⟩

private def pw5 := cornerPower qLo qHi (20341323/16777216:ℚ) (13570531375587,13570531375618) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (13213109/16777216:ℚ) (6848820865771,6848820865792) (by decide +kernel)

private def pw7 := cornerPower qLo qHi (3564107/16777216:ℚ) (858392879229,858392879246) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw1,![pw5,pw6,pw7,pw7]⟩

private def pw8 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (3543775/16777216:ℚ) (850644539333,850644539351) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (4844833/16777216:ℚ) (1396388006545,1396388006567) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (28709599/16777216:ℚ) (23430589302477,23430589302614) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw8,pw1,![pw9,pw9,pw10,pw11]⟩

private def pw12 := cornerPower qLo qHi (51747029/33554432:ℚ) (19869537491182,19869537491277) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (15361835/33554432:ℚ) (2898754613649,2898754613676) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (1415381/33554432:ℚ) (66202174771,66202174776) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw8,pw1,![pw12,pw13,pw14,pw14]⟩

private def pw15 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def gap0Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap0 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap1Cap : ℚ := 4*(pw1.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw1 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw16 := cornerPower (2-qHi) (2-qLo) (16/25:ℚ) (8309165726911,8309165726954) (by decide +kernel)

private def pw17 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw18 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def pw19 := cornerPower (2-qHi) (2-qLo) (32/55:ℚ) (7986893704408,7986893704457) (by decide +kernel)

private def shift_10 : Fin 3 → ℚ := ![(-863703/8388608:ℚ), (7399575/33554432:ℚ), (-21656003/33554432:ℚ)]

private def mixed_10 : ℚ := (-226509/1048576:ℚ)

private def form_10 : CornerBilinear := cornerBilinearOf 1 shift_10 mixed_10

private theorem check_10 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10) (cross:=mixed_10)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10) (ps:=profiles) box_10 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw17,pw18,pw19] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_11 : RayRectangle := box_1.half false true

private def pw20 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw1,pw1,![pw20,pw20,pw20,pw21]⟩

private def pw22 := cornerPower qLo qHi (64370019/33554432:ℚ) (28082733405862,28082733406060) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (2738845/33554432:ℚ) (188482764837,188482764845) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw1,pw1,![pw22,pw23,pw23,pw23]⟩

private def pw24 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap2Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw24.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw24 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw25 := cornerPower (2-qHi) (2-qLo) (16/31:ℚ) (7599480737076,7599480737133) (by decide +kernel)

private def pw26 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def pw27 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def pw28 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def shift_11 : Fin 3 → ℚ := ![(-2959329/16777216:ℚ), (4315749/16777216:ℚ), (-2471339/4194304:ℚ)]

private def mixed_11 : ℚ := (-5509435/16777216:ℚ)

private def form_11 : CornerBilinear := cornerBilinearOf 1 shift_11 mixed_11

private theorem check_11 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11) (cross:=mixed_11)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11) (ps:=profiles) box_11 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt3 pt4 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw25,pw26,pw27,pw28] (by decide +kernel) (gx:=gap2Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private theorem check_1 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_split box_1 false check_10 check_11

def weights : Fin 6 → Fin 4 → ℚ := ![![(109/800:ℚ), (499/1200:ℚ), (43/96:ℚ), (0:ℚ)], ![(10791/80000:ℚ), (16467/40000:ℚ), (1419/3200:ℚ), (1/100:ℚ)], ![(109/800:ℚ), (63/160:ℚ), (47/100:ℚ), (0:ℚ)], ![(10791/80000:ℚ), (6237/16000:ℚ), (4653/10000:ℚ), (1/100:ℚ)], ![(137/1200:ℚ), (499/1200:ℚ), (47/100:ℚ), (0:ℚ)], ![(4521/40000:ℚ), (16467/40000:ℚ), (4653/10000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(43/96:ℚ), (499/1200:ℚ), (109/800:ℚ)], ![(2714047357591/6144000000000:ℚ), (158976866587051/384000000000000:ℚ), (110790347127023/768000000000000:ℚ)], ![(47/100:ℚ), (63/160:ℚ), (109/800:ℚ)], ![(44224507480499/96000000000000:ℚ), (60636422302211/153600000000000:ℚ), (111021828644953/768000000000000:ℚ)], ![(47/100:ℚ), (499/1200:ℚ), (137/1200:ℚ)], ![(11084056014343/24000000000000:ℚ), (39884868413377/96000000000000:ℚ), (11778907529251/96000000000000:ℚ)]]

theorem verified (x y : ℝ) (hx : ((0:ℚ):ℝ)≤x ∧ x≤((1:ℚ):ℝ)) (hy : ((-1:ℚ):ℝ)≤y ∧ y≤((1:ℚ):ℝ)) :
    ∃ h, ∀ j : Fin 6, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 1 x y) h := by
  have hX : box_1.horizontal.Contains x := hx
  have hY : box_1.vertical.Contains y := hy
  obtain ⟨h,H⟩ := check_1 x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaExplicitZeroBox010010Ray1PackedKeep75_1P7
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ,
      (((((-1:ℚ):ℝ)≤x ∧ x≤((-1/2:ℚ):ℝ)) ∧ (((-1:ℚ):ℝ)≤y ∧ y≤((0:ℚ):ℝ))) ∨
      ((((-1/2:ℚ):ℝ)≤x ∧ x≤((0:ℚ):ℝ)) ∧ (((-1:ℚ):ℝ)≤y ∧ y≤((1:ℚ):ℝ))) ∨
      ((((-5/8:ℚ):ℝ)≤x ∧ x≤((-1/2:ℚ):ℝ)) ∧ (((0:ℚ):ℝ)≤y ∧ y≤((1/8:ℚ):ℝ))) ∨
      ((((-3/4:ℚ):ℝ)≤x ∧ x≤((-1/2:ℚ):ℝ)) ∧ (((1/8:ℚ):ℝ)≤y ∧ y≤((1/4:ℚ):ℝ))) ∨
      ((((-3/4:ℚ):ℝ)≤x ∧ x≤((-5/8:ℚ):ℝ)) ∧ (((1/16:ℚ):ℝ)≤y ∧ y≤((1/8:ℚ):ℝ))) ∨
      ((((-1:ℚ):ℝ)≤x ∧ x≤((-1/2:ℚ):ℝ)) ∧ (((1/2:ℚ):ℝ)≤y ∧ y≤((1:ℚ):ℝ))) ∨
      ((((-1:ℚ):ℝ)≤x ∧ x≤((-1/2:ℚ):ℝ)) ∧ (((1/4:ℚ):ℝ)≤y ∧ y≤((1/2:ℚ):ℝ))) ∨
      ((((0:ℚ):ℝ)≤x ∧ x≤((1:ℚ):ℝ)) ∧ (((-1:ℚ):ℝ)≤y ∧ y≤((1:ℚ):ℝ)))) →
      let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 6 → Fin 4 → ℚ := ![![(109/800:ℚ), (499/1200:ℚ), (43/96:ℚ), (0:ℚ)], ![(10791/80000:ℚ), (16467/40000:ℚ), (1419/3200:ℚ), (1/100:ℚ)], ![(109/800:ℚ), (63/160:ℚ), (47/100:ℚ), (0:ℚ)], ![(10791/80000:ℚ), (6237/16000:ℚ), (4653/10000:ℚ), (1/100:ℚ)], ![(137/1200:ℚ), (499/1200:ℚ), (47/100:ℚ), (0:ℚ)], ![(4521/40000:ℚ), (16467/40000:ℚ), (4653/10000:ℚ), (1/100:ℚ)]]
      let A : Fin 6 → Fin 3 → ℚ := ![![(43/96:ℚ), (499/1200:ℚ), (109/800:ℚ)], ![(2714047357591/6144000000000:ℚ), (158976866587051/384000000000000:ℚ), (110790347127023/768000000000000:ℚ)], ![(47/100:ℚ), (63/160:ℚ), (109/800:ℚ)], ![(44224507480499/96000000000000:ℚ), (60636422302211/153600000000000:ℚ), (111021828644953/768000000000000:ℚ)], ![(47/100:ℚ), (499/1200:ℚ), (137/1200:ℚ)], ![(11084056014343/24000000000000:ℚ), (39884868413377/96000000000000:ℚ), (11778907529251/96000000000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr
  · obtain ⟨h,H⟩ := HlawkaExplicitZeroBox010010Ray1PackedKeep75_1P0.verified x y hr.1 hr.2
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaExplicitZeroBox010010Ray1PackedKeep75_1P1.verified x y hr.1 hr.2
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaExplicitZeroBox010010Ray1PackedKeep75_1P2.verified x y hr.1 hr.2
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaExplicitZeroBox010010Ray1PackedKeep75_1P3.verified x y hr.1 hr.2
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaExplicitZeroBox010010Ray1PackedKeep75_1P4.verified x y hr.1 hr.2
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaExplicitZeroBox010010Ray1PackedKeep75_1P5.verified x y hr.1 hr.2
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaExplicitZeroBox010010Ray1PackedKeep75_1P6.verified x y hr.1 hr.2
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaExplicitZeroBox010010Ray1PackedKeep75_1P7.verified x y hr.1 hr.2
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj

#print axioms solution
