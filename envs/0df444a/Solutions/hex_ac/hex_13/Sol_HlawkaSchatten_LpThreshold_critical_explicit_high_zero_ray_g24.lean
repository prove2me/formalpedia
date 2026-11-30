-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g24
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T02:22:59.649689+00:00
-- url     : https://prove2.me/submissions/1b6e73bd-fd99-4266-9535-ea61ad08d4be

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

namespace HlawkaExplicitHighZeroBox10101000Ray2

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(607/7920:ℚ), (911/1980:ℚ), (1223/2640:ℚ), (0:ℚ)],![(1223/2640:ℚ), (911/1980:ℚ), (607/7920:ℚ)]⟩,
  ⟨![(607/8000:ℚ), (911/2000:ℚ), (3669/8000:ℚ), (1/100:ℚ)],![(3836451009/8388608000:ℚ), (3833388159/8388608000:ℚ), (11230763/131072000:ℚ)]⟩,
  ⟨![(607/7920:ℚ), (223/495:ℚ), (749/1584:ℚ), (0:ℚ)],![(749/1584:ℚ), (223/495:ℚ), (607/7920:ℚ)]⟩,
  ⟨![(607/8000:ℚ), (223/500:ℚ), (749/1600:ℚ), (1/100:ℚ)],![(783258211/1677721600:ℚ), (3753548233/8388608000:ℚ), (89846089/1048576000:ℚ)]⟩,
  ⟨![(59/880:ℚ), (911/1980:ℚ), (749/1584:ℚ), (0:ℚ)],![(749/1584:ℚ), (911/1980:ℚ), (59/880:ℚ)]⟩,
  ⟨![(531/8000:ℚ), (911/2000:ℚ), (749/1600:ℚ), (1/100:ℚ)],![(391578927/838860800:ℚ), (3833614649/8388608000:ℚ), (639204081/8388608000:ℚ)]⟩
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

private def pw4 := cornerPower qLo qHi (13971447/33554432:ℚ) (2494067998675,2494067998701) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (19582985/33554432:ℚ) (4259152932289,4259152932317) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (47525879/33554432:ℚ) (17362611712567,17362611712634) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw4,pw6]⟩

private def pw7 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (7167967/33554432:ℚ) (865992668390,865992668407) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (9609249/33554432:ℚ) (1378064547274,1378064547295) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (57499615/33554432:ℚ) (23482621333248,23482621333386) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (22759625/33554432:ℚ) (5405046448896,5405046448921) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (10794807/33554432:ℚ) (1657106723822,1657106723845) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (5982409/33554432:ℚ) (650224193095,650224193110) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (39536841/33554432:ℚ) (12969757806879,12969757806904) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw11,pw12,pw13,pw14]⟩

private def pw15 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap1Cap : ℚ := 4*(pw7.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw7 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw17 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def pw18 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def pw19 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def pw20 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def shift_000 : Fin 3 → ℚ := ![(-199785/4194304:ℚ), (-51081/2097152:ℚ), (-14770587/16777216:ℚ)]

private def mixed_000 : ℚ := (-797103/4194304:ℚ)

private def form_000 : CornerBilinear := cornerBilinearOf 2 shift_000 mixed_000

private theorem check_000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000) (cross:=mixed_000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000) (ps:=profiles) box_000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw18,pw19,pw20] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_001 : RayRectangle := box_00.half false true

private def box_0010 : RayRectangle := box_001.half true false

private def pw21 := cornerPower qLo qHi (8247473/16777216:ℚ) (3244883881003,3244883881031) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (141135/16777216:ℚ) (5141239342,5141239346) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (25024689/16777216:ℚ) (18846331465307,18846331465391) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw21,pw22,pw22,pw23]⟩

private def pw24 := cornerPower qLo qHi (7344395/16777216:ℚ) (2700055678633,2700055678660) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (9432821/16777216:ℚ) (4014535178957,4014535178985) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (24121611/16777216:ℚ) (17779807407500,17779807407572) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw24,pw24,pw25,pw26]⟩

private def pw27 := cornerPower qLo qHi (23121175/33554432:ℚ) (5541765947760,5541765947785) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (6343959/33554432:ℚ) (713599818575,713599818591) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (10433257/33554432:ℚ) (1570004858484,1570004858507) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (39898391/33554432:ℚ) (13158242386340,13158242386367) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw27,pw28,pw29,pw30]⟩

private def gap2Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw31 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def pw32 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def pw33 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def pw34 := cornerPower (2-qHi) (2-qLo) (32/55:ℚ) (7986893704408,7986893704457) (by decide +kernel)

private def shift_0010 : Fin 3 → ℚ := ![(2656973/8388608:ℚ), (-43777/8388608:ℚ), (-1847043/2097152:ℚ)]

private def mixed_0010 : ℚ := (447297/2097152:ℚ)

private def form_0010 : CornerBilinear := cornerBilinearOf 2 shift_0010 mixed_0010

private theorem check_0010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010) (cross:=mixed_0010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010) (ps:=profiles) box_0010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw31,pw32,pw33,pw34] (by decide +kernel) (gx:=gap2Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def pw35 := cornerPower qLo qHi (19510187/33554432:ℚ) (4234085486424,4234085486451) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (2732971/33554432:ℚ) (187842463321,187842463329) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (5655637/33554432:ℚ) (594837910183,594837910198) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (44676011/33554432:ℚ) (15741628779563,15741628779614) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw35,pw36,pw37,pw38]⟩

private def pw39 := cornerPower qLo qHi (13742419/16777216:ℚ) (7288738413734,7288738413753) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (3034797/16777216:ℚ) (665307318167,665307318182) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (1159507/16777216:ℚ) (144789070459,144789070466) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (17936723/16777216:ℚ) (11117334991150,11117334991161) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw39,pw40,pw41,pw42]⟩

private def pw43 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw44 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw44.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw45 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw46 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def pw47 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def pw48 := cornerPower (2-qHi) (2-qLo) (2/3:ℚ) (8451144436543,8451144436583) (by decide +kernel)

private def shift_00110 : Fin 3 → ℚ := ![(-530909/4194304:ℚ), (-1296015/8388608:ℚ), (-15432835/16777216:ℚ)]

private def mixed_00110 : ℚ := (-427493/524288:ℚ)

private def form_00110 : CornerBilinear := cornerBilinearOf 2 shift_00110 mixed_00110

private theorem check_00110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110) (cross:=mixed_00110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110) (ps:=profiles) box_00110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt3 pt7 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw46,pw47,pw48] (by decide +kernel) (gx:=gap3Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_00111 : RayRectangle := box_0011.half false true

private def box_001110 : RayRectangle := box_00111.half true false

private def pw49 := cornerPower qLo qHi (12394051/16777216:ℚ) (6188237074380,6188237074403) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (188861/16777216:ℚ) (8157884583,8157884587) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (20782659/16777216:ℚ) (14040149765765,14040149765800) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw49,pw50,pw50,pw51]⟩

private def pw52 := cornerPower qLo qHi (27659089/33554432:ℚ) (7362114968496,7362114968514) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (2493265/33554432:ℚ) (162407744900,162407744908) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (5895343/33554432:ℚ) (635289432906,635289432920) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (36047697/33554432:ℚ) (11203046277642,11203046277654) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw52,pw53,pw54,pw55]⟩

private def gap4Cap : ℚ := 4*(pw43.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw43 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw56 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def pw57 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def pw58 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def shift_001110 : Fin 3 → ℚ := ![(1031659/2097152:ℚ), (-171805/2097152:ℚ), (-15419787/16777216:ℚ)]

private def mixed_001110 : ℚ := (740001/1048576:ℚ)

private def form_001110 : CornerBilinear := cornerBilinearOf 2 shift_001110 mixed_001110

private theorem check_001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001110) (cross:=mixed_001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001110) (ps:=profiles) box_001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt9 pt6 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw56,pw57,pw58] (by decide +kernel) (gx:=gap4Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_001111 : RayRectangle := box_00111.half true true

private def box_0011110 : RayRectangle := box_001111.half false false

private def pw59 := cornerPower qLo qHi (26022483/33554432:ℚ) (6683720870896,6683720870917) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (856659/33554432:ℚ) (29870796785,29870796789) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (3337645/33554432:ℚ) (257855638831,257855638840) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (38605395/33554432:ℚ) (12488814610908,12488814610929) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw43,pw15,![pw59,pw60,pw61,pw62]⟩

private def pw63 := cornerPower qLo qHi (30064325/33554432:ℚ) (8402330703247,8402330703260) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (3490107/33554432:ℚ) (276772340304,276772340314) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (704197/33554432:ℚ) (21894982783,21894982787) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (34258629/33554432:ℚ) (10334667300169,10334667300174) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw43,pw3,![pw63,pw64,pw65,pw66]⟩

private def pw67 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw68 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw68.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw68 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw69 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw70 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (by decide +kernel)

private def shift_0011110 : Fin 3 → ℚ := ![(-482335/2097152:ℚ), (-298161/1048576:ℚ), (-3966649/4194304:ℚ)]

private def mixed_0011110 : ℚ := (-672553/262144:ℚ)

private def form_0011110 : CornerBilinear := cornerBilinearOf 2 shift_0011110 mixed_0011110

private theorem check_0011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011110) (cross:=mixed_0011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011110) (ps:=profiles) box_0011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt8 pt11 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw69,pw47,pw68,pw70] (by decide +kernel) (gx:=gap5Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_0011111 : RayRectangle := box_001111.half false true

private def box_00111110 : RayRectangle := box_0011111.half true false

private def pw71 := cornerPower qLo qHi (14468593/16777216:ℚ) (7908553586590,7908553586606) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (211471/16777216:ℚ) (9759166818,9759166822) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (18662897/16777216:ℚ) (11839109547230,11839109547247) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw43,pw43,![pw71,pw72,pw72,pw73]⟩

private def pw74 := cornerPower qLo qHi (30141011/33554432:ℚ) (8436325085723,8436325085736) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (780883/33554432:ℚ) (25792677261,25792677265) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (3413421/33554432:ℚ) (267195761009,267195761018) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (34335315/33554432:ℚ) (10371357134503,10371357134508) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw3,pw43,![pw74,pw75,pw76,pw77]⟩

private def gap6Cap : ℚ := 4*(pw67.cert.values.hi)

private theorem gap6 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_uniform pw67 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw78 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def pw79 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private def shift_00111110 : Fin 3 → ℚ := ![(331527/524288:ℚ), (-192385/1048576:ℚ), (-15845717/16777216:ℚ)]

private def mixed_00111110 : ℚ := (432781/262144:ℚ)

private def form_00111110 : CornerBilinear := cornerBilinearOf 2 shift_00111110 mixed_00111110

private theorem check_00111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111110) (cross:=mixed_00111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111110) (ps:=profiles) box_00111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt13 pt10 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw69,pw78,pw47,pw79] (by decide +kernel) (gx:=gap6Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_00111111 : RayRectangle := box_0011111.half true true

private def box_001111110 : RayRectangle := box_00111111.half false false

private def pw80 := cornerPower qLo qHi (3685635/4194304:ℚ) (8147196468476,8147196468490) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (15619/4194304:ℚ) (1412913251,1412913254) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (246525/4194304:ℚ) (112003047274,112003047280) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (4472067/4194304:ℚ) (11069771713911,11069771713921) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw67,pw43,![pw80,pw81,pw82,pw83]⟩

private def pw84 := cornerPower qLo qHi (1925/2048:ℚ) (9064956981230,9064956981239) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (123/2048:ℚ) (115901065832,115901065838) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (5/2048:ℚ) (723614804,723614807) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (2053/2048:ℚ) (10038722995260,10038722995263) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw67,pw3,![pw84,pw85,pw86,pw87]⟩

private def pw88 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw89 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap7Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw89.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw89 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw90 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw91 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def shift_001111110 : Fin 3 → ℚ := ![(-426299/1048576:ℚ), (-883949/2097152:ℚ), (-16236859/16777216:ℚ)]

private def mixed_001111110 : ℚ := (-926981/131072:ℚ)

private def form_001111110 : CornerBilinear := cornerBilinearOf 2 shift_001111110 mixed_001111110

private theorem check_001111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_001111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111110) (cross:=mixed_001111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111110) (ps:=profiles) box_001111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt12 pt15 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw90,pw68,pw89,pw91] (by decide +kernel) (gx:=gap7Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_001111111 : RayRectangle := box_00111111.half false true

private def box_0011111110 : RayRectangle := box_001111111.half true false

private def pw92 := cornerPower qLo qHi (15506139/16777216:ℚ) (8826094423913,8826094423924) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (222501/16777216:ℚ) (10578169790,10578169793) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (17603291/16777216:ℚ) (10791565810038,10791565810046) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw67,pw67,![pw92,pw93,pw93,pw94]⟩

private def pw95 := cornerPower qLo qHi (7890707/8388608:ℚ) (9075723025682,9075723025691) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (26387/8388608:ℚ) (1081305766,1081305769) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (497901/8388608:ℚ) (113754649164,113754649171) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (8414995/8388608:ℚ) (10049902041324,10049902041327) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw3,pw67,![pw95,pw96,pw97,pw98]⟩

private def gap8Cap : ℚ := 4*(pw88.cert.values.hi)

private theorem gap8 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_uniform pw88 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw99 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def pw100 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def shift_0011111110 : Fin 3 → ℚ := ![(603407/1048576:ℚ), (-373241/1048576:ℚ), (-16207429/16777216:ℚ)]

private def mixed_0011111110 : ℚ := (105381/65536:ℚ)

private def form_0011111110 : CornerBilinear := cornerBilinearOf 2 shift_0011111110 mixed_0011111110

private theorem check_0011111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0011111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011111110) (cross:=mixed_0011111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011111110) (ps:=profiles) box_0011111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt17 pt14 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw90,pw99,pw68,pw100] (by decide +kernel) (gx:=gap8Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_0011111111 : RayRectangle := box_001111111.half true true

private def pw101 := cornerPower qLo qHi (16585783/16777216:ℚ) (9819755591011,9819755591015) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (191433/16777216:ℚ) (8334670808,8334670811) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw101,pw102,pw102,pw101]⟩

private def pw103 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw104 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def shift_0011111111 : Fin 3 → ℚ := ![(-291895/524288:ℚ), (-280081/524288:ℚ), (-8197175/8388608:ℚ)]

private def mixed_0011111111 : ℚ := (-135227/8192:ℚ)

private def form_0011111111 : CornerBilinear := cornerBilinearOf 2 shift_0011111111 mixed_0011111111

private theorem check_0011111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0011111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011111111) (cross:=mixed_0011111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011111111) (ps:=profiles) box_0011111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt16 pt18 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw89,pw89,pw104] (by decide +kernel) (gx:=gap8Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_001111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_001111111 :=
  adaptiveCornerCheck_split box_001111111 true check_0011111110 check_0011111111

private theorem check_00111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00111111 :=
  adaptiveCornerCheck_split box_00111111 false check_001111110 check_001111111

private theorem check_0011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0011111 :=
  adaptiveCornerCheck_split box_0011111 true check_00111110 check_00111111

private theorem check_001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_001111 :=
  adaptiveCornerCheck_split box_001111 false check_0011110 check_0011111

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

private def box_01000 : RayRectangle := box_0100.half true false

private def pw105 := cornerPower qLo qHi (17579365/33554432:ℚ) (3589442456661,3589442456688) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (24363675/33554432:ℚ) (6021143374071,6021143374094) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (42745189/33554432:ℚ) (14677049444394,14677049444435) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw105,pw106,pw105,pw107]⟩

private def pw108 := cornerPower qLo qHi (26286675/33554432:ℚ) (6791589239225,6791589239246) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (15656365/33554432:ℚ) (2987335310697,2987335310724) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (9509459/33554432:ℚ) (1355451290980,1355451291001) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (34675283/33554432:ℚ) (10534589307539,10534589307545) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw108,pw109,pw110,pw111]⟩

private def gap9Cap : ℚ := 4*(pw43.cert.values.hi)

private theorem gap9 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_uniform pw43 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw112 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw113 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def pw114 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def pw115 := cornerPower (2-qHi) (2-qLo) (16/23:ℚ) (8601750288023,8601750288059) (by decide +kernel)

private def shift_01000 : Fin 3 → ℚ := ![(-199785/4194304:ℚ), (374061/2097152:ℚ), (-14770587/16777216:ℚ)]

private def mixed_01000 : ℚ := (20217/524288:ℚ)

private def form_01000 : CornerBilinear := cornerBilinearOf 2 shift_01000 mixed_01000

private theorem check_01000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01000) (cross:=mixed_01000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01000) (ps:=profiles) box_01000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt20 pt3 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw112,pw113,pw114,pw115] (by decide +kernel) (gx:=gap0Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_01001 : RayRectangle := box_0100.half true true

private def pw116 := cornerPower qLo qHi (10600075/16777216:ℚ) (4829933036147,4829933036174) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (14565749/16777216:ℚ) (7992889141701,7992889141716) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (18988683/16777216:ℚ) (12168338340196,12168338340215) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw116,pw117,pw116,pw118]⟩

private def pw119 := cornerPower qLo qHi (15133079/16777216:ℚ) (8491910610426,8491910610439) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (10032745/16777216:ℚ) (4426675432960,4426675432988) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (6744471/16777216:ℚ) (2358936304565,2358936304590) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw119,pw120,pw121,pw119]⟩

private def gap10Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw44.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw122 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw123 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def pw124 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (by decide +kernel)

private def shift_01001 : Fin 3 → ℚ := ![(9999/2097152:ℚ), (-143877/4194304:ℚ), (-3469647/4194304:ℚ)]

private def mixed_01001 : ℚ := (-179349/1048576:ℚ)

private def form_01001 : CornerBilinear := cornerBilinearOf 2 shift_01001 mixed_01001

private theorem check_01001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01001) (cross:=mixed_01001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01001) (ps:=profiles) box_01001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt22 pt21 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw69,pw122,pw123,pw124] (by decide +kernel) (gx:=gap0Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_0100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0100 :=
  adaptiveCornerCheck_split box_0100 true check_01000 check_01001

private def box_0101 : RayRectangle := box_010.half true true

private def box_01010 : RayRectangle := box_0101.half false false

private def box_010100 : RayRectangle := box_01010.half true false

private def pw125 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (24832259/33554432:ℚ) (6205718159270,6205718159293) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (33887997/33554432:ℚ) (10158018798150,10158018798154) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (33220867/33554432:ℚ) (9842897444035,9842897444039) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw0,pw125,![pw126,pw127,pw126,pw128]⟩

private def pw129 := cornerPower qLo qHi (25483977/33554432:ℚ) (6465832076145,6465832076167) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (24847671/33554432:ℚ) (6211823819494,6211823819517) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (17095369/33554432:ℚ) (3434075144068,3434075144096) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (33872585/33554432:ℚ) (10150697580340,10150697580344) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw125,pw7,![pw129,pw130,pw131,pw132]⟩

private def pw133 := cornerPower qLo qHi (29579791/33554432:ℚ) (8188714135274,8188714135288) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (29140465/33554432:ℚ) (7996788976668,7996788976684) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (21191183/33554432:ℚ) (4826695500165,4826695500192) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw125,pw125,![pw133,pw134,pw135,pw133]⟩

private def gap11Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw113.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw113 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap12Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw16.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw136 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def shift_010100 : Fin 3 → ℚ := ![(837887/4194304:ℚ), (-1292625/4194304:ℚ), (-165381/262144:ℚ)]

private def mixed_010100 : ℚ := (-463705/1048576:ℚ)

private def form_010100 : CornerBilinear := cornerBilinearOf 2 shift_010100 mixed_010100

private theorem check_010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010100) (cross:=mixed_010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010100) (ps:=profiles) box_010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt24 pt25 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw69,pw136,pw113,pw79] (by decide +kernel) (gx:=gap11Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_010101 : RayRectangle := box_01010.half true true

private def box_0101010 : RayRectangle := box_010101.half false false

private def pw137 := cornerPower qLo qHi (1812231/2097152:ℚ) (7933913428621,7933913428636) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (2382073/2097152:ℚ) (12237375886890,12237375886910) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw137,pw138,pw137,pw137]⟩

private def pw139 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (27466433/33554432:ℚ) (7281003972934,7281003972952) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (31253823/33554432:ℚ) (8935298563440,8935298563450) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (23272129/33554432:ℚ) (5599221191259,5599221191284) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (31660737/33554432:ℚ) (9120385277272,9120385277281) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw139,pw125,![pw140,pw141,pw142,pw143]⟩

private def pw144 := cornerPower qLo qHi (7772443/8388608:ℚ) (8861075982274,8861075982284) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (9004773/8388608:ℚ) (11188959270653,11188959270664) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (6723867/8388608:ℚ) (7042573803994,7042573804014) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw139,pw0,![pw144,pw145,pw146,pw146]⟩

private def gap13Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw122.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw122 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap14Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw113.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw113 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw147 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def shift_0101010 : Fin 3 → ℚ := ![(-539329/524288:ℚ), (4351651/4194304:ℚ), (-7400119/4194304:ℚ)]

private def mixed_0101010 : ℚ := (270049/262144:ℚ)

private def form_0101010 : CornerBilinear := cornerBilinearOf 2 shift_0101010 mixed_0101010

private theorem check_0101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101010) (cross:=mixed_0101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101010) (ps:=profiles) box_0101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt27 pt28 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw147,pw79,pw122,pw103] (by decide +kernel) (gx:=gap13Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_0101011 : RayRectangle := box_010101.half false true

private def pw148 := cornerPower qLo qHi (33199677/33554432:ℚ) (9832948410168,9832948410172) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (33909187/33554432:ℚ) (10168087940327,10168087940331) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (24811069/33554432:ℚ) (6197327089189,6197327089212) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw125,pw0,![pw148,pw149,pw150,pw150]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw113.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw113 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0101011 : Fin 3 → ℚ := ![(-26565/2097152:ℚ), (9299/65536:ℚ), (-14685219/16777216:ℚ)]

private def mixed_0101011 : ℚ := (3453/524288:ℚ)

private def form_0101011 : CornerBilinear := cornerBilinearOf 2 shift_0101011 mixed_0101011

private theorem check_0101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101011) (cross:=mixed_0101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101011) (ps:=profiles) box_0101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt29 pt26 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw100,pw112,pw90] (by decide +kernel) (gx:=gap15Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010101 :=
  adaptiveCornerCheck_split box_010101 false check_0101010 check_0101011

private theorem check_01010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01010 :=
  adaptiveCornerCheck_split box_01010 true check_010100 check_010101

private def box_01011 : RayRectangle := box_0101.half false true

private def box_010110 : RayRectangle := box_01011.half true false

private def box_0101100 : RayRectangle := box_010110.half false false

private def pw151 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (7025453/8388608:ℚ) (7549761172134,7549761172152) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (5557459/8388608:ℚ) (5206994240037,5206994240062) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (3879725/8388608:ℚ) (2945869888975,2945869889002) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (8074029/8388608:ℚ) (9412180862670,9412180862676) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw151,pw7,![pw152,pw153,pw154,pw155]⟩

private def pw156 := cornerPower qLo qHi (31711981/33554432:ℚ) (9143793027529,9143793027537) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (27008275/33554432:ℚ) (7089448609318,7089448609337) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (19129069/33554432:ℚ) (4103744372161,4103744372188) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (27517677/33554432:ℚ) (7302546065130,7302546065149) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw151,pw125,![pw156,pw157,pw158,pw159]⟩

private def pw160 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def gap16Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-5/8:ℚ) pw160.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw160 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0101100 : Fin 3 → ℚ := ![(-1491973/2097152:ℚ), (376545/524288:ℚ), (-22049883/16777216:ℚ)]

private def mixed_0101100 : ℚ := (485645/524288:ℚ)

private def form_0101100 : CornerBilinear := cornerBilinearOf 2 shift_0101100 mixed_0101100

private theorem check_0101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101100) (cross:=mixed_0101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101100) (ps:=profiles) box_0101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt26 pt31 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw90,pw122,pw123,pw136] (by decide +kernel) (gx:=gap16Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_0101101 : RayRectangle := box_010110.half false true

private def box_01011010 : RayRectangle := box_0101101.half true false

private def pw161 := cornerPower qLo qHi (29906315/33554432:ℚ) (8332445814460,8332445814474) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (24619637/33554432:ℚ) (6121711689153,6121711689176) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (17323403/33554432:ℚ) (3506960095108,3506960095136) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw151,pw151,![pw161,pw162,pw163,pw161]⟩

private def pw164 := cornerPower qLo qHi (32063977/33554432:ℚ) (9305178793630,9305178793637) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (22461975/33554432:ℚ) (5293439358618,5293439358643) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (15286761/33554432:ℚ) (2876333598508,2876333598535) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (27869673/33554432:ℚ) (7451152701416,7451152701433) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw7,pw151,![pw164,pw165,pw166,pw167]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap18Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw16.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01011010 : Fin 3 → ℚ := ![(-46965/1048576:ℚ), (326069/2097152:ℚ), (-7530997/8388608:ℚ)]

private def mixed_01011010 : ℚ := (1671/65536:ℚ)

private def form_01011010 : CornerBilinear := cornerBilinearOf 2 shift_01011010 mixed_01011010

private theorem check_01011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01011010) (cross:=mixed_01011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01011010) (ps:=profiles) box_01011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt33 pt23 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw90,pw113,pw114,pw90] (by decide +kernel) (gx:=gap17Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_01011011 : RayRectangle := box_0101101.half true true

private def box_010110110 : RayRectangle := box_01011011.half false false

private def pw168 := cornerPower qLo qHi (9/16:ℚ) (4017478628693,4017478628721) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (15491163/16777216:ℚ) (8812587482828,8812587482838) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (11771813/16777216:ℚ) (5703106112027,5703106112051) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (8151131/16777216:ℚ) (3185011828832,3185011828860) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (14442587/16777216:ℚ) (7886035323861,7886035323877) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw168,pw151,![pw169,pw170,pw171,pw172]⟩

private def pw173 := cornerPower qLo qHi (4098181/4194304:ℚ) (9639208593541,9639208593547) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (3241851/4194304:ℚ) (6648064596774,6648064596795) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (2263173/4194304:ℚ) (3761159385557,3761159385585) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (3311749/4194304:ℚ) (6876681335585,6876681335605) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw168,pw125,![pw173,pw174,pw175,pw176]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-9/16:ℚ) pw33.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-9/16:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw33 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap20Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw160.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw160 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_010110110 : Fin 3 → ℚ := ![(-40155/1048576:ℚ), (158463/1048576:ℚ), (-14988079/16777216:ℚ)]

private def mixed_010110110 : ℚ := (159/8192:ℚ)

private def form_010110110 : CornerBilinear := cornerBilinearOf 2 shift_010110110 mixed_010110110

private theorem check_010110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010110110) (cross:=mixed_010110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010110110) (ps:=profiles) box_010110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt32 pt35 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw112,pw18,pw69] (by decide +kernel) (gx:=gap19Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_010110111 : RayRectangle := box_01011011.half false true

private theorem check_010110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010110111 :=
  adaptiveCornerCheck_omitted (r:=box_010110111) (main:=2) ![⟨(3669518874201,3669518874229),
    (7142184228789,7142184228836),
    (6666666666663,6666666666715)⟩,⟨(5521833861285,5521833861310),
    (7596218781107,7596218781148),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01011011 :=
  adaptiveCornerCheck_split box_01011011 false check_010110110 check_010110111

private theorem check_0101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101101 :=
  adaptiveCornerCheck_split box_0101101 true check_01011010 check_01011011

private theorem check_010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010110 :=
  adaptiveCornerCheck_split box_010110 false check_0101100 check_0101101

private def box_010111 : RayRectangle := box_01011.half true true

private def box_0101110 : RayRectangle := box_010111.half false false

private def box_01011100 : RayRectangle := box_0101110.half true false

private def box_010111000 : RayRectangle := box_01011100.half false false

private def pw177 := cornerPower qLo qHi (15694789/16777216:ℚ) (8996891626988,8996891626998) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (15762491/16777216:ℚ) (9058480854991,9058480855000) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (11500485/16777216:ℚ) (5496170819425,5496170819450) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (13597637/16777216:ℚ) (7167404984479,7167404984498) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw125,pw139,![pw177,pw178,pw179,pw180]⟩

private def pw181 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (7660869/8388608:ℚ) (8660314686048,8660314686059) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (7019195/8388608:ℚ) (7539105023850,7539105023867) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (5039429/8388608:ℚ) (4458966570342,4458966570369) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (7136581/8388608:ℚ) (7739913489834,7739913489850) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw181,pw125,![pw182,pw183,pw184,pw185]⟩

private def pw186 := cornerPower qLo qHi (32451841/33554432:ℚ) (9484213437283,9484213437289) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (30462719/33554432:ℚ) (8579487170596,8579487170608) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (21966081/33554432:ℚ) (5109414804639,5109414804665) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (26160385/33554432:ℚ) (6739946102409,6739946102430) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw181,pw139,![pw186,pw187,pw188,pw189]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-11/16:ℚ) pw17.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-11/16:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap22Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw113.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw113 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_010111000 : Fin 3 → ℚ := ![(-23641/1048576:ℚ), (304429/2097152:ℚ), (-14810457/16777216:ℚ)]

private def mixed_010111000 : ℚ := (711/65536:ℚ)

private def form_010111000 : CornerBilinear := cornerBilinearOf 2 shift_010111000 mixed_010111000

private theorem check_010111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010111000) (cross:=mixed_010111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010111000) (ps:=profiles) box_010111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt37 pt38 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw90,pw90,pw17,pw69] (by decide +kernel) (gx:=gap21Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private def box_010111001 : RayRectangle := box_01011100.half false true

private theorem check_010111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010111001 :=
  adaptiveCornerCheck_omitted (r:=box_010111001) (main:=2) ![⟨(5129342821721,5129342821747),
    (8031758343689,8031758343724),
    (7596218781107,7596218781148)⟩,⟨(7195706193738,7195706193757),
    (8451144436577,8451144436606),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01011100 :=
  adaptiveCornerCheck_split box_01011100 false check_010111000 check_010111001

private def box_01011101 : RayRectangle := box_0101110.half true true

private theorem check_01011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01011101 :=
  adaptiveCornerCheck_omitted (r:=box_01011101) (main:=2) ![⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(9027666856548,9027666856557),
    (9248618931175,9248618931191),
    (10000000000000,10000000000000)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (7596218781107,7596218781148),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101110 :=
  adaptiveCornerCheck_split box_0101110 true check_01011100 check_01011101

private def box_0101111 : RayRectangle := box_010111.half false true

private theorem check_0101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101111 :=
  adaptiveCornerCheck_omitted (r:=box_0101111) (main:=2) ![⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (6666666666663,6666666666715),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010111 :=
  adaptiveCornerCheck_split box_010111 false check_0101110 check_0101111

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

private def pw190 := cornerPower qLo qHi (31159715/33554432:ℚ) (8892692770726,8892692770736) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (10783325/33554432:ℚ) (1654313942178,1654313942201) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (5993891/33554432:ℚ) (652203290725,652203290740) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw190,pw191,pw192,pw190]⟩

private def pw193 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private def shift_011000 : Fin 3 → ℚ := ![(-530909/4194304:ℚ), (23225/262144:ℚ), (-15432835/16777216:ℚ)]

private def mixed_011000 : ℚ := (-147827/1048576:ℚ)

private def form_011000 : CornerBilinear := cornerBilinearOf 2 shift_011000 mixed_011000

private theorem check_011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011000) (cross:=mixed_011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011000) (ps:=profiles) box_011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt21 pt8 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw147,pw32,pw57,pw193] (by decide +kernel) (gx:=gap3Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_011001 : RayRectangle := box_01100.half true true

private def box_0110010 : RayRectangle := box_011001.half false false

private def pw194 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (446021/524288:ℚ) (7739492349708,7739492349725) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (209339/524288:ℚ) (2333695090069,2333695090095) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (118341/524288:ℚ) (944985769619,944985769637) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (511557/524288:ℚ) (9617874843183,9617874843188) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw194,pw15,![pw195,pw196,pw197,pw198]⟩

private def pw199 := cornerPower qLo qHi (16228509/16777216:ℚ) (9486611604152,9486611604159) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (8937315/16777216:ℚ) (3685466090762,3685466090790) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (5742749/16777216:ℚ) (1828274335460,1828274335484) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (14131357/16777216:ℚ) (7618389818687,7618389818704) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw194,pw7,![pw199,pw200,pw201,pw202]⟩

private def pw203 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def gap23Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-3/8:ℚ) pw203.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw203 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw204 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def shift_0110010 : Fin 3 → ℚ := ![(-114663/1048576:ℚ), (486057/4194304:ℚ), (-927243/1048576:ℚ)]

private def mixed_0110010 : ℚ := (67809/524288:ℚ)

private def form_0110010 : CornerBilinear := cornerBilinearOf 2 shift_0110010 mixed_0110010

private theorem check_0110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110010) (cross:=mixed_0110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110010) (ps:=profiles) box_0110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt23 pt41 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw90,pw160,pw204,pw104] (by decide +kernel) (gx:=gap23Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_0110011 : RayRectangle := box_011001.half false true

private def box_01100110 : RayRectangle := box_0110011.half true false

private def pw205 := cornerPower qLo qHi (30674033/33554432:ℚ) (8674006215975,8674006215987) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (15463311/33554432:ℚ) (2929162637238,2929162637266) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (9702513/33554432:ℚ) (1399323535495,1399323535517) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw194,pw194,![pw205,pw206,pw207,pw205]⟩

private def pw208 := cornerPower qLo qHi (32912305/33554432:ℚ) (9698389911830,9698389911835) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (13225039/33554432:ℚ) (2286208149989,2286208150014) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (7746481/33554432:ℚ) (979356623092,979356623111) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (28718001/33554432:ℚ) (7813819478714,7813819478730) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw15,pw194,![pw208,pw209,pw210,pw211]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-1/4:ℚ) pw44.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap25Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw44.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01100110 : Fin 3 → ℚ := ![(-1269417/2097152:ℚ), (137095/262144:ℚ), (-17610457/16777216:ℚ)]

private def mixed_01100110 : ℚ := (376099/262144:ℚ)

private def form_01100110 : CornerBilinear := cornerBilinearOf 2 shift_01100110 mixed_01100110

private theorem check_01100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100110) (cross:=mixed_01100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100110) (ps:=profiles) box_01100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt43 pt40 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw32,pw57,pw103] (by decide +kernel) (gx:=gap24Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private def box_01100111 : RayRectangle := box_0110011.half true true

private def box_011001110 : RayRectangle := box_01100111.half false false

private def box_0110011100 : RayRectangle := box_011001110.half true false

private def pw212 := cornerPower qLo qHi (7/16:ℚ) (2697513854924,2697513854951) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (7891189/8388608:ℚ) (9076601722604,9076601722613) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (4167435/8388608:ℚ) (3299552206662,3299552206690) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (2648309/8388608:ℚ) (1608331638111,1608331638134) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (7366901/8388608:ℚ) (8139544175195,8139544175209) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw194,pw212,![pw213,pw214,pw215,pw216]⟩

private def pw217 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (31788291/33554432:ℚ) (9178691700389,9178691700397) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (14349053/33554432:ℚ) (2601747172440,2601747172466) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (8719619/33554432:ℚ) (1181399873936,1181399873956) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (29691139/33554432:ℚ) (8237624360887,8237624360901) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw217,pw194,![pw218,pw219,pw220,pw221]⟩

private def pw222 := cornerPower qLo qHi (8168719/8388608:ℚ) (9587733682595,9587733682601) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (3889905/8388608:ℚ) (2958130509028,2958130509055) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (2401551/8388608:ℚ) (1377372483452,1377372483474) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (7120143/8388608:ℚ) (7711676323949,7711676323965) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw217,pw212,![pw222,pw223,pw224,pw225]⟩

private def gap26Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-5/16:ℚ) pw57.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-5/16:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw57 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap27Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (7/16:ℚ) pw203.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((7/16:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw203 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110011100 : Fin 3 → ℚ := ![(-45255/524288:ℚ), (182681/1048576:ℚ), (-15386995/16777216:ℚ)]

private def mixed_0110011100 : ℚ := (2069/32768:ℚ)

private def form_0110011100 : CornerBilinear := cornerBilinearOf 2 shift_0110011100 mixed_0110011100

private theorem check_0110011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110011100) (cross:=mixed_0110011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110011100) (ps:=profiles) box_0110011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt45 pt46 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw16,pw46,pw147] (by decide +kernel) (gx:=gap26Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private def box_0110011101 : RayRectangle := box_011001110.half true true

private theorem check_0110011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110011101 :=
  adaptiveCornerCheck_omitted (r:=box_0110011101) (main:=2) ![⟨(1840611287094,1840611287117),
    (5634096291049,5634096291111),
    (5064145854069,5064145854135)⟩,⟨(3009222285514,3009222285541),
    (6165745954114,6165745954171),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (8856253776909,8856253776931),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_011001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011001110 :=
  adaptiveCornerCheck_split box_011001110 true check_0110011100 check_0110011101

private def box_011001111 : RayRectangle := box_01100111.half false true

private theorem check_011001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011001111 :=
  adaptiveCornerCheck_omitted (r:=box_011001111) (main:=2) ![⟨(1339159542896,1339159542917),
    (5064145854069,5064145854135),
    (4444444444440,4444444444509)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01100111 :=
  adaptiveCornerCheck_split box_01100111 false check_011001110 check_011001111

private theorem check_0110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110011 :=
  adaptiveCornerCheck_split box_0110011 true check_01100110 check_01100111

private theorem check_011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011001 :=
  adaptiveCornerCheck_split box_011001 false check_0110010 check_0110011

private theorem check_01100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_split box_01100 true check_011000 check_011001

private def box_01101 : RayRectangle := box_0110.half false true

private def box_011010 : RayRectangle := box_01101.half true false

private def box_0110100 : RayRectangle := box_011010.half false false

private def box_01101000 : RayRectangle := box_0110100.half true false

private def pw226 := cornerPower qLo qHi (7285411/8388608:ℚ) (7997301787387,7997301787402) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (2151773/8388608:ℚ) (1157326893976,1157326893996) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (993955/8388608:ℚ) (340261255432,340261255443) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (8333987/8388608:ℚ) (9896994571594,9896994571598) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw15,pw43,![pw226,pw227,pw228,pw229]⟩

private def pw230 := cornerPower qLo qHi (15902655/16777216:ℚ) (9186481649641,9186481649650) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (2971713/16777216:ℚ) (643521458592,643521458607) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (1222591/16777216:ℚ) (157471625771,157471625779) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw43,pw43,![pw230,pw231,pw232,pw230]⟩

private def gap28Cap : ℚ := 4*(pw67.cert.values.hi)

private theorem gap28 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_uniform pw67 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw233 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def shift_01101000 : Fin 3 → ℚ := ![(-482335/2097152:ℚ), (67997/524288:ℚ), (-3966649/4194304:ℚ)]

private def mixed_01101000 : ℚ := (-84179/262144:ℚ)

private def form_01101000 : CornerBilinear := cornerBilinearOf 2 shift_01101000 mixed_01101000

private theorem check_01101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101000) (cross:=mixed_01101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101000) (ps:=profiles) box_01101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt48 pt12 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw90,pw233,pw68,pw100] (by decide +kernel) (gx:=gap5Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private def box_01101001 : RayRectangle := box_0110100.half true true

private def box_011010010 : RayRectangle := box_01101001.half false false

private def pw234 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (30603537/33554432:ℚ) (8642431445931,8642431445942) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (7145199/33554432:ℚ) (861636965410,861636965427) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (3340561/33554432:ℚ) (258212791541,258212791551) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (32700689/33554432:ℚ) (9599741382126,9599741382132) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw234,pw43,![pw235,pw236,pw237,pw238]⟩

private def pw239 := cornerPower qLo qHi (16155303/16777216:ℚ) (9418874841392,9418874841399) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (4816217/16777216:ℚ) (1383338211475,1383338211497) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (2523815/16777216:ℚ) (496719236114,496719236127) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (15106727/16777216:ℚ) (8468485082518,8468485082531) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw234,pw15,![pw239,pw240,pw241,pw242]⟩

private def gap29Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-3/16:ℚ) pw47.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-3/16:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw47 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap30Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw68.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw68 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011010010 : Fin 3 → ℚ := ![(-724319/1048576:ℚ), (1323089/2097152:ℚ), (-17437937/16777216:ℚ)]

private def mixed_011010010 : ℚ := (155501/65536:ℚ)

private def form_011010010 : CornerBilinear := cornerBilinearOf 2 shift_011010010 mixed_011010010

private theorem check_011010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010010) (cross:=mixed_011010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010010) (ps:=profiles) box_011010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt40 pt50 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw90,pw46,pw47,pw103] (by decide +kernel) (gx:=gap29Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private def box_011010011 : RayRectangle := box_01101001.half false true

private def box_0110100110 : RayRectangle := box_011010011.half true false

private def pw243 := cornerPower qLo qHi (15726113/16777216:ℚ) (9025368125421,9025368125430) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (4196831/16777216:ℚ) (1112172313783,1112172313802) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (2094625/16777216:ℚ) (369663275885,369663275896) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw234,pw234,![pw243,pw244,pw245,pw243]⟩

private def pw246 := cornerPower qLo qHi (32634523/33554432:ℚ) (9568973377098,9568973377103) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (7211365/33554432:ℚ) (874317484631,874317484649) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (3274395/33554432:ℚ) (250153775996,250153776005) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (30537371/33554432:ℚ) (8612834738811,8612834738822) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw43,pw234,![pw246,pw247,pw248,pw249]⟩

private def gap31Cap : ℚ := cornerBlendUpper qHi (-3/16:ℚ) (-1/8:ℚ) pw68.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((-3/16:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw68 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap32Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (3/16:ℚ) pw68.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw68 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110100110 : Fin 3 → ℚ := ![(-192149/1048576:ℚ), (258315/1048576:ℚ), (-7925559/8388608:ℚ)]

private def mixed_0110100110 : ℚ := (4869/16384:ℚ)

private def form_0110100110 : CornerBilinear := cornerBilinearOf 2 shift_0110100110 mixed_0110100110

private theorem check_0110100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110100110) (cross:=mixed_0110100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110100110) (ps:=profiles) box_0110100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt52 pt49 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw233,pw68,pw103] (by decide +kernel) (gx:=gap31Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private def box_0110100111 : RayRectangle := box_011010011.half true true

private def box_01101001110 : RayRectangle := box_0110100111.half false false

private def pw250 := cornerPower qLo qHi (5/32:ℚ) (527515193131,527515193144) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (16020237/16777216:ℚ) (9294370515837,9294370515844) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (3902707/16777216:ℚ) (991191894304,991191894323) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (1864461/16777216:ℚ) (307384335210,307384335220) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (15495949/16777216:ℚ) (8816903173845,8816903173856) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw250,pw234,![pw251,pw252,pw253,pw254]⟩

private def pw255 := cornerPower qLo qHi (32892189/33554432:ℚ) (9688996479525,9688996479530) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (9050851/33554432:ℚ) (1253315713017,1253315713038) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (4580637/33554432:ℚ) (425879138399,425879138411) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (29746461/33554432:ℚ) (8261964807345,8261964807359) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw250,pw15,![pw255,pw256,pw257,pw258]⟩

private def pw259 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def pw260 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def gap33Cap : ℚ := cornerBlendUpper qHi (-3/16:ℚ) (-5/32:ℚ) pw260.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((-3/16:ℚ):ℝ) ((-5/32:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw260 (B:=(5/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap34Cap : ℚ := cornerBlendUpper qHi (3/16:ℚ) (1/4:ℚ) pw47.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((3/16:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw47 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01101001110 : Fin 3 → ℚ := ![(-83955/524288:ℚ), (115093/524288:ℚ), (-984333/1048576:ℚ)]

private def mixed_01101001110 : ℚ := (6665/32768:ℚ)

private def form_01101001110 : CornerBilinear := cornerBilinearOf 2 shift_01101001110 mixed_01101001110

private theorem check_01101001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101001110) (cross:=mixed_01101001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101001110) (ps:=profiles) box_01101001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt52 pt51 pt54 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw57,pw260,pw147] (by decide +kernel) (gx:=gap33Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private def box_01101001111 : RayRectangle := box_0110100111.half false true

private theorem check_01101001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101001111 :=
  adaptiveCornerCheck_omitted (r:=box_01101001111) (main:=2) ![⟨(446386514298,446386514310),
    (3376097236044,3376097236114),
    (2962962962958,2962962963027)⟩,⟨(899171284973,899171284991),
    (3756064194031,3756064194101),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8790356821163,8790356821174),
    (9248618931175,9248618931191),
    (9815995952123,9815995952130)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0110100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110100111 :=
  adaptiveCornerCheck_split box_0110100111 false check_01101001110 check_01101001111

private theorem check_011010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010011 :=
  adaptiveCornerCheck_split box_011010011 true check_0110100110 check_0110100111

private theorem check_01101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101001 :=
  adaptiveCornerCheck_split box_01101001 false check_011010010 check_011010011

private theorem check_0110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110100 :=
  adaptiveCornerCheck_split box_0110100 true check_01101000 check_01101001

private def box_0110101 : RayRectangle := box_011010.half false true

private def box_01101010 : RayRectangle := box_0110101.half true false

private def box_011010100 : RayRectangle := box_01101010.half false false

private def box_0110101000 : RayRectangle := box_011010100.half true false

private def pw261 := cornerPower qLo qHi (30867777/33554432:ℚ) (8761001752120,8761001752131) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (4783807/33554432:ℚ) (456204306369,456204306382) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (1507649/33554432:ℚ) (73171648070,73171648076) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (32964929/33554432:ℚ) (9722979270159,9722979270164) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw43,pw67,![pw261,pw262,pw263,pw264]⟩

private def pw265 := cornerPower qLo qHi (32286709/33554432:ℚ) (9407836029536,9407836029543) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (3364875/33554432:ℚ) (261197874241,261197874250) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (829429/33554432:ℚ) (28379957399,28379957403) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw67,pw67,![pw265,pw266,pw267,pw265]⟩

private def gap35Cap : ℚ := 4*(pw88.cert.values.hi)

private theorem gap35 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_uniform pw88 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0110101000 : Fin 3 → ℚ := ![(-426299/1048576:ℚ), (178505/524288:ℚ), (-16236859/16777216:ℚ)]

private def mixed_0110101000 : ℚ := (55943/65536:ℚ)

private def form_0110101000 : CornerBilinear := cornerBilinearOf 2 shift_0110101000 mixed_0110101000

private theorem check_0110101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101000) (cross:=mixed_0110101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101000) (ps:=profiles) box_0110101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt56 pt16 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw90,pw260,pw89,pw136] (by decide +kernel) (gx:=gap7Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private def box_0110101001 : RayRectangle := box_011010100.half true true

private def pw268 := cornerPower qLo qHi (33044199/33554432:ℚ) (9760062735018,9760062735022) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (4704537/33554432:ℚ) (444280943722,444280943734) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (1586919/33554432:ℚ) (79362512805,79362512811) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (30947047/33554432:ℚ) (8796688109968,8796688109979) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw67,pw43,![pw268,pw269,pw270,pw271]⟩

private def gap36Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw89.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw89 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110101001 : Fin 3 → ℚ := ![(-550399/1048576:ℚ), (471129/1048576:ℚ), (-8175489/8388608:ℚ)]

private def mixed_0110101001 : ℚ := (180043/65536:ℚ)

private def form_0110101001 : CornerBilinear := cornerBilinearOf 2 shift_0110101001 mixed_0110101001

private theorem check_0110101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101001) (cross:=mixed_0110101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101001) (ps:=profiles) box_0110101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt56 pt49 pt57 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw47,pw78,pw103] (by decide +kernel) (gx:=gap7Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private theorem check_011010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010100 :=
  adaptiveCornerCheck_split box_011010100 true check_0110101000 check_0110101001

private def box_011010101 : RayRectangle := box_01101010.half false true

private def box_0110101010 : RayRectangle := box_011010101.half true false

private def box_01101010100 : RayRectangle := box_0110101010.half false false

private def pw272 := cornerPower qLo qHi (253399/262144:ℚ) (9476446988386,9476446988393) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (8745/262144:ℚ) (45641394674,45641394678) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (553/262144:ℚ) (574029084,574029087) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (261591/262144:ℚ) (9966585414253,9966585414256) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw88,pw3,![pw272,pw273,pw274,pw275]⟩

private def pw276 := cornerPower qLo qHi (2060559/2097152:ℚ) (9724856282926,9724856282931) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (167665/2097152:ℚ) (182389134767,182389134775) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (28943/2097152:ℚ) (11267637444,11267637448) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (1995023/2097152:ℚ) (9239210030254,9239210030261) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw88,pw67,![pw276,pw277,pw278,pw279]⟩

private def gap37Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw99.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw99 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01101010100 : Fin 3 → ℚ := ![(-2903/4096:ℚ), (728341/1048576:ℚ), (-64663/65536:ℚ)]

private def mixed_01101010100 : ℚ := (213637/32768:ℚ)

private def form_01101010100 : CornerBilinear := cornerBilinearOf 2 shift_01101010100 mixed_01101010100

private theorem check_01101010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101010100) (cross:=mixed_01101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101010100) (ps:=profiles) box_01101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt57 pt59 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw68,pw99,pw136] (by decide +kernel) (gx:=gap37Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private def box_01101010101 : RayRectangle := box_0110101010.half false true

private def box_011010101010 : RayRectangle := box_01101010101.half true false

private def box_0110101010100 : RayRectangle := box_011010101010.half false false

private def pw280 := cornerPower qLo qHi (16333061/16777216:ℚ) (9583662753725,9583662753730) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (968443/16777216:ℚ) (108841070675,108841070681) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (80133/16777216:ℚ) (2096269277,2096269280) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw88,pw88,![pw280,pw281,pw282,pw280]⟩

private def pw283 := cornerPower qLo qHi (16397147/16777216:ℚ) (9643331091532,9643331091538) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (380069/16777216:ℚ) (24715114470,24715114474) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (117925/16777216:ℚ) (3867185749,3867185752) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (16659291/16777216:ℚ) (9888824175163,9888824175166) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw259,pw3,![pw283,pw284,pw285,pw286]⟩

private def pw287 := cornerPower qLo qHi (33069941/33554432:ℚ) (9772116357601,9772116357605) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (1533067/33554432:ℚ) (75136520155,75136520161) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (39797/33554432:ℚ) (230440559,230440562) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (32545653/33554432:ℚ) (9527705125213,9527705125219) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw259,pw88,![pw287,pw288,pw289,pw290]⟩

private def pw291 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def pw292 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap38Cap : ℚ := cornerBlendUpper qHi (-1/32:ℚ) (-1/64:ℚ) pw292.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw292 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap39Cap : ℚ := 4*(pw259.cert.values.hi)

private theorem gap39 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_uniform pw259 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0110101010100 : Fin 3 → ℚ := ![(-48539/131072:ℚ), (51011/131072:ℚ), (-4094075/4194304:ℚ)]

private def mixed_0110101010100 : ℚ := (-44597/8192:ℚ)

private def form_0110101010100 : CornerBilinear := cornerBilinearOf 2 shift_0110101010100 mixed_0110101010100

private theorem check_0110101010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101010100) (cross:=mixed_0110101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101010100) (ps:=profiles) box_0110101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt59 pt61 pt62 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw89,pw99,pw103] (by decide +kernel) (gx:=gap38Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel) hx hy)

private def box_0110101010101 : RayRectangle := box_011010101010.half false true

private def box_01101010101010 : RayRectangle := box_0110101010101.half true false

private def pw293 := cornerPower qLo qHi (2063413/2097152:ℚ) (9746213613179,9746213613184) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (66507/2097152:ℚ) (42122831754,42122831758) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (971/2097152:ℚ) (51890051,51890054) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw259,pw259,![pw293,pw294,pw295,pw293]⟩

private def pw296 := cornerPower qLo qHi (2087721/2097152:ℚ) (9928817232947,9928817232951) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (42199/2097152:ℚ) (20482554928,20482554931) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (9431/2097152:ℚ) (1905366973,1905366976) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (2054953/2097152:ℚ) (9682955284325,9682955284330) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw3,pw259,![pw296,pw297,pw298,pw299]⟩

private def gap40Cap : ℚ := 4*(pw291.cert.values.hi)

private theorem gap40 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((0:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_uniform pw291 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap41Cap : ℚ := 4*(pw291.cert.values.hi)

private theorem gap41 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_uniform pw291 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01101010101010 : Fin 3 → ℚ := ![(-14391/32768:ℚ), (15087/131072:ℚ), (-8197175/8388608:ℚ)]

private def mixed_01101010101010 : ℚ := (-1457/512:ℚ)

private def form_01101010101010 : CornerBilinear := cornerBilinearOf 2 shift_01101010101010 mixed_01101010101010

private theorem check_01101010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101010101010) (cross:=mixed_01101010101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101010101010) (ps:=profiles) box_01101010101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt62 pt64 pt19 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw89,pw99,pw103] (by decide +kernel) (gx:=gap40Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel) hx hy)

private def box_01101010101011 : RayRectangle := box_0110101010101.half true true

private def box_011010101010110 : RayRectangle := box_01101010101011.half false false

private def pw300 := cornerPower qLo qHi (8305487/8388608:ℚ) (9843405089857,9843405089861) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (214193/8388608:ℚ) (29877042081,29877042085) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (17585/8388608:ℚ) (568332656,568332659) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (8239951/8388608:ℚ) (9720583526610,9720583526615) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw291,pw259,![pw300,pw301,pw302,pw303]⟩

private def pw304 := cornerPower qLo qHi (8323929/8388608:ℚ) (9878069924747,9878069924751) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (326823/8388608:ℚ) (58370020926,58370020931) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (857/8388608:ℚ) (4730158,4730161) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (8127321/8388608:ℚ) (9510835568176,9510835568183) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw291,pw88,![pw304,pw305,pw306,pw307]⟩

private def pw308 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def pw309 := cornerPower (2-qHi) (2-qLo) (128:ℚ) (74915409236218,74915409240096) (by decide +kernel)

private def gap42Cap : ℚ := cornerBlendUpper qHi (-1/64:ℚ) (-1/128:ℚ) pw309.cert.values.hi

private theorem gap42 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((-1/128:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_separated pw309 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap43Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (1/32:ℚ) pw292.cert.values.hi

private theorem gap43 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_separated pw292 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011010101010110 : Fin 3 → ℚ := ![(-57833/131072:ℚ), (169941/262144:ℚ), (-16559869/16777216:ℚ)]

private def mixed_011010101010110 : ℚ := (-18435/2048:ℚ)

private def form_011010101010110 : CornerBilinear := cornerBilinearOf 2 shift_011010101010110 mixed_011010101010110

private theorem check_011010101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010101010110) (cross:=mixed_011010101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010101010110) (ps:=profiles) box_011010101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt64 pt63 pt66 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw89,pw99,pw103] (by decide +kernel) (gx:=gap42Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel) hx hy)

private def box_011010101010111 : RayRectangle := box_01101010101011.half false true

private def box_0110101010101110 : RayRectangle := box_011010101010111.half false false

private def pw310 := cornerPower qLo qHi (16657795/16777216:ℚ) (9887416743494,9887416743498) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (381565/16777216:ℚ) (24869479948,24869479952) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (53885/16777216:ℚ) (1117606865,1117606868) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (16461187/16777216:ℚ) (9703093026103,9703093026108) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw308,pw259,![pw310,pw311,pw312,pw313]⟩

private def pw314 := cornerPower qLo qHi (33420689/33554432:ℚ) (9936899428813,9936899428816) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (1182319/33554432:ℚ) (49776614918,49776614923) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (2671/33554432:ℚ) (3185063,3185066) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (32503185/33554432:ℚ) (9508007661574,9508007661580) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw308,pw88,![pw314,pw315,pw316,pw317]⟩

private def pw318 := cornerPower qLo qHi (1/512:ℚ) (508052633,508052636) (by decide +kernel)

private def pw319 := cornerPower (2-qHi) (2-qLo) (256:ℚ) (99887212314924,99887212320832) (by decide +kernel)

private def gap44Cap : ℚ := cornerBlendUpper qHi (-1/128:ℚ) (-1/256:ℚ) pw319.cert.values.hi

private theorem gap44 : MomentBlendGap criticalQ ((-1/128:ℚ):ℝ) ((-1/256:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_separated pw319 (B:=(1/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110101010101110 : Fin 3 → ℚ := ![(3225/65536:ℚ), (62857/131072:ℚ), (-8247793/8388608:ℚ)]

private def mixed_0110101010101110 : ℚ := (-31331/1024:ℚ)

private def form_0110101010101110 : CornerBilinear := cornerBilinearOf 2 shift_0110101010101110 mixed_0110101010101110

private theorem check_0110101010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101010101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101010101110) (cross:=mixed_0110101010101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101010101110) (ps:=profiles) box_0110101010101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt66 pt67 pt68 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw89,pw99,pw103] (by decide +kernel) (gx:=gap44Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel) hx hy)

private def box_0110101010101111 : RayRectangle := box_011010101010111.half false true

private def box_01101010101011110 : RayRectangle := box_0110101010101111.half true false

private def pw320 := cornerPower qLo qHi (3/128:ℚ) (26083779124,26083779128) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (16691159/16777216:ℚ) (9918823038134,9918823038138) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (479273/16777216:ℚ) (35694464111,35694464116) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (20521/16777216:ℚ) (241970730,241970733) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (16363479/16777216:ℚ) (9611966897563,9611966897568) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw308,pw320,![pw321,pw322,pw323,pw324]⟩

private def pw325 := cornerPower qLo qHi (8370489/8388608:ℚ) (9965787186990,9965787186994) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (214727/8388608:ℚ) (29995185362,29995185366) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (18119/8388608:ℚ) (595928574,595928577) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (8173881/8388608:ℚ) (9597338281905,9597338281910) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw3,pw320,![pw325,pw326,pw327,pw328]⟩

private def gap45Cap : ℚ := 4*(pw318.cert.values.hi)

private theorem gap45 : MomentBlendGap criticalQ ((-1/256:ℚ):ℝ) ((0:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_uniform pw318 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap46Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (3/128:ℚ) pw292.cert.values.hi

private theorem gap46 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((3/128:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentBlendGap_rational_separated pw292 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01101010101011110 : Fin 3 → ℚ := ![(487/32768:ℚ), (13163/32768:ℚ), (-2058685/2097152:ℚ)]

private def mixed_01101010101011110 : ℚ := (-2923/128:ℚ)

private def form_01101010101011110 : CornerBilinear := cornerBilinearOf 2 shift_01101010101011110 mixed_01101010101011110

private theorem check_01101010101011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010101011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101010101011110) (cross:=mixed_01101010101011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101010101011110) (ps:=profiles) box_01101010101011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt68 pt70 pt65 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw99,pw99,pw103] (by decide +kernel) (gx:=gap45Cap) (gy:=gap46Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel) hx hy)

private def box_01101010101011111 : RayRectangle := box_0110101010101111.half true true

private theorem check_01101010101011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010101011111 :=
  adaptiveCornerCheck_omitted (r:=box_01101010101011111) (main:=2) ![⟨(508052633,508052636),
    (390184423104,390184423130),
    (0,0)⟩,⟨(33302640183,33302640187),
    (1112907909340,1112907909388),
    (1316872427980,1316872428031)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9600567280999,9600567281005),
    (9815995952123,9815995952130),
    (9885282125856,9885282125861)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0110101010101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101010101111 :=
  adaptiveCornerCheck_split box_0110101010101111 true check_01101010101011110 check_01101010101011111

private theorem check_011010101010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101010111 :=
  adaptiveCornerCheck_split box_011010101010111 false check_0110101010101110 check_0110101010101111

private theorem check_01101010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010101011 :=
  adaptiveCornerCheck_split box_01101010101011 false check_011010101010110 check_011010101010111

private theorem check_0110101010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101010101 :=
  adaptiveCornerCheck_split box_0110101010101 true check_01101010101010 check_01101010101011

private theorem check_011010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101010 :=
  adaptiveCornerCheck_split box_011010101010 false check_0110101010100 check_0110101010101

private def box_011010101011 : RayRectangle := box_01101010101.half true true

private def box_0110101010110 : RayRectangle := box_011010101011.half false false

private def pw329 := cornerPower qLo qHi (16663403/16777216:ℚ) (9892693111549,9892693111553) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (1162389/16777216:ℚ) (145359879536,145359879543) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (148331/16777216:ℚ) (5562865629,5562865632) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (15876971/16777216:ℚ) (9162976880976,9162976880985) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw259,pw67,![pw329,pw330,pw331,pw332]⟩

private def gap47Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw99.cert.values.hi

private theorem gap47 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentBlendGap_rational_separated pw99 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110101010110 : Fin 3 → ℚ := ![(-11727/16384:ℚ), (78345/131072:ℚ), (-4121409/4194304:ℚ)]

private def mixed_0110101010110 : ℚ := (45957/8192:ℚ)

private def form_0110101010110 : CornerBilinear := cornerBilinearOf 2 shift_0110101010110 mixed_0110101010110

private theorem check_0110101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101010110) (cross:=mixed_0110101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101010110) (ps:=profiles) box_0110101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt61 pt60 pt63 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw78,pw99,pw103] (by decide +kernel) (gx:=gap38Cap) (gy:=gap47Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel) hx hy)

private def box_0110101010111 : RayRectangle := box_011010101011.half false true

private theorem check_0110101010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101010111 :=
  adaptiveCornerCheck_omitted (r:=box_0110101010111) (main:=2) ![⟨(4572473707,4572473710),
    (877914951986,877914952028),
    (0,0)⟩,⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9387986332496,9387986332503),
    (9629511313651,9629511313660),
    (9908301040253,9908301040258)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_011010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101011 :=
  adaptiveCornerCheck_split box_011010101011 false check_0110101010110 check_0110101010111

private theorem check_01101010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010101 :=
  adaptiveCornerCheck_split box_01101010101 true check_011010101010 check_011010101011

private theorem check_0110101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101010 :=
  adaptiveCornerCheck_split box_0110101010 false check_01101010100 check_01101010101

private def box_0110101011 : RayRectangle := box_011010101.half true true

private def box_01101010110 : RayRectangle := box_0110101011.half false false

private def box_011010101100 : RayRectangle := box_01101010110.half true false

private def pw333 := cornerPower qLo qHi (3/32:ℚ) (234754012125,234754012134) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (16329139/16777216:ℚ) (9580015550058,9580015550064) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (2020941/16777216:ℚ) (349265705410,349265705421) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (600499/16777216:ℚ) (51028778668,51028778672) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (15804851/16777216:ℚ) (9097095012343,9097095012352) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw67,pw333,![pw334,pw335,pw336,pw337]⟩

private def pw338 := cornerPower qLo qHi (16657413/16777216:ℚ) (9887057371054,9887057371058) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (1692667/16777216:ℚ) (263719467788,263719467797) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (404485/16777216:ℚ) (27278467549,27278467553) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (15608837/16777216:ℚ) (8918923830222,8918923830232) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw88,pw333,![pw338,pw339,pw340,pw341]⟩

private def gap48Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (3/32:ℚ) pw89.cert.values.hi

private theorem gap48 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((3/32:ℚ):ℝ) (gap48Cap:ℝ) :=
  momentBlendGap_rational_separated pw89 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011010101100 : Fin 3 → ℚ := ![(-209321/524288:ℚ), (204093/524288:ℚ), (-16233573/16777216:ℚ)]

private def mixed_011010101100 : ℚ := (25687/16384:ℚ)

private def form_011010101100 : CornerBilinear := cornerBilinearOf 2 shift_011010101100 mixed_011010101100

private theorem check_011010101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010101100) (cross:=mixed_011010101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010101100) (ps:=profiles) box_011010101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt57 pt73 pt60 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw68,pw89,pw90] (by decide +kernel) (gx:=gap37Cap) (gy:=gap48Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel) hx hy)

private def box_011010101101 : RayRectangle := box_01101010110.half true true

private theorem check_011010101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101101 :=
  adaptiveCornerCheck_omitted (r:=box_011010101101) (main:=2) ![⟨(78251337374,78251337380),
    (1975308641971,1975308642033),
    (1316872427980,1316872428031)⟩,⟨(299723761657,299723761667),
    (2504042796019,2504042796085),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9027666856548,9027666856557),
    (9440428223900,9440428223913),
    (9815995952123,9815995952130)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010110 :=
  adaptiveCornerCheck_split box_01101010110 true check_011010101100 check_011010101101

private def box_01101010111 : RayRectangle := box_0110101011.half false true

private theorem check_01101010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010111 :=
  adaptiveCornerCheck_omitted (r:=box_01101010111) (main:=2) ![⟨(13717421123,13717421127),
    (1316872427980,1316872428031),
    (0,0)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8790356821163,8790356821174),
    (9248618931175,9248618931191),
    (9815995952123,9815995952130)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0110101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101011 :=
  adaptiveCornerCheck_split box_0110101011 false check_01101010110 check_01101010111

private theorem check_011010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101 :=
  adaptiveCornerCheck_split box_011010101 true check_0110101010 check_0110101011

private theorem check_01101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010 :=
  adaptiveCornerCheck_split box_01101010 false check_011010100 check_011010101

private def box_01101011 : RayRectangle := box_0110101.half true true

private def box_011010110 : RayRectangle := box_01101011.half false false

private def box_0110101100 : RayRectangle := box_011010110.half true false

private def box_01101011000 : RayRectangle := box_0110101100.half false false

private def pw342 := cornerPower qLo qHi (32419121/33554432:ℚ) (9469061570034,9469061570040) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (5329615/33554432:ℚ) (541413759129,541413759143) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (2010417/33554432:ℚ) (115462460447,115462460454) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (31370545/33554432:ℚ) (8988246801756,8988246801766) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw333,pw43,![pw342,pw343,pw344,pw345]⟩

private def pw346 := cornerPower qLo qHi (33235245/33554432:ℚ) (9849650252586,9849650252590) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (6610643/33554432:ℚ) (761726647853,761726647869) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (2826541/33554432:ℚ) (198137349156,198137349164) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (30089517/33554432:ℚ) (8413492557931,8413492557944) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw333,pw234,![pw346,pw347,pw348,pw349]⟩

private def gap49Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-3/32:ℚ) pw78.cert.values.hi

private theorem gap49 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-3/32:ℚ):ℝ) (gap49Cap:ℝ) :=
  momentBlendGap_rational_separated pw78 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01101011000 : Fin 3 → ℚ := ![(-115701/524288:ℚ), (271719/1048576:ℚ), (-1991203/2097152:ℚ)]

private def mixed_01101011000 : ℚ := (13089/32768:ℚ)

private def form_01101011000 : CornerBilinear := cornerBilinearOf 2 shift_01101011000 mixed_01101011000

private theorem check_01101011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101011000) (cross:=mixed_01101011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101011000) (ps:=profiles) box_01101011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt53 pt75 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw56,pw68,pw90] (by decide +kernel) (gx:=gap49Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private def box_01101011001 : RayRectangle := box_0110101100.half false true

private theorem check_01101011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101011001 :=
  adaptiveCornerCheck_omitted (r:=box_01101011001) (main:=2) ![⟨(175838397709,175838397717),
    (2504042796019,2504042796085),
    (1975308641971,1975308642033)⟩,⟨(527515193131,527515193144),
    (2962962962958,2962962963027),
    (3756064194031,3756064194101)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8790356821163,8790356821174),
    (9248618931175,9248618931191),
    (9815995952123,9815995952130)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0110101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101100 :=
  adaptiveCornerCheck_split box_0110101100 false check_01101011000 check_01101011001

private def box_0110101101 : RayRectangle := box_011010110.half true true

private theorem check_0110101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101101 :=
  adaptiveCornerCheck_omitted (r:=box_0110101101) (main:=2) ![⟨(234754012125,234754012134),
    (2962962962958,2962962963027),
    (1975308641971,1975308642033)⟩,⟨(899171284973,899171284991),
    (3756064194031,3756064194101),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (8856253776909,8856253776931),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_011010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010110 :=
  adaptiveCornerCheck_split box_011010110 true check_0110101100 check_0110101101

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

private def box_011011000 : RayRectangle := box_01101100.half false false

private def box_0110110000 : RayRectangle := box_011011000.half true false

private def pw350 := cornerPower qLo qHi (32033991/33554432:ℚ) (9291390007374,9291390007382) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (12006201/33554432:ℚ) (1961376876289,1961376876313) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (6868167/33554432:ℚ) (809291533776,809291533793) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (29936839/33554432:ℚ) (8345929221338,8345929221351) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw15,pw217,![pw350,pw351,pw352,pw353]⟩

private def pw354 := cornerPower qLo qHi (4147021/4194304:ℚ) (9821914915606,9821914915610) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (1358003/4194304:ℚ) (1673979259632,1673979259655) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (739149/4194304:ℚ) (638340696195,638340696210) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (3622733/4194304:ℚ) (7927915555306,7927915555321) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw234,pw217,![pw354,pw355,pw356,pw357]⟩

private def gap50Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (5/16:ℚ) pw44.cert.values.hi

private theorem gap50 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((5/16:ℚ):ℝ) (gap50Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110110000 : Fin 3 → ℚ := ![(-137171/1048576:ℚ), (52289/262144:ℚ), (-15628383/16777216:ℚ)]

private def mixed_0110110000 : ℚ := (4357/32768:ℚ)

private def form_0110110000 : CornerBilinear := cornerBilinearOf 2 shift_0110110000 mixed_0110110000

private theorem check_0110110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110110000) (cross:=mixed_0110110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110110000) (ps:=profiles) box_0110110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt77 pt51 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw203,pw56,pw147] (by decide +kernel) (gx:=gap29Cap) (gy:=gap50Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) hp (by decide +kernel) hx hy)

private def box_0110110001 : RayRectangle := box_011011000.half true true

private theorem check_0110110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110110001 :=
  adaptiveCornerCheck_omitted (r:=box_0110110001) (main:=2) ![⟨(899171284973,899171284991),
    (4444444444440,4444444444509),
    (3756064194031,3756064194101)⟩,⟨(1840611287094,1840611287117),
    (5064145854069,5064145854135),
    (5634096291049,5634096291111)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (8856253776909,8856253776931),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_011011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011011000 :=
  adaptiveCornerCheck_split box_011011000 true check_0110110000 check_0110110001

private def box_011011001 : RayRectangle := box_01101100.half false true

private theorem check_011011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011011001 :=
  adaptiveCornerCheck_omitted (r:=box_011011001) (main:=2) ![⟨(527515193131,527515193144),
    (3756064194031,3756064194101),
    (2962962962958,2962962963027)⟩,⟨(1582545579396,1582545579418),
    (4444444444440,4444444444509),
    (5634096291049,5634096291111)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101100 :=
  adaptiveCornerCheck_split box_01101100 false check_011011000 check_011011001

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

private def box_01110000 : RayRectangle := box_0111000.half true false

private def box_011100000 : RayRectangle := box_01110000.half false false

private def pw358 := cornerPower qLo qHi (31358075/33554432:ℚ) (8982584566991,8982584567001) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (18973573/33554432:ℚ) (4050998346596,4050998346624) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (12483707/33554432:ℚ) (2086445657968,2086445657993) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (29260923/33554432:ℚ) (8049245349384,8049245349399) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw212,pw7,![pw358,pw359,pw360,pw361]⟩

private def pw362 := cornerPower qLo qHi (4143941/4194304:ℚ) (9810355515907,9810355515911) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (2671803/4194304:ℚ) (4893013592320,4893013592346) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (1784645/4194304:ℚ) (2581116655157,2581116655183) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (3357509/4194304:ℚ) (7027889334990,7027889335010) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw212,pw151,![pw362,pw363,pw364,pw365]⟩

private def gap51Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-7/16:ℚ) pw19.cert.values.hi

private theorem gap51 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-7/16:ℚ):ℝ) (gap51Cap:ℝ) :=
  momentBlendGap_rational_separated pw19 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011100000 : Fin 3 → ℚ := ![(-60805/1048576:ℚ), (334261/2097152:ℚ), (-7586357/8388608:ℚ)]

private def mixed_011100000 : ℚ := (2183/65536:ℚ)

private def form_011100000 : CornerBilinear := cornerBilinearOf 2 shift_011100000 mixed_011100000

private theorem check_011100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011100000) (cross:=mixed_011100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011100000) (ps:=profiles) box_011100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt34 pt79 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw17,pw32,pw69] (by decide +kernel) (gx:=gap51Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_011100001 : RayRectangle := box_01110000.half false true

private theorem check_011100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011100001 :=
  adaptiveCornerCheck_omitted (r:=box_011100001) (main:=2) ![⟨(2398568731244,2398568731270),
    (6165745954114,6165745954171),
    (5634096291049,5634096291111)⟩,⟨(4017478628693,4017478628721),
    (6666666666663,6666666666715),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01110000 :=
  adaptiveCornerCheck_split box_01110000 false check_011100000 check_011100001

private def box_01110001 : RayRectangle := box_0111000.half true true

private theorem check_01110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01110001 :=
  adaptiveCornerCheck_omitted (r:=box_01110001) (main:=2) ![⟨(2697513854924,2697513854951),
    (6666666666663,6666666666715),
    (5634096291049,5634096291111)⟩,⟨(5521833861285,5521833861310),
    (7596218781107,7596218781148),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (7596218781107,7596218781148),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0111000 :=
  adaptiveCornerCheck_split box_0111000 true check_01110000 check_01110001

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

private def pw366 := cornerPower qLo qHi (4618985/8388608:ℚ) (3883895269544,3883895269572) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (5866775/8388608:ℚ) (5673753088003,5673753088028) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (10910441/8388608:ℚ) (15167963714596,15167963714641) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw366,pw366,pw367,pw368]⟩

private def pw369 := cornerPower qLo qHi (13415185/16777216:ℚ) (7015575823495,7015575823514) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (5026577/16777216:ℚ) (1480318791804,1480318791826) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (7556335/16777216:ℚ) (2824588669306,2824588669333) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (17609489/16777216:ℚ) (10797588713166,10797588713174) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw369,pw370,pw371,pw372]⟩

private def pw373 := cornerPower (2-qHi) (2-qLo) (32/47:ℚ) (8525313722457,8525313722495) (by decide +kernel)

private def shift_10000 : Fin 3 → ℚ := ![(70383/524288:ℚ), (-43777/8388608:ℚ), (-1847043/2097152:ℚ)]

private def mixed_10000 : ℚ := (77955/2097152:ℚ)

private def form_10000 : CornerBilinear := cornerBilinearOf 2 shift_10000 mixed_10000

private theorem check_10000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10000) (cross:=mixed_10000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10000) (ps:=profiles) box_10000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt6 pt81 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw112,pw33,pw31,pw373] (by decide +kernel) (gx:=gap9Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_10001 : RayRectangle := box_1000.half false true

private def pw374 := cornerPower qLo qHi (348057/524288:ℚ) (5224012325567,5224012325592) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (438375/524288:ℚ) (7530263176804,7530263176822) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (610201/524288:ℚ) (12719023788482,12719023788505) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw374,pw374,pw375,pw376]⟩

private def pw377 := cornerPower qLo qHi (15499757/16777216:ℚ) (8820337527675,8820337527685) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (7111149/16777216:ℚ) (2565414191547,2565414191574) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (9666067/16777216:ℚ) (4173004755779,4173004755807) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw377,pw378,pw379,pw377]⟩

private def pw380 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (by decide +kernel)

private def shift_10001 : Fin 3 → ℚ := ![(-86069/1048576:ℚ), (201807/4194304:ℚ), (-3467251/4194304:ℚ)]

private def mixed_10001 : ℚ := (-92359/524288:ℚ)

private def form_10001 : CornerBilinear := cornerBilinearOf 2 shift_10001 mixed_10001

private theorem check_10001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10001) (cross:=mixed_10001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10001) (ps:=profiles) box_10001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt81 pt82 pt83 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw147,pw17,pw45,pw380] (by decide +kernel) (gx:=gap10Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private theorem check_1000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1000 :=
  adaptiveCornerCheck_split box_1000 false check_10000 check_10001

private def box_1001 : RayRectangle := box_100.half true true

private def box_10010 : RayRectangle := box_1001.half false false

private def box_100100 : RayRectangle := box_10010.half true false

private def box_1001000 : RayRectangle := box_100100.half false false

private def pw381 := cornerPower qLo qHi (24968337/33554432:ℚ) (6259703732385,6259703732408) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (8191121/33554432:ℚ) (1069937927414,1069937927433) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (12780399/33554432:ℚ) (2165584007816,2165584007841) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (37551249/33554432:ℚ) (11952651085776,11952651085793) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw43,pw7,![pw381,pw382,pw383,pw384]⟩

private def pw385 := cornerPower qLo qHi (7352315/8388608:ℚ) (8114016056393,8114016056407) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (1060859/8388608:ℚ) (377270270020,377270270031) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (2084869/8388608:ℚ) (1100814227365,1100814227384) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (8400891/8388608:ℚ) (10023217714084,10023217714087) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw43,pw15,![pw385,pw386,pw387,pw388]⟩

private def pw389 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (by decide +kernel)

private def shift_1001000 : Fin 3 → ℚ := ![(110993/524288:ℚ), (-171805/2097152:ℚ), (-15419787/16777216:ℚ)]

private def mixed_1001000 : ℚ := (96991/524288:ℚ)

private def form_1001000 : CornerBilinear := cornerBilinearOf 2 shift_1001000 mixed_1001000

private theorem check_1001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001000) (cross:=mixed_1001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001000) (ps:=profiles) box_1001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt10 pt85 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw69,pw44,pw204,pw389] (by decide +kernel) (gx:=gap28Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_1001001 : RayRectangle := box_100100.half false true

private def pw390 := cornerPower qLo qHi (7881321/8388608:ℚ) (9058618394565,9058618394574) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (1589865/8388608:ℚ) (716365379479,716365379494) (by decide +kernel)

private def pw392 := cornerPower qLo qHi (2604439/8388608:ℚ) (1566309377285,1566309377308) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw390,pw391,pw392,pw390]⟩

private def shift_1001001 : Fin 3 → ℚ := ![(-272863/2097152:ℚ), (1843/1048576:ℚ), (-1837869/2097152:ℚ)]

private def mixed_1001001 : ℚ := (-253991/524288:ℚ)

private def form_1001001 : CornerBilinear := cornerBilinearOf 2 shift_1001001 mixed_1001001

private theorem check_1001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001001) (cross:=mixed_1001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001001) (ps:=profiles) box_1001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt85 pt86 pt82 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw90,pw57,pw32,pw91] (by decide +kernel) (gx:=gap30Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private theorem check_100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100100 :=
  adaptiveCornerCheck_split box_100100 false check_1001000 check_1001001

private def box_100101 : RayRectangle := box_10010.half true true

private def box_1001010 : RayRectangle := box_100101.half false false

private def box_10010100 : RayRectangle := box_1001010.half true false

private def pw393 := cornerPower qLo qHi (15991363/16777216:ℚ) (9267833753701,9267833753709) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (1311299/16777216:ℚ) (175961525887,175961525894) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (2883005/16777216:ℚ) (613341850541,613341850555) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw43,pw43,![pw393,pw394,pw395,pw393]⟩

private def shift_10010100 : Fin 3 → ℚ := ![(163893/2097152:ℚ), (-192385/1048576:ℚ), (-15845717/16777216:ℚ)]

private def mixed_10010100 : ℚ := (-11443/32768:ℚ)

private def form_10010100 : CornerBilinear := cornerBilinearOf 2 shift_10010100 mixed_10010100

private theorem check_10010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010100) (cross:=mixed_10010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010100) (ps:=profiles) box_10010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt14 pt86 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw90,pw260,pw44,pw100] (by decide +kernel) (gx:=gap28Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_10010101 : RayRectangle := box_1001010.half true true

private def box_100101010 : RayRectangle := box_10010101.half false false

private def box_1001010100 : RayRectangle := box_100101010.half true false

private def pw396 := cornerPower qLo qHi (1939545/2097152:ℚ) (8835317185647,8835317185657) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (104537/2097152:ℚ) (86259797344,86259797350) (by decide +kernel)

private def pw398 := cornerPower qLo qHi (288679/2097152:ℚ) (431526001251,431526001263) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (2070617/2097152:ℚ) (9800200153239,9800200153243) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw67,pw43,![pw396,pw397,pw398,pw399]⟩

private def pw400 := cornerPower qLo qHi (16183747/16777216:ℚ) (9445172501750,9445172501757) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (455107/16777216:ℚ) (32884226699,32884226703) (by decide +kernel)

private def pw402 := cornerPower qLo qHi (1642045/16777216:ℚ) (251328723814,251328723824) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw67,pw67,![pw400,pw401,pw402,pw400]⟩

private def shift_1001010100 : Fin 3 → ℚ := ![(330953/1048576:ℚ), (-373241/1048576:ℚ), (-16207429/16777216:ℚ)]

private def mixed_1001010100 : ℚ := (87043/65536:ℚ)

private def form_1001010100 : CornerBilinear := cornerBilinearOf 2 shift_1001010100 mixed_1001010100

private theorem check_1001010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010100) (cross:=mixed_1001010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010100) (ps:=profiles) box_1001010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt18 pt89 pt90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw90,pw89,pw260,pw136] (by decide +kernel) (gx:=gap35Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_1001010101 : RayRectangle := box_100101010.half true true

private def box_10010101010 : RayRectangle := box_1001010101.half false false

private def box_100101010100 : RayRectangle := box_10010101010.half true false

private def pw403 := cornerPower qLo qHi (16222461/16777216:ℚ) (9481008664692,9481008664698) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (30467/16777216:ℚ) (452680522,452680525) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (554755/16777216:ℚ) (45006467703,45006467708) (by decide +kernel)

private def pw406 := cornerPower qLo qHi (16746749/16777216:ℚ) (9971232773133,9971232773136) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw3,pw88,![pw403,pw404,pw405,pw406]⟩

private def pw407 := cornerPower qLo qHi (15996835/16777216:ℚ) (9272860665837,9272860665845) (by decide +kernel)

private def pw408 := cornerPower qLo qHi (268195/16777216:ℚ) (14222654058,14222654062) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (1304669/16777216:ℚ) (174553517155,174553517163) (by decide +kernel)

private def pw410 := cornerPower qLo qHi (16521123/16777216:ℚ) (9759148472095,9759148472100) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw88,pw67,![pw407,pw408,pw409,pw410]⟩

private def pw411 := cornerPower qLo qHi (32695981/33554432:ℚ) (9597550899630,9597550899636) (by decide +kernel)

private def pw412 := cornerPower qLo qHi (190125/33554432:ℚ) (2748196907,2748196910) (by decide +kernel)

private def pw413 := cornerPower qLo qHi (1907027/33554432:ℚ) (106193691396,106193691403) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw88,pw88,![pw411,pw412,pw413,pw411]⟩

private def shift_100101010100 : Fin 3 → ℚ := ![(113253/131072:ℚ), (-178903/262144:ℚ), (-2068725/2097152:ℚ)]

private def mixed_100101010100 : ℚ := (179783/16384:ℚ)

private def form_100101010100 : CornerBilinear := cornerBilinearOf 2 shift_100101010100 mixed_100101010100

private theorem check_100101010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010100) (cross:=mixed_100101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010100) (ps:=profiles) box_100101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt91 pt92 pt93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw99,pw78,pw136] (by decide +kernel) (gx:=gap39Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private def box_100101010101 : RayRectangle := box_10010101010.half true true

private def box_1001010101010 : RayRectangle := box_100101010101.half false false

private def pw414 := cornerPower qLo qHi (32565235/33554432:ℚ) (9536792695220,9536792695226) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (59379/33554432:ℚ) (434507960,434507963) (by decide +kernel)

private def pw416 := cornerPower qLo qHi (1513485/33554432:ℚ) (73621084243,73621084249) (by decide +kernel)

private def pw417 := cornerPower qLo qHi (33089523/33554432:ℚ) (9781289253182,9781289253186) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw259,pw88,![pw414,pw415,pw416,pw417]⟩

private def pw418 := cornerPower qLo qHi (33409893/33554432:ℚ) (9931812257930,9931812257933) (by decide +kernel)

private def pw419 := cornerPower qLo qHi (144539/33554432:ℚ) (1779718985,1779718989) (by decide +kernel)

private def pw420 := cornerPower qLo qHi (668827/33554432:ℚ) (20177741550,20177741554) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (32885605/33554432:ℚ) (9685922723399,9685922723405) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw259,pw3,![pw418,pw419,pw420,pw421]⟩

private def gap52Cap : ℚ := 4*(pw259.cert.values.hi)

private theorem gap52 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap52Cap:ℝ) :=
  momentBlendGap_rational_uniform pw259 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010101010 : Fin 3 → ℚ := ![(23817/262144:ℚ), (-50589/131072:ℚ), (-8197175/8388608:ℚ)]

private def mixed_1001010101010 : ℚ := (-59007/4096:ℚ)

private def form_1001010101010 : CornerBilinear := cornerBilinearOf 2 shift_1001010101010 mixed_1001010101010

private theorem check_1001010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101010) (cross:=mixed_1001010101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101010) (ps:=profiles) box_1001010101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt91 pt19 pt94 pt95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw99,pw89,pw103] (by decide +kernel) (gx:=gap41Cap) (gy:=gap52Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) hp (by decide +kernel) hx hy)

private def box_1001010101011 : RayRectangle := box_100101010101.half false true

private def box_10010101010110 : RayRectangle := box_1001010101011.half true false

private def pw422 := cornerPower qLo qHi (33020811/33554432:ℚ) (9749116127814,9749116127819) (by decide +kernel)

private def pw423 := cornerPower qLo qHi (9333/33554432:ℚ) (23136808,23136811) (by decide +kernel)

private def pw424 := cornerPower qLo qHi (1057909/33554432:ℚ) (41734315396,41734315401) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw259,pw259,![pw422,pw423,pw424,pw422]⟩

private def pw425 := cornerPower qLo qHi (33085229/33554432:ℚ) (9779277521096,9779277521100) (by decide +kernel)

private def pw426 := cornerPower qLo qHi (55085/33554432:ℚ) (385770231,385770234) (by decide +kernel)

private def pw427 := cornerPower qLo qHi (1517779/33554432:ℚ) (73952417641,73952417646) (by decide +kernel)

private def pw428 := cornerPower qLo qHi (32560941/33554432:ℚ) (9534799671774,9534799671780) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw88,pw259,![pw425,pw426,pw427,pw428]⟩

private def shift_10010101010110 : Fin 3 → ℚ := ![(132027/131072:ℚ), (-16235/16384:ℚ), (-16701081/16777216:ℚ)]

private def mixed_10010101010110 : ℚ := (8291/512:ℚ)

private def form_10010101010110 : CornerBilinear := cornerBilinearOf 2 shift_10010101010110 mixed_10010101010110

private theorem check_10010101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101010110) (cross:=mixed_10010101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101010110) (ps:=profiles) box_10010101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt94 pt96 pt93 pt97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw99,pw89,pw103] (by decide +kernel) (gx:=gap43Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel) hx hy)

private def box_10010101010111 : RayRectangle := box_1001010101011.half true true

private def box_100101010101110 : RayRectangle := box_10010101010111.half true false

private def pw429 := cornerPower qLo qHi (33229837/33554432:ℚ) (9847110116821,9847110116825) (by decide +kernel)

private def pw430 := cornerPower qLo qHi (62451/33554432:ℚ) (470672414,470672417) (by decide +kernel)

private def pw431 := cornerPower qLo qHi (848883/33554432:ℚ) (29442190954,29442190958) (by decide +kernel)

private def pw432 := cornerPower qLo qHi (32967693/33554432:ℚ) (9724271426002,9724271426006) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw259,pw291,![pw429,pw430,pw431,pw432]⟩

private def pw433 := cornerPower qLo qHi (16650955/16777216:ℚ) (9880982636841,9880982636844) (by decide +kernel)

private def pw434 := cornerPower qLo qHi (4811/16777216:ℚ) (24282580,24282583) (by decide +kernel)

private def pw435 := cornerPower qLo qHi (650549/16777216:ℚ) (57932292465,57932292470) (by decide +kernel)

private def pw436 := cornerPower qLo qHi (16257739/16777216:ℚ) (9513707840819,9513707840825) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw88,pw291,![pw433,pw434,pw435,pw436]⟩

private def shift_100101010101110 : Fin 3 → ℚ := ![(11401/16384:ℚ), (-70299/131072:ℚ), (-16581919/16777216:ℚ)]

private def mixed_100101010101110 : ℚ := (-7655/2048:ℚ)

private def form_100101010101110 : CornerBilinear := cornerBilinearOf 2 shift_100101010101110 mixed_100101010101110

private theorem check_100101010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010101110) (cross:=mixed_100101010101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010101110) (ps:=profiles) box_100101010101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt96 pt98 pt97 pt99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw99,pw89,pw103] (by decide +kernel) (gx:=gap43Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel) hx hy)

private def box_100101010101111 : RayRectangle := box_10010101010111.half true true

private def box_1001010101011110 : RayRectangle := box_100101010101111.half true false

private def pw437 := cornerPower qLo qHi (8330739/8388608:ℚ) (9890881830306,9890881830309) (by decide +kernel)

private def pw438 := cornerPower qLo qHi (25101/8388608:ℚ) (998979159,998979162) (by decide +kernel)

private def pw439 := cornerPower qLo qHi (188941/8388608:ℚ) (24490086846,24490086850) (by decide +kernel)

private def pw440 := cornerPower qLo qHi (8232435/8388608:ℚ) (9706534133087,9706534133092) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw259,pw308,![pw437,pw438,pw439,pw440]⟩

private def pw441 := cornerPower qLo qHi (16711655/16777216:ℚ) (9938134612278,9938134612281) (by decide +kernel)

private def pw442 := cornerPower qLo qHi (25/16777216:ℚ) (5816,5819) (by decide +kernel)

private def pw443 := cornerPower qLo qHi (589849/16777216:ℚ) (49601833630,49601833634) (by decide +kernel)

private def pw444 := cornerPower qLo qHi (16252903/16777216:ℚ) (9509222895425,9509222895431) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw88,pw308,![pw441,pw442,pw443,pw444]⟩

private def shift_1001010101011110 : Fin 3 → ℚ := ![(133509/262144:ℚ), (349/32768:ℚ), (-1031889/1048576:ℚ)]

private def mixed_1001010101011110 : ℚ := (-28281/1024:ℚ)

private def form_1001010101011110 : CornerBilinear := cornerBilinearOf 2 shift_1001010101011110 mixed_1001010101011110

private theorem check_1001010101011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010101011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101011110) (cross:=mixed_1001010101011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101011110) (ps:=profiles) box_1001010101011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt98 pt100 pt99 pt101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw99,pw89,pw103] (by decide +kernel) (gx:=gap43Cap) (gy:=gap44Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel) hx hy)

private def box_1001010101011111 : RayRectangle := box_100101010101111.half true true

private def box_10010101010111110 : RayRectangle := box_1001010101011111.half false false

private def pw445 := cornerPower qLo qHi (33390087/33554432:ℚ) (9922481995297,9922481995300) (by decide +kernel)

private def pw446 := cornerPower qLo qHi (33273/33554432:ℚ) (173506125,173506128) (by decide +kernel)

private def pw447 := cornerPower qLo qHi (950777/33554432:ℚ) (35237017813,35237017817) (by decide +kernel)

private def pw448 := cornerPower qLo qHi (32734727/33554432:ℚ) (9615583667566,9615583667571) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw320,pw308,![pw445,pw446,pw447,pw448]⟩

private def pw449 := cornerPower qLo qHi (4186237/4194304:ℚ) (9969533209667,9969533209670) (by decide +kernel)

private def pw450 := cornerPower qLo qHi (8067/4194304:ℚ) (495820531,495820534) (by decide +kernel)

private def pw451 := cornerPower qLo qHi (106371/4194304:ℚ) (29556889816,29556889820) (by decide +kernel)

private def pw452 := cornerPower qLo qHi (4087933/4194304:ℚ) (9601032587688,9601032587693) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw320,pw3,![pw449,pw450,pw451,pw452]⟩

private def shift_10010101010111110 : Fin 3 → ℚ := ![(51069/131072:ℚ), (4343/65536:ℚ), (-16472671/16777216:ℚ)]

private def mixed_10010101010111110 : ℚ := (-1609/64:ℚ)

private def form_10010101010111110 : CornerBilinear := cornerBilinearOf 2 shift_10010101010111110 mixed_10010101010111110

private theorem check_10010101010111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101010111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101010111110) (cross:=mixed_10010101010111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101010111110) (ps:=profiles) box_10010101010111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt100 pt95 pt102 pt103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw99,pw99,pw103] (by decide +kernel) (gx:=gap46Cap) (gy:=gap45Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel) hx hy)

private def box_10010101010111111 : RayRectangle := box_1001010101011111.half false true

private theorem check_10010101010111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101010111111 :=
  adaptiveCornerCheck_omitted (r:=box_10010101010111111) (main:=2) ![⟨(33302640183,33302640187),
    (1112907909340,1112907909388),
    (1316872427980,1316872428031)⟩,⟨(508052633,508052636),
    (390184423104,390184423130),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9600567280999,9600567281005),
    (9815995952123,9815995952130),
    (9885282125856,9885282125861)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1001010101011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010101011111 :=
  adaptiveCornerCheck_split box_1001010101011111 false check_10010101010111110 check_10010101010111111

private theorem check_100101010101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010101111 :=
  adaptiveCornerCheck_split box_100101010101111 true check_1001010101011110 check_1001010101011111

private theorem check_10010101010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101010111 :=
  adaptiveCornerCheck_split box_10010101010111 true check_100101010101110 check_100101010101111

private theorem check_1001010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010101011 :=
  adaptiveCornerCheck_split box_1001010101011 true check_10010101010110 check_10010101010111

private theorem check_100101010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010101 :=
  adaptiveCornerCheck_split box_100101010101 false check_1001010101010 check_1001010101011

private theorem check_10010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101010 :=
  adaptiveCornerCheck_split box_10010101010 true check_100101010100 check_100101010101

private def box_10010101011 : RayRectangle := box_1001010101.half false true

private def box_100101010110 : RayRectangle := box_10010101011.half true false

private def pw453 := cornerPower qLo qHi (1032015/1048576:ℚ) (9750833080489,9750833080494) (by decide +kernel)

private def pw454 := cornerPower qLo qHi (16207/1048576:ℚ) (13483285069,13483285073) (by decide +kernel)

private def pw455 := cornerPower qLo qHi (82097/1048576:ℚ) (176440943858,176440943866) (by decide +kernel)

private def pw456 := cornerPower qLo qHi (999247/1048576:ℚ) (9264700710611,9264700710618) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw67,pw88,![pw453,pw454,pw455,pw456]⟩

private def shift_100101010110 : Fin 3 → ℚ := ![(120557/262144:ℚ), (-55837/131072:ℚ), (-8168951/8388608:ℚ)]

private def mixed_100101010110 : ℚ := (45325/16384:ℚ)

private def form_100101010110 : CornerBilinear := cornerBilinearOf 2 shift_100101010110 mixed_100101010110

private theorem check_100101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010110) (cross:=mixed_100101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010110) (ps:=profiles) box_100101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt92 pt93 pt90 pt104 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw99,pw68,pw103] (by decide +kernel) (gx:=gap47Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private def box_100101010111 : RayRectangle := box_10010101011.half true true

private def box_1001010101110 : RayRectangle := box_100101010111.half true false

private def pw457 := cornerPower qLo qHi (16684683/16777216:ℚ) (9912724156702,9912724156706) (by decide +kernel)

private def pw458 := cornerPower qLo qHi (169611/16777216:ℚ) (6879840965,6879840968) (by decide +kernel)

private def pw459 := cornerPower qLo qHi (1141109/16777216:ℚ) (141164743539,141164743546) (by decide +kernel)

private def pw460 := cornerPower qLo qHi (15898251/16777216:ℚ) (9182449740873,9182449740882) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw67,pw259,![pw457,pw458,pw459,pw460]⟩

private def shift_1001010101110 : Fin 3 → ℚ := ![(284513/524288:ℚ), (-85733/131072:ℚ), (-8228743/8388608:ℚ)]

private def mixed_1001010101110 : ℚ := (22181/4096:ℚ)

private def form_1001010101110 : CornerBilinear := cornerBilinearOf 2 shift_1001010101110 mixed_1001010101110

private theorem check_1001010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101110) (cross:=mixed_1001010101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101110) (ps:=profiles) box_1001010101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt93 pt97 pt104 pt105 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw99,pw78,pw103] (by decide +kernel) (gx:=gap47Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel) hx hy)

private def box_1001010101111 : RayRectangle := box_100101010111.half true true

private theorem check_1001010101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010101111 :=
  adaptiveCornerCheck_omitted (r:=box_1001010101111) (main:=2) ![⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(4572473707,4572473710),
    (877914951986,877914952028),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9387986332496,9387986332503),
    (9629511313651,9629511313660),
    (9908301040253,9908301040258)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_100101010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010111 :=
  adaptiveCornerCheck_split box_100101010111 true check_1001010101110 check_1001010101111

private theorem check_10010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101011 :=
  adaptiveCornerCheck_split box_10010101011 true check_100101010110 check_100101010111

private theorem check_1001010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010101 :=
  adaptiveCornerCheck_split box_1001010101 false check_10010101010 check_10010101011

private theorem check_100101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010 :=
  adaptiveCornerCheck_split box_100101010 true check_1001010100 check_1001010101

private def box_100101011 : RayRectangle := box_10010101.half false true

private def box_1001010110 : RayRectangle := box_100101011.half true false

private def pw461 := cornerPower qLo qHi (4146651/4194304:ℚ) (9820526020923,9820526020927) (by decide +kernel)

private def pw462 := cornerPower qLo qHi (214491/4194304:ℚ) (89828853023,89828853029) (by decide +kernel)

private def pw463 := cornerPower qLo qHi (571941/4194304:ℚ) (425126522022,425126522034) (by decide +kernel)

private def pw464 := cornerPower qLo qHi (3884507/4194304:ℚ) (8854880725016,8854880725026) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw43,pw67,![pw461,pw462,pw463,pw464]⟩

private def shift_1001010110 : Fin 3 → ℚ := ![(193577/524288:ℚ), (-215245/524288:ℚ), (-8131815/8388608:ℚ)]

private def mixed_1001010110 : ℚ := (36073/16384:ℚ)

private def form_1001010110 : CornerBilinear := cornerBilinearOf 2 shift_1001010110 mixed_1001010110

private theorem check_1001010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010110) (cross:=mixed_1001010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010110) (ps:=profiles) box_1001010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt89 pt90 pt88 pt106 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw78,pw47,pw103] (by decide +kernel) (gx:=gap36Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_1001010111 : RayRectangle := box_100101011.half true true

private def box_10010101110 : RayRectangle := box_1001010111.half true false

private def box_100101011100 : RayRectangle := box_10010101110.half false false

private def pw465 := cornerPower qLo qHi (16381645/16777216:ℚ) (9628885165360,9628885165366) (by decide +kernel)

private def pw466 := cornerPower qLo qHi (653005/16777216:ℚ) (58279322518,58279322523) (by decide +kernel)

private def pw467 := cornerPower qLo qHi (1968435/16777216:ℚ) (334993030042,334993030052) (by decide +kernel)

private def pw468 := cornerPower qLo qHi (15857357/16777216:ℚ) (9145042056709,9145042056717) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw333,pw67,![pw465,pw466,pw467,pw468]⟩

private def pw469 := cornerPower qLo qHi (33395049/33554432:ℚ) (9924819203468,9924819203472) (by decide +kernel)

private def pw470 := cornerPower qLo qHi (889193/33554432:ℚ) (31688688442,31688688447) (by decide +kernel)

private def pw471 := cornerPower qLo qHi (3305111/33554432:ℚ) (253883253881,253883253890) (by decide +kernel)

private def pw472 := cornerPower qLo qHi (31297897/33554432:ℚ) (8955278147123,8955278147133) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw333,pw88,![pw469,pw470,pw471,pw472]⟩

private def shift_100101011100 : Fin 3 → ℚ := ![(89473/262144:ℚ), (-11447/32768:ℚ), (-8106783/8388608:ℚ)]

private def mixed_100101011100 : ℚ := (25227/16384:ℚ)

private def form_100101011100 : CornerBilinear := cornerBilinearOf 2 shift_100101011100 mixed_100101011100

private theorem check_100101011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101011100) (cross:=mixed_100101011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101011100) (ps:=profiles) box_100101011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt90 pt104 pt107 pt108 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw89,pw68,pw90] (by decide +kernel) (gx:=gap48Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private def box_100101011101 : RayRectangle := box_10010101110.half false true

private theorem check_100101011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101011101 :=
  adaptiveCornerCheck_omitted (r:=box_100101011101) (main:=2) ![⟨(299723761657,299723761667),
    (2504042796019,2504042796085),
    (2962962962958,2962962963027)⟩,⟨(78251337374,78251337380),
    (1975308641971,1975308642033),
    (1316872427980,1316872428031)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9027666856548,9027666856557),
    (9440428223900,9440428223913),
    (9815995952123,9815995952130)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101110 :=
  adaptiveCornerCheck_split box_10010101110 false check_100101011100 check_100101011101

private def box_10010101111 : RayRectangle := box_1001010111.half true true

private theorem check_10010101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101111 :=
  adaptiveCornerCheck_omitted (r:=box_10010101111) (main:=2) ![⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(13717421123,13717421127),
    (1316872427980,1316872428031),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8790356821163,8790356821174),
    (9248618931175,9248618931191),
    (9815995952123,9815995952130)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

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

private def box_100101100 : RayRectangle := box_10010110.half false false

private def pw473 := cornerPower qLo qHi (15304859/16777216:ℚ) (8645198181853,8645198181864) (by decide +kernel)

private def pw474 := cornerPower qLo qHi (2721947/16777216:ℚ) (559928859037,559928859051) (by decide +kernel)

private def pw475 := cornerPower qLo qHi (4618085/16777216:ℚ) (1294231962346,1294231962367) (by decide +kernel)

private def pw476 := cornerPower qLo qHi (16353435/16777216:ℚ) (9602617484717,9602617484723) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw234,pw15,![pw473,pw474,pw475,pw476]⟩

private def pw477 := cornerPower qLo qHi (32859043/33554432:ℚ) (9673525845993,9673525845998) (by decide +kernel)

private def pw478 := cornerPower qLo qHi (3498915/33554432:ℚ) (277880240350,277880240360) (by decide +kernel)

private def pw479 := cornerPower qLo qHi (6986845/33554432:ℚ) (831567550178,831567550195) (by decide +kernel)

private def pw480 := cornerPower qLo qHi (30761891/33554432:ℚ) (8713416782861,8713416782872) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw234,pw43,![pw477,pw478,pw479,pw480]⟩

private def shift_100101100 : Fin 3 → ℚ := ![(31025/65536:ℚ), (-281149/524288:ℚ), (-260541/262144:ℚ)]

private def mixed_100101100 : ℚ := (324141/131072:ℚ)

private def form_100101100 : CornerBilinear := cornerBilinearOf 2 shift_100101100 mixed_100101100

private theorem check_100101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101100) (cross:=mixed_100101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101100) (ps:=profiles) box_100101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt86 pt88 pt109 pt110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw47,pw233,pw136] (by decide +kernel) (gx:=gap32Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_100101101 : RayRectangle := box_10010110.half false true

private def box_1001011010 : RayRectangle := box_100101101.half true false

private def pw481 := cornerPower qLo qHi (31724251/33554432:ℚ) (9149401127038,9149401127047) (by decide +kernel)

private def pw482 := cornerPower qLo qHi (4461275/33554432:ℚ) (408424502425,408424502436) (by decide +kernel)

private def pw483 := cornerPower qLo qHi (8121637/33554432:ℚ) (1055588356400,1055588356419) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw234,pw234,![pw481,pw482,pw483,pw481]⟩

private def pw484 := cornerPower qLo qHi (32629243/33554432:ℚ) (9566519682883,9566519682889) (by decide +kernel)

private def pw485 := cornerPower qLo qHi (5366267/33554432:ℚ) (547326950824,547326950837) (by decide +kernel)

private def pw486 := cornerPower qLo qHi (9313797/33554432:ℚ) (1311514879152,1311514879173) (by decide +kernel)

private def pw487 := cornerPower qLo qHi (30532091/33554432:ℚ) (8610474557217,8610474557229) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw15,pw234,![pw484,pw485,pw486,pw487]⟩

private def shift_1001011010 : Fin 3 → ℚ := ![(87653/524288:ℚ), (-97679/1048576:ℚ), (-1958853/2097152:ℚ)]

private def mixed_1001011010 : ℚ := (5287/32768:ℚ)

private def form_1001011010 : CornerBilinear := cornerBilinearOf 2 shift_1001011010 mixed_1001011010

private theorem check_1001011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001011010) (cross:=mixed_1001011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001011010) (ps:=profiles) box_1001011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt109 pt111 pt87 pt112 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw56,pw57,pw103] (by decide +kernel) (gx:=gap34Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private def box_1001011011 : RayRectangle := box_100101101.half true true

private def box_10010110110 : RayRectangle := box_1001011011.half true false

private def pw488 := cornerPower qLo qHi (8072199/8388608:ℚ) (9408799893207,9408799893213) (by decide +kernel)

private def pw489 := cornerPower qLo qHi (994311/8388608:ℚ) (340454434585,340454434596) (by decide +kernel)

private def pw490 := cornerPower qLo qHi (1889273/8388608:ℚ) (941679059586,941679059604) (by decide +kernel)

private def pw491 := cornerPower qLo qHi (7810055/8388608:ℚ) (8929135391027,8929135391036) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw234,pw250,![pw488,pw489,pw490,pw491]⟩

private def pw492 := cornerPower qLo qHi (33187241/33554432:ℚ) (9827111244474,9827111244478) (by decide +kernel)

private def pw493 := cornerPower qLo qHi (4875689/33554432:ℚ) (470169972224,470169972236) (by decide +kernel)

private def pw494 := cornerPower qLo qHi (8755799/33554432:ℚ) (1189178688091,1189178688111) (by decide +kernel)

private def pw495 := cornerPower qLo qHi (30041513/33554432:ℚ) (8392228077492,8392228077505) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw15,pw250,![pw492,pw493,pw494,pw495]⟩

private def shift_10010110110 : Fin 3 → ℚ := ![(91433/524288:ℚ), (-29949/262144:ℚ), (-15737175/16777216:ℚ)]

private def mixed_10010110110 : ℚ := (6547/32768:ℚ)

private def form_10010110110 : CornerBilinear := cornerBilinearOf 2 shift_10010110110 mixed_10010110110

private theorem check_10010110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010110110) (cross:=mixed_10010110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010110110) (ps:=profiles) box_10010110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt111 pt113 pt112 pt114 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw47,pw233,pw90] (by decide +kernel) (gx:=gap34Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private def box_10010110111 : RayRectangle := box_1001011011.half true true

private theorem check_10010110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010110111 :=
  adaptiveCornerCheck_omitted (r:=box_10010110111) (main:=2) ![⟨(899171284973,899171284991),
    (3756064194031,3756064194101),
    (4444444444440,4444444444509)⟩,⟨(446386514298,446386514310),
    (3376097236044,3376097236114),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8790356821163,8790356821174),
    (9248618931175,9248618931191),
    (9815995952123,9815995952130)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1001011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011011 :=
  adaptiveCornerCheck_split box_1001011011 true check_10010110110 check_10010110111

private theorem check_100101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101101 :=
  adaptiveCornerCheck_split box_100101101 true check_1001011010 check_1001011011

private theorem check_10010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010110 :=
  adaptiveCornerCheck_split box_10010110 false check_100101100 check_100101101

private def box_10010111 : RayRectangle := box_1001011.half true true

private def box_100101110 : RayRectangle := box_10010111.half true false

private def box_1001011100 : RayRectangle := box_100101110.half false false

private def box_10010111000 : RayRectangle := box_1001011100.half true false

private def pw496 := cornerPower qLo qHi (8143105/8388608:ℚ) (9540127895462,9540127895468) (by decide +kernel)

private def pw497 := cornerPower qLo qHi (540929/8388608:ℚ) (129724938421,129724938427) (by decide +kernel)

private def pw498 := cornerPower qLo qHi (1294079/8388608:ℚ) (516939595789,516939595802) (by decide +kernel)

private def pw499 := cornerPower qLo qHi (7880961/8388608:ℚ) (9057962583653,9057962583662) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw43,pw333,![pw496,pw497,pw498,pw499]⟩

private def pw500 := cornerPower qLo qHi (16717927/16777216:ℚ) (9944046934870,9944046934874) (by decide +kernel)

private def pw501 := cornerPower qLo qHi (1513575/16777216:ℚ) (220884069553,220884069562) (by decide +kernel)

private def pw502 := cornerPower qLo qHi (3205017/16777216:ℚ) (725415795113,725415795129) (by decide +kernel)

private def pw503 := cornerPower qLo qHi (15145063/16777216:ℚ) (8502571648010,8502571648022) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw234,pw333,![pw500,pw501,pw502,pw503]⟩

private def shift_10010111000 : Fin 3 → ℚ := ![(223791/1048576:ℚ), (-22793/131072:ℚ), (-3978679/4194304:ℚ)]

private def mixed_10010111000 : ℚ := (12883/32768:ℚ)

private def form_10010111000 : CornerBilinear := cornerBilinearOf 2 shift_10010111000 mixed_10010111000

private theorem check_10010111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010111000) (cross:=mixed_10010111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010111000) (ps:=profiles) box_10010111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt88 pt115 pt110 pt116 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw68,pw56,pw90] (by decide +kernel) (gx:=gap32Cap) (gy:=gap49Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel) hx hy)

private def box_10010111001 : RayRectangle := box_1001011100.half true true

private theorem check_10010111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010111001 :=
  adaptiveCornerCheck_omitted (r:=box_10010111001) (main:=2) ![⟨(527515193131,527515193144),
    (2962962962958,2962962963027),
    (3756064194031,3756064194101)⟩,⟨(175838397709,175838397717),
    (2504042796019,2504042796085),
    (1975308641971,1975308642033)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8790356821163,8790356821174),
    (9248618931175,9248618931191),
    (9815995952123,9815995952130)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1001011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011100 :=
  adaptiveCornerCheck_split box_1001011100 true check_10010111000 check_10010111001

private def box_1001011101 : RayRectangle := box_100101110.half false true

private theorem check_1001011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011101 :=
  adaptiveCornerCheck_omitted (r:=box_1001011101) (main:=2) ![⟨(899171284973,899171284991),
    (3756064194031,3756064194101),
    (4444444444440,4444444444509)⟩,⟨(234754012125,234754012134),
    (2962962962958,2962962963027),
    (1975308641971,1975308642033)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (8856253776909,8856253776931),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_100101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101110 :=
  adaptiveCornerCheck_split box_100101110 false check_1001011100 check_1001011101

private def box_100101111 : RayRectangle := box_10010111.half true true

private theorem check_100101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101111 :=
  adaptiveCornerCheck_omitted (r:=box_100101111) (main:=2) ![⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(41152263373,41152263377),
    (1975308641971,1975308642033),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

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

private def box_10011000 : RayRectangle := box_1001100.half true false

private def pw504 := cornerPower qLo qHi (29104285/33554432:ℚ) (7981058244087,7981058244102) (by decide +kernel)

private def pw505 := cornerPower qLo qHi (8132765/33554432:ℚ) (1057881657609,1057881657628) (by decide +kernel)

private def pw506 := cornerPower qLo qHi (12838755/33554432:ℚ) (2181277311245,2181277311271) (by decide +kernel)

private def pw507 := cornerPower qLo qHi (33298589/33554432:ℚ) (9879420905978,9879420905982) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw15,pw194,![pw504,pw505,pw506,pw507]⟩

private def pw508 := cornerPower qLo qHi (29113279/33554432:ℚ) (7984967685152,7984967685167) (by decide +kernel)

private def pw509 := cornerPower qLo qHi (12336063/33554432:ℚ) (2047470226556,2047470226581) (by decide +kernel)

private def pw510 := cornerPower qLo qHi (17024065/33554432:ℚ) (3411400850631,3411400850659) (by decide +kernel)

private def pw511 := cornerPower qLo qHi (33307583/33554432:ℚ) (9883650628121,9883650628125) (by decide +kernel)

private def pt118 : CornerPoint qLo qHi := ⟨pw194,pw7,![pw508,pw509,pw510,pw511]⟩

private def pw512 := cornerPower qLo qHi (3903069/4194304:ℚ) (8922038564923,8922038564933) (by decide +kernel)

private def pw513 := cornerPower qLo qHi (1281629/4194304:ℚ) (1527237734489,1527237734511) (by decide +kernel)

private def pw514 := cornerPower qLo qHi (1864099/4194304:ℚ) (2765607734148,2765607734175) (by decide +kernel)

private def pt119 : CornerPoint qLo qHi := ⟨pw194,pw194,![pw512,pw513,pw514,pw512]⟩

private def shift_10011000 : Fin 3 → ℚ := ![(464811/2097152:ℚ), (-502047/2097152:ℚ), (-3971033/4194304:ℚ)]

private def mixed_10011000 : ℚ := (81321/131072:ℚ)

private def form_10011000 : CornerBilinear := cornerBilinearOf 2 shift_10011000 mixed_10011000

private theorem check_10011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011000) (cross:=mixed_10011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011000) (ps:=profiles) box_10011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt82 pt117 pt118 pt119 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw147,pw203,pw114,pw104] (by decide +kernel) (gx:=gap25Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private def box_10011001 : RayRectangle := box_1001100.half true true

private def box_100110010 : RayRectangle := box_10011001.half false false

private def pw515 := cornerPower qLo qHi (15144855/16777216:ℚ) (8502386567879,8502386567891) (by decide +kernel)

private def pw516 := cornerPower qLo qHi (4659095/16777216:ℚ) (1312495467104,1312495467125) (by decide +kernel)

private def pw517 := cornerPower qLo qHi (6875241/16777216:ℚ) (2431839209248,2431839209274) (by decide +kernel)

private def pw518 := cornerPower qLo qHi (16193431/16777216:ℚ) (9454131935876,9454131935883) (by decide +kernel)

private def pt120 : CornerPoint qLo qHi := ⟨pw217,pw194,![pw515,pw516,pw517,pw518]⟩

private def pw519 := cornerPower qLo qHi (16222929/16777216:ℚ) (9481442181872,9481442181879) (by decide +kernel)

private def pw520 := cornerPower qLo qHi (3640017/16777216:ℚ) (887549856284,887549856302) (by decide +kernel)

private def pw521 := cornerPower qLo qHi (5797167/16777216:ℚ) (1855809236885,1855809236909) (by decide +kernel)

private def pw522 := cornerPower qLo qHi (15174353/16777216:ℚ) (8528648976754,8528648976766) (by decide +kernel)

private def pt121 : CornerPoint qLo qHi := ⟨pw217,pw15,![pw519,pw520,pw521,pw522]⟩

private def shift_100110010 : Fin 3 → ℚ := ![(82213/131072:ℚ), (-1383251/2097152:ℚ), (-9013289/8388608:ℚ)]

private def mixed_100110010 : ℚ := (264851/131072:ℚ)

private def form_100110010 : CornerBilinear := cornerBilinearOf 2 shift_100110010 mixed_100110010

private theorem check_100110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100110010) (cross:=mixed_100110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100110010) (ps:=profiles) box_100110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt117 pt87 pt120 pt121 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw90,pw233,pw19,pw103] (by decide +kernel) (gx:=gap50Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_100110011 : RayRectangle := box_10011001.half false true

private def pw523 := cornerPower qLo qHi (33370381/33554432:ℚ) (9913202053327,9913202053330) (by decide +kernel)

private def pw524 := cornerPower qLo qHi (8204557/33554432:ℚ) (1072720922813,1072720922832) (by decide +kernel)

private def pw525 := cornerPower qLo qHi (12766963/33554432:ℚ) (2161976676510,2161976676535) (by decide +kernel)

private def pw526 := cornerPower qLo qHi (29176077/33554432:ℚ) (8012283909315,8012283909330) (by decide +kernel)

private def pt122 : CornerPoint qLo qHi := ⟨pw194,pw15,![pw523,pw524,pw525,pw526]⟩

private def gap53Cap : ℚ := cornerBlendUpper qHi (5/16:ℚ) (3/8:ℚ) pw57.cert.values.hi

private theorem gap53 : MomentBlendGap criticalQ ((5/16:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap53Cap:ℝ) :=
  momentBlendGap_rational_separated pw57 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100110011 : Fin 3 → ℚ := ![(144691/1048576:ℚ), (-110591/2097152:ℚ), (-15461513/16777216:ℚ)]

private def mixed_100110011 : ℚ := (10319/131072:ℚ)

private def form_100110011 : CornerBilinear := cornerBilinearOf 2 shift_100110011 mixed_100110011

private theorem check_100110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100110011) (cross:=mixed_100110011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100110011) (ps:=profiles) box_100110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt120 pt121 pt119 pt122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw57,pw32,pw90] (by decide +kernel) (gx:=gap53Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_10011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011001 :=
  adaptiveCornerCheck_split box_10011001 false check_100110010 check_100110011

private theorem check_1001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001100 :=
  adaptiveCornerCheck_split box_1001100 true check_10011000 check_10011001

private def box_1001101 : RayRectangle := box_100110.half false true

private def box_10011010 : RayRectangle := box_1001101.half true false

private def pw527 := cornerPower qLo qHi (33099287/33554432:ℚ) (9785864239886,9785864239891) (by decide +kernel)

private def pw528 := cornerPower qLo qHi (12127767/33554432:ℚ) (1992946471316,1992946471340) (by decide +kernel)

private def pw529 := cornerPower qLo qHi (17232361/33554432:ℚ) (3477793224487,3477793224515) (by decide +kernel)

private def pw530 := cornerPower qLo qHi (28904983/33554432:ℚ) (7894608709654,7894608709670) (by decide +kernel)

private def pt123 : CornerPoint qLo qHi := ⟨pw7,pw194,![pw527,pw528,pw529,pw530]⟩

private def gap54Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw203.cert.values.hi

private theorem gap54 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap54Cap:ℝ) :=
  momentBlendGap_rational_separated pw203 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10011010 : Fin 3 → ℚ := ![(256917/2097152:ℚ), (-48621/2097152:ℚ), (-7630225/8388608:ℚ)]

private def mixed_10011010 : ℚ := (2875/65536:ℚ)

private def form_10011010 : CornerBilinear := cornerBilinearOf 2 shift_10011010 mixed_10011010

private theorem check_10011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011010) (cross:=mixed_10011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011010) (ps:=profiles) box_10011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt118 pt119 pt84 pt123 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw19,pw18,pw103] (by decide +kernel) (gx:=gap54Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap54) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private def box_10011011 : RayRectangle := box_1001101.half true true

private def box_100110110 : RayRectangle := box_10011011.half true false

private def box_1001101100 : RayRectangle := box_100110110.half false false

private def pw531 := cornerPower qLo qHi (32292713/33554432:ℚ) (9410609025612,9410609025619) (by decide +kernel)

private def pw532 := cornerPower qLo qHi (9224041/33554432:ℚ) (1291539204371,1291539204392) (by decide +kernel)

private def pw533 := cornerPower qLo qHi (13844631/33554432:ℚ) (2458282753832,2458282753858) (by decide +kernel)

private def pw534 := cornerPower qLo qHi (30195561/33554432:ℚ) (8460537550880,8460537550892) (by decide +kernel)

private def pt124 : CornerPoint qLo qHi := ⟨pw194,pw217,![pw531,pw532,pw533,pw534]⟩

private def pw535 := cornerPower qLo qHi (8040293/8388608:ℚ) (9349924870100,9349924870108) (by decide +kernel)

private def pw536 := cornerPower qLo qHi (2797413/8388608:ℚ) (1754197896672,1754197896695) (by decide +kernel)

private def pw537 := cornerPower qLo qHi (4018331/8388608:ℚ) (3114411120114,3114411120141) (by decide +kernel)

private def pw538 := cornerPower qLo qHi (7516005/8388608:ℚ) (8402195599979,8402195599991) (by decide +kernel)

private def pt125 : CornerPoint qLo qHi := ⟨pw212,pw194,![pw535,pw536,pw537,pw538]⟩

private def pw539 := cornerPower qLo qHi (33225307/33554432:ℚ) (9844982563466,9844982563470) (by decide +kernel)

private def pw540 := cornerPower qLo qHi (10156635/33554432:ℚ) (1504542253578,1504542253600) (by decide +kernel)

private def pw541 := cornerPower qLo qHi (15009189/33554432:ℚ) (2793995662909,2793995662936) (by decide +kernel)

private def pw542 := cornerPower qLo qHi (29031003/33554432:ℚ) (7949230944749,7949230944765) (by decide +kernel)

private def pt126 : CornerPoint qLo qHi := ⟨pw212,pw217,![pw539,pw540,pw541,pw542]⟩

private def shift_1001101100 : Fin 3 → ℚ := ![(8507/65536:ℚ), (-43741/1048576:ℚ), (-7690759/8388608:ℚ)]

private def mixed_1001101100 : ℚ := (2013/32768:ℚ)

private def form_1001101100 : CornerBilinear := cornerBilinearOf 2 shift_1001101100 mixed_1001101100

private theorem check_1001101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001101100) (cross:=mixed_1001101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001101100) (ps:=profiles) box_1001101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt119 pt124 pt125 pt126 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw46,pw16,pw147] (by decide +kernel) (gx:=gap27Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private def box_1001101101 : RayRectangle := box_100110110.half false true

private theorem check_1001101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001101101 :=
  adaptiveCornerCheck_omitted (r:=box_1001101101) (main:=2) ![⟨(3009222285514,3009222285541),
    (6165745954114,6165745954171),
    (6666666666663,6666666666715)⟩,⟨(1840611287094,1840611287117),
    (5634096291049,5634096291111),
    (5064145854069,5064145854135)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (8856253776909,8856253776931),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_100110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110110 :=
  adaptiveCornerCheck_split box_100110110 false check_1001101100 check_1001101101

private def box_100110111 : RayRectangle := box_10011011.half true true

private theorem check_100110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110111 :=
  adaptiveCornerCheck_omitted (r:=box_100110111) (main:=2) ![⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(1339159542896,1339159542917),
    (5064145854069,5064145854135),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011011 :=
  adaptiveCornerCheck_split box_10011011 true check_100110110 check_100110111

private theorem check_1001101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001101 :=
  adaptiveCornerCheck_split box_1001101 true check_10011010 check_10011011

private theorem check_100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110 :=
  adaptiveCornerCheck_split box_100110 false check_1001100 check_1001101

private def box_100111 : RayRectangle := box_10011.half true true

private def box_1001110 : RayRectangle := box_100111.half true false

private def box_10011100 : RayRectangle := box_1001110.half false false

private def box_100111000 : RayRectangle := box_10011100.half true false

private def box_1001110000 : RayRectangle := box_100111000.half false false

private def box_10011100000 : RayRectangle := box_1001110000.half true false

private def pw543 := cornerPower qLo qHi (7/32:ℚ) (899171284973,899171284991) (by decide +kernel)

private def pw544 := cornerPower qLo qHi (32075381/33554432:ℚ) (9310424798712,9310424798720) (by decide +kernel)

private def pw545 := cornerPower qLo qHi (5860981/33554432:ℚ) (629430502053,629430502067) (by decide +kernel)

private def pw546 := cornerPower qLo qHi (9867659/33554432:ℚ) (1437261376192,1437261376214) (by decide +kernel)

private def pw547 := cornerPower qLo qHi (31026805/33554432:ℚ) (8832648165634,8832648165645) (by decide +kernel)

private def pt127 : CornerPoint qLo qHi := ⟨pw15,pw543,![pw544,pw545,pw546,pw547]⟩

private def pw548 := cornerPower qLo qHi (16495975/16777216:ℚ) (9735614167547,9735614167552) (by decide +kernel)

private def pw549 := cornerPower qLo qHi (3388775/16777216:ℚ) (792433357792,792433357809) (by decide +kernel)

private def pw550 := cornerPower qLo qHi (5524121/16777216:ℚ) (1719191286846,1719191286869) (by decide +kernel)

private def pw551 := cornerPower qLo qHi (14923111/16777216:ℚ) (8305924375170,8305924375184) (by decide +kernel)

private def pt128 : CornerPoint qLo qHi := ⟨pw217,pw543,![pw548,pw549,pw550,pw551]⟩

private def gap55Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-7/32:ℚ) pw56.cert.values.hi

private theorem gap55 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-7/32:ℚ):ℝ) (gap55Cap:ℝ) :=
  momentBlendGap_rational_separated pw56 (B:=(7/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10011100000 : Fin 3 → ℚ := ![(80021/524288:ℚ), (-41829/524288:ℚ), (-3898677/4194304:ℚ)]

private def mixed_10011100000 : ℚ := (4005/32768:ℚ)

private def form_10011100000 : CornerBilinear := cornerBilinearOf 2 shift_10011100000 mixed_10011100000

private theorem check_10011100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011100000) (cross:=mixed_10011100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011100000) (ps:=profiles) box_10011100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt87 pt127 pt121 pt128 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw56,pw203,pw90] (by decide +kernel) (gx:=gap50Cap) (gy:=gap55Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap55) hp (by decide +kernel) hx hy)

private def box_10011100001 : RayRectangle := box_1001110000.half true true

private theorem check_10011100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011100001 :=
  adaptiveCornerCheck_omitted (r:=box_10011100001) (main:=2) ![⟨(1339159542896,1339159542917),
    (4444444444440,4444444444509),
    (5064145854069,5064145854135)⟩,⟨(799522910413,799522910430),
    (4110497302741,4110497302810),
    (3756064194031,3756064194101)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8790356821163,8790356821174),
    (9248618931175,9248618931191),
    (9815995952123,9815995952130)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1001110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001110000 :=
  adaptiveCornerCheck_split box_1001110000 true check_10011100000 check_10011100001

private def box_1001110001 : RayRectangle := box_100111000.half false true

private theorem check_1001110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001110001 :=
  adaptiveCornerCheck_omitted (r:=box_1001110001) (main:=2) ![⟨(1840611287094,1840611287117),
    (5064145854069,5064145854135),
    (5634096291049,5634096291111)⟩,⟨(899171284973,899171284991),
    (4444444444440,4444444444509),
    (3756064194031,3756064194101)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (8856253776909,8856253776931),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_100111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111000 :=
  adaptiveCornerCheck_split box_100111000 false check_1001110000 check_1001110001

private def box_100111001 : RayRectangle := box_10011100.half true true

private theorem check_100111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111001 :=
  adaptiveCornerCheck_omitted (r:=box_100111001) (main:=2) ![⟨(1582545579396,1582545579418),
    (4444444444440,4444444444509),
    (5634096291049,5634096291111)⟩,⟨(527515193131,527515193144),
    (3756064194031,3756064194101),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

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

private def pw552 := cornerPower qLo qHi (26386239/33554432:ℚ) (6832405919625,6832405919646) (by decide +kernel)

private def pw553 := cornerPower qLo qHi (17997631/33554432:ℚ) (3725742929053,3725742929080) (by decide +kernel)

private def pw554 := cornerPower qLo qHi (23945409/33554432:ℚ) (5858132598271,5858132598295) (by decide +kernel)

private def pw555 := cornerPower qLo qHi (34774847/33554432:ℚ) (10582571860272,10582571860279) (by decide +kernel)

private def pt129 : CornerPoint qLo qHi := ⟨pw7,pw125,![pw552,pw553,pw554,pw555]⟩

private def pw556 := cornerPower qLo qHi (13043149/16777216:ℚ) (6709717833988,6709717834009) (by decide +kernel)

private def pw557 := cornerPower qLo qHi (16316979/16777216:ℚ) (9568710802132,9568710802138) (by decide +kernel)

private def pw558 := cornerPower qLo qHi (17237453/16777216:ℚ) (10438266479991,10438266479997) (by decide +kernel)

private def pt130 : CornerPoint qLo qHi := ⟨pw125,pw0,![pw556,pw556,pw557,pw558]⟩

private def pw559 := cornerPower qLo qHi (15337047/16777216:ℚ) (8674033555939,8674033555950) (by decide +kernel)

private def pw560 := cornerPower qLo qHi (11142743/16777216:ℚ) (5227669584830,5227669584855) (by decide +kernel)

private def pw561 := cornerPower qLo qHi (14023081/16777216:ℚ) (7526078463924,7526078463941) (by decide +kernel)

private def pt131 : CornerPoint qLo qHi := ⟨pw125,pw125,![pw559,pw560,pw561,pw559]⟩

private def pw562 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def shift_101000 : Fin 3 → ℚ := ![(-762583/2097152:ℚ), (1038123/4194304:ℚ), (-328183/524288:ℚ)]

private def mixed_101000 : ℚ := (-477205/1048576:ℚ)

private def form_101000 : CornerBilinear := cornerBilinearOf 2 shift_101000 mixed_101000

private theorem check_101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101000) (cross:=mixed_101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101000) (ps:=profiles) box_101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt83 pt129 pt130 pt131 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw147,pw562,pw103,pw193] (by decide +kernel) (gx:=gap12Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_101001 : RayRectangle := box_10100.half true true

private def box_1010010 : RayRectangle := box_101001.half false false

private def pw563 := cornerPower qLo qHi (28773897/33554432:ℚ) (7837938294839,7837938294855) (by decide +kernel)

private def pw564 := cornerPower qLo qHi (20385289/33554432:ℚ) (4539016706702,4539016706729) (by decide +kernel)

private def pw565 := cornerPower qLo qHi (25752055/33554432:ℚ) (6573967905455,6573967905476) (by decide +kernel)

private def pw566 := cornerPower qLo qHi (32968201/33554432:ℚ) (9724508920294,9724508920299) (by decide +kernel)

private def pt132 : CornerPoint qLo qHi := ⟨pw151,pw125,![pw563,pw564,pw565,pw566]⟩

private def pw567 := cornerPower qLo qHi (32888609/33554432:ℚ) (9687325103325,9687325103330) (by decide +kernel)

private def pw568 := cornerPower qLo qHi (16111393/33554432:ℚ) (3126110459746,3126110459774) (by decide +kernel)

private def pw569 := cornerPower qLo qHi (21637343/33554432:ℚ) (4988750630387,4988750630414) (by decide +kernel)

private def pw570 := cornerPower qLo qHi (28694305/33554432:ℚ) (7803603067496,7803603067512) (by decide +kernel)

private def pt133 : CornerPoint qLo qHi := ⟨pw151,pw7,![pw567,pw568,pw569,pw570]⟩

private def gap56Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap56 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap56Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010010 : Fin 3 → ℚ := ![(1205183/2097152:ℚ), (-2413223/4194304:ℚ), (-4970243/4194304:ℚ)]

private def mixed_1010010 : ℚ := (498563/524288:ℚ)

private def form_1010010 : CornerBilinear := cornerBilinearOf 2 shift_1010010 mixed_1010010

private theorem check_1010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010010) (cross:=mixed_1010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010010) (ps:=profiles) box_1010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt129 pt84 pt132 pt133 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw160,pw562,pw104] (by decide +kernel) (gx:=gap18Cap) (gy:=gap56Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) hp (by decide +kernel) hx hy)

private def box_1010011 : RayRectangle := box_101001.half false true

private def box_10100110 : RayRectangle := box_1010011.half true false

private def pw571 := cornerPower qLo qHi (1926303/2097152:ℚ) (8739900146353,8739900146364) (by decide +kernel)

private def pw572 := cornerPower qLo qHi (1139871/2097152:ℚ) (3804896214792,3804896214820) (by decide +kernel)

private def pw573 := cornerPower qLo qHi (1481569/2097152:ℚ) (5765227330926,5765227330950) (by decide +kernel)

private def pt134 : CornerPoint qLo qHi := ⟨pw151,pw151,![pw571,pw572,pw573,pw571]⟩

private def pw574 := cornerPower qLo qHi (32717481/33554432:ℚ) (9607555667450,9607555667455) (by decide +kernel)

private def pw575 := cornerPower qLo qHi (20134569/33554432:ℚ) (4450853958635,4450853958663) (by decide +kernel)

private def pw576 := cornerPower qLo qHi (26002775/33554432:ℚ) (6675699753087,6675699753109) (by decide +kernel)

private def pw577 := cornerPower qLo qHi (28523177/33554432:ℚ) (7729968677372,7729968677388) (by decide +kernel)

private def pt135 : CornerPoint qLo qHi := ⟨pw125,pw151,![pw574,pw575,pw576,pw577]⟩

private def shift_10100110 : Fin 3 → ℚ := ![(218339/2097152:ℚ), (32381/2097152:ℚ), (-7442161/8388608:ℚ)]

private def mixed_10100110 : ℚ := (891/65536:ℚ)

private def form_10100110 : CornerBilinear := cornerBilinearOf 2 shift_10100110 mixed_10100110

private theorem check_10100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10100110) (cross:=mixed_10100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10100110) (ps:=profiles) box_10100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt132 pt134 pt131 pt135 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw17,pw45,pw103] (by decide +kernel) (gx:=gap20Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_10100111 : RayRectangle := box_1010011.half true true

private def box_101001110 : RayRectangle := box_10100111.half true false

private def box_1010011100 : RayRectangle := box_101001110.half false false

private def pw578 := cornerPower qLo qHi (7963005/8388608:ℚ) (9207874315544,9207874315552) (by decide +kernel)

private def pw579 := cornerPower qLo qHi (4292989/8388608:ℚ) (3458491098248,3458491098275) (by decide +kernel)

private def pw580 := cornerPower qLo qHi (5668483/8388608:ℚ) (5372826867370,5372826867395) (by decide +kernel)

private def pw581 := cornerPower qLo qHi (7438717/8388608:ℚ) (8265666019435,8265666019448) (by decide +kernel)

private def pt136 : CornerPoint qLo qHi := ⟨pw151,pw168,![pw578,pw579,pw580,pw581]⟩

private def pw582 := cornerPower qLo qHi (15884521/16777216:ℚ) (9169883973565,9169883973573) (by decide +kernel)

private def pw583 := cornerPower qLo qHi (9593065/16777216:ℚ) (4123163218180,4123163218207) (by decide +kernel)

private def pw584 := cornerPower qLo qHi (12427031/16777216:ℚ) (6214356345534,6214356345557) (by decide +kernel)

private def pw585 := cornerPower qLo qHi (14835945/16777216:ℚ) (8229161446943,8229161446957) (by decide +kernel)

private def pt137 : CornerPoint qLo qHi := ⟨pw181,pw151,![pw582,pw583,pw584,pw585]⟩

private def pw586 := cornerPower qLo qHi (1024967/1048576:ℚ) (9645498390114,9645498390119) (by decide +kernel)

private def pw587 := cornerPower qLo qHi (566215/1048576:ℚ) (3765603985980,3765603986008) (by decide +kernel)

private def pw588 := cornerPower qLo qHi (744505/1048576:ℚ) (5811187529677,5811187529701) (by decide +kernel)

private def pw589 := cornerPower qLo qHi (893895/1048576:ℚ) (7764989126786,7764989126802) (by decide +kernel)

private def pt138 : CornerPoint qLo qHi := ⟨pw181,pw168,![pw586,pw587,pw588,pw589]⟩

private def gap57Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (11/16:ℚ) pw160.cert.values.hi

private theorem gap57 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((11/16:ℚ):ℝ) (gap57Cap:ℝ) :=
  momentBlendGap_rational_separated pw160 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010011100 : Fin 3 → ℚ := ![(56541/524288:ℚ), (147/32768:ℚ), (-3750103/4194304:ℚ)]

private def mixed_1010011100 : ℚ := (635/32768:ℚ)

private def form_1010011100 : CornerBilinear := cornerBilinearOf 2 shift_1010011100 mixed_1010011100

private theorem check_1010011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010011100) (cross:=mixed_1010011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010011100) (ps:=profiles) box_1010011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt134 pt136 pt137 pt138 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw18,pw113,pw147] (by decide +kernel) (gx:=gap57Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_1010011101 : RayRectangle := box_101001110.half false true

private theorem check_1010011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011101 :=
  adaptiveCornerCheck_omitted (r:=box_1010011101) (main:=2) ![⟨(5924903518724,5924903518747),
    (8031758343689,8031758343724),
    (8451144436577,8451144436606)⟩,⟨(4376936354876,4376936354903),
    (7596218781107,7596218781148),
    (7142184228789,7142184228836)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (8856253776909,8856253776931),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_101001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001110 :=
  adaptiveCornerCheck_split box_101001110 false check_1010011100 check_1010011101

private def box_101001111 : RayRectangle := box_10100111.half true true

private theorem check_101001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001111 :=
  adaptiveCornerCheck_omitted (r:=box_101001111) (main:=2) ![⟨(5521833861285,5521833861310),
    (7596218781107,7596218781148),
    (8451144436577,8451144436606)⟩,⟨(3669518874201,3669518874229),
    (7142184228789,7142184228836),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100111 :=
  adaptiveCornerCheck_split box_10100111 true check_101001110 check_101001111

private theorem check_1010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011 :=
  adaptiveCornerCheck_split box_1010011 true check_10100110 check_10100111

private theorem check_101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001 :=
  adaptiveCornerCheck_split box_101001 false check_1010010 check_1010011

private theorem check_10100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100 :=
  adaptiveCornerCheck_split box_10100 true check_101000 check_101001

private def box_10101 : RayRectangle := box_1010.half false true

private def box_101010 : RayRectangle := box_10101.half true false

private def box_1010100 : RayRectangle := box_101010.half false false

private def pw590 := cornerPower qLo qHi (14271549/16777216:ℚ) (7738527197201,7738527197218) (by decide +kernel)

private def pw591 := cornerPower qLo qHi (17185731/16777216:ℚ) (10388668028186,10388668028192) (by decide +kernel)

private def pw592 := cornerPower qLo qHi (16368701/16777216:ℚ) (9616829099753,9616829099758) (by decide +kernel)

private def pt139 : CornerPoint qLo qHi := ⟨pw139,pw0,![pw590,pw590,pw591,pw592]⟩

private def pw593 := cornerPower qLo qHi (16287329/16777216:ℚ) (9541166839061,9541166839067) (by decide +kernel)

private def pw594 := cornerPower qLo qHi (12093025/16777216:ℚ) (5951715917305,5951715917328) (by decide +kernel)

private def pw595 := cornerPower qLo qHi (15169951/16777216:ℚ) (8524727928064,8524727928076) (by decide +kernel)

private def pw596 := cornerPower qLo qHi (14190177/16777216:ℚ) (7668711069377,7668711069393) (by decide +kernel)

private def pt140 : CornerPoint qLo qHi := ⟨pw139,pw125,![pw593,pw594,pw595,pw596]⟩

private def shift_1010100 : Fin 3 → ℚ := ![(116581/131072:ℚ), (-932727/1048576:ℚ), (-13134565/8388608:ℚ)]

private def mixed_1010100 : ℚ := (139059/131072:ℚ)

private def form_1010100 : CornerBilinear := cornerBilinearOf 2 shift_1010100 mixed_1010100

private theorem check_1010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010100) (cross:=mixed_1010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010100) (ps:=profiles) box_1010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt130 pt131 pt139 pt140 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw122,pw136,pw136] (by decide +kernel) (gx:=gap22Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_1010101 : RayRectangle := box_101010.half false true

private def box_10101010 : RayRectangle := box_1010101.half true false

private def pw597 := cornerPower qLo qHi (7637727/8388608:ℚ) (8618886923750,8618886923762) (by decide +kernel)

private def pw598 := cornerPower qLo qHi (6589151/8388608:ℚ) (6820247492854,6820247492875) (by decide +kernel)

private def pw599 := cornerPower qLo qHi (8090913/8388608:ℚ) (9443395605414,9443395605421) (by decide +kernel)

private def pt141 : CornerPoint qLo qHi := ⟨pw139,pw139,![pw597,pw598,pw599,pw597]⟩

private def pw600 := cornerPower qLo qHi (30445971/33554432:ℚ) (8572012281354,8572012281365) (by decide +kernel)

private def pw601 := cornerPower qLo qHi (36662893/33554432:ℚ) (11507589151304,11507589151318) (by decide +kernel)

private def pt142 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw600,pw600,pw601,pw600]⟩

private def pw602 := cornerPower qLo qHi (4056661/4194304:ℚ) (9484883715593,9484883715599) (by decide +kernel)

private def pw603 := cornerPower qLo qHi (3532373/4194304:ℚ) (7616796288166,7616796288183) (by decide +kernel)

private def pw604 := cornerPower qLo qHi (4331947/4194304:ℚ) (10525101521102,10525101521108) (by decide +kernel)

private def pt143 : CornerPoint qLo qHi := ⟨pw0,pw139,![pw602,pw603,pw604,pw603]⟩

private def gap58Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw122.cert.values.hi

private theorem gap58 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap58Cap:ℝ) :=
  momentBlendGap_rational_separated pw122 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10101010 : Fin 3 → ℚ := ![(198223/2097152:ℚ), (85891/2097152:ℚ), (-14535859/16777216:ℚ)]

private def mixed_10101010 : ℚ := (493/262144:ℚ)

private def form_10101010 : CornerBilinear := cornerBilinearOf 2 shift_10101010 mixed_10101010

private theorem check_10101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101010) (cross:=mixed_10101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101010) (ps:=profiles) box_10101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt139 pt141 pt142 pt143 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw90,pw147,pw100,pw103] (by decide +kernel) (gx:=gap58Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap58) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_10101011 : RayRectangle := box_1010101.half true true

private def box_101010110 : RayRectangle := box_10101011.half true false

private def pw605 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw606 := cornerPower qLo qHi (7890189/8388608:ℚ) (9074778734947,9074778734956) (by decide +kernel)

private def pw607 := cornerPower qLo qHi (6317325/8388608:ℚ) (6379715032911,6379715032933) (by decide +kernel)

private def pw608 := cornerPower qLo qHi (7838451/8388608:ℚ) (8980645543004,8980645543013) (by decide +kernel)

private def pw609 := cornerPower qLo qHi (7365901/8388608:ℚ) (8137793050795,8137793050810) (by decide +kernel)

private def pt144 : CornerPoint qLo qHi := ⟨pw139,pw605,![pw606,pw607,pw608,pw609]⟩

private def pw610 := cornerPower qLo qHi (16731255/16777216:ℚ) (9956614928730,9956614928733) (by decide +kernel)

private def pw611 := cornerPower qLo qHi (13585527/16777216:ℚ) (7157290389869,7157290389888) (by decide +kernel)

private def pw612 := cornerPower qLo qHi (16823177/16777216:ℚ) (10043454651571,10043454651574) (by decide +kernel)

private def pt145 : CornerPoint qLo qHi := ⟨pw0,pw605,![pw610,pw611,pw612,pw611]⟩

private def gap59Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-13/16:ℚ) pw112.cert.values.hi

private theorem gap59 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap59Cap:ℝ) :=
  momentBlendGap_rational_separated pw112 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101010110 : Fin 3 → ℚ := ![(12721/131072:ℚ), (17173/524288:ℚ), (-3664063/4194304:ℚ)]

private def mixed_101010110 : ℚ := (313/65536:ℚ)

private def form_101010110 : CornerBilinear := cornerBilinearOf 2 shift_101010110 mixed_101010110

private theorem check_101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101010110) (cross:=mixed_101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101010110) (ps:=profiles) box_101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt141 pt144 pt143 pt145 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw45,pw104,pw147] (by decide +kernel) (gx:=gap58Cap) (gy:=gap59Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap58) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap59) hp (by decide +kernel) hx hy)

private def box_101010111 : RayRectangle := box_10101011.half true true

private theorem check_101010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010111 :=
  adaptiveCornerCheck_omitted (r:=box_101010111) (main:=2) ![⟨(9027666856548,9027666856557),
    (9248618931175,9248618931191),
    (10000000000000,10000000000000)⟩,⟨(6762016379352,6762016379372),
    (8856253776909,8856253776931),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101011 :=
  adaptiveCornerCheck_split box_10101011 true check_101010110 check_101010111

private theorem check_1010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101 :=
  adaptiveCornerCheck_split box_1010101 true check_10101010 check_10101011

private theorem check_101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010 :=
  adaptiveCornerCheck_split box_101010 false check_1010100 check_1010101

private def box_101011 : RayRectangle := box_10101.half true true

private def box_1010110 : RayRectangle := box_101011.half true false

private def box_10101100 : RayRectangle := box_1010110.half false false

private def box_101011000 : RayRectangle := box_10101100.half true false

private def box_1010110000 : RayRectangle := box_101011000.half false false

private def pw613 := cornerPower qLo qHi (31693491/33554432:ℚ) (9135344425701,9135344425710) (by decide +kernel)

private def pw614 := cornerPower qLo qHi (21207731/33554432:ℚ) (4832670781698,4832670781724) (by decide +kernel)

private def pw615 := cornerPower qLo qHi (27026765/33554432:ℚ) (7097142720506,7097142720525) (by decide +kernel)

private def pw616 := cornerPower qLo qHi (29596339/33554432:ℚ) (8195976133909,8195976133923) (by decide +kernel)

private def pt146 : CornerPoint qLo qHi := ⟨pw125,pw181,![pw613,pw614,pw615,pw616]⟩

private def pw617 := cornerPower qLo qHi (31624335/33554432:ℚ) (9103770661252,9103770661261) (by decide +kernel)

private def pw618 := cornerPower qLo qHi (23235727/33554432:ℚ) (5585346064193,5585346064218) (by decide +kernel)

private def pw619 := cornerPower qLo qHi (29193073/33554432:ℚ) (8019682842917,8019682842932) (by decide +kernel)

private def pw620 := cornerPower qLo qHi (29527183/33554432:ℚ) (8165643191224,8165643191238) (by decide +kernel)

private def pt147 : CornerPoint qLo qHi := ⟨pw605,pw125,![pw617,pw618,pw619,pw620]⟩

private def pw621 := cornerPower qLo qHi (32643031/33554432:ℚ) (9572927659326,9572927659332) (by decide +kernel)

private def pw622 := cornerPower qLo qHi (22157271/33554432:ℚ) (5180080007401,5180080007427) (by decide +kernel)

private def pw623 := cornerPower qLo qHi (28174377/33554432:ℚ) (7580683547004,7580683547022) (by decide +kernel)

private def pw624 := cornerPower qLo qHi (28448727/33554432:ℚ) (7698014198877,7698014198893) (by decide +kernel)

private def pt148 : CornerPoint qLo qHi := ⟨pw605,pw181,![pw621,pw622,pw623,pw624]⟩

private def gap60Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (13/16:ℚ) pw113.cert.values.hi

private theorem gap60 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((13/16:ℚ):ℝ) (gap60Cap:ℝ) :=
  momentBlendGap_rational_separated pw113 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010110000 : Fin 3 → ℚ := ![(106747/1048576:ℚ), (20767/1048576:ℚ), (-7413847/8388608:ℚ)]

private def mixed_1010110000 : ℚ := (701/65536:ℚ)

private def form_1010110000 : CornerBilinear := cornerBilinearOf 2 shift_1010110000 mixed_1010110000

private theorem check_1010110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010110000) (cross:=mixed_1010110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010110000) (ps:=profiles) box_1010110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt131 pt146 pt147 pt148 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw31,pw122,pw147] (by decide +kernel) (gx:=gap60Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap60) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_1010110001 : RayRectangle := box_101011000.half false true

private theorem check_1010110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110001 :=
  adaptiveCornerCheck_omitted (r:=box_1010110001) (main:=2) ![⟨(7639265736443,7639265736460),
    (8856253776909,8856253776931),
    (9248618931175,9248618931191)⟩,⟨(5924903518724,5924903518747),
    (8451144436577,8451144436606),
    (8031758343689,8031758343724)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (8856253776909,8856253776931),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_101011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011000 :=
  adaptiveCornerCheck_split box_101011000 false check_1010110000 check_1010110001

private def box_101011001 : RayRectangle := box_10101100.half true true

private theorem check_101011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011001 :=
  adaptiveCornerCheck_omitted (r:=box_101011001) (main:=2) ![⟨(7195706193738,7195706193757),
    (8451144436577,8451144436606),
    (9248618931175,9248618931191)⟩,⟨(5129342821721,5129342821747),
    (8031758343689,8031758343724),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101100 :=
  adaptiveCornerCheck_split box_10101100 true check_101011000 check_101011001

private def box_10101101 : RayRectangle := box_1010110.half false true

private theorem check_10101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101101 :=
  adaptiveCornerCheck_omitted (r:=box_10101101) (main:=2) ![⟨(9027666856548,9027666856557),
    (9248618931175,9248618931191),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (7596218781107,7596218781148),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110 :=
  adaptiveCornerCheck_split box_1010110 false check_10101100 check_10101101

private def box_1010111 : RayRectangle := box_101011.half true true

private theorem check_1010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010111 :=
  adaptiveCornerCheck_omitted (r:=box_1010111) (main:=2) ![⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (6666666666663,6666666666715),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011 :=
  adaptiveCornerCheck_split box_101011 true check_1010110 check_1010111

private theorem check_10101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101 :=
  adaptiveCornerCheck_split box_10101 true check_101010 check_101011

private theorem check_1010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010 :=
  adaptiveCornerCheck_split box_1010 false check_10100 check_10101

private def box_1011 : RayRectangle := box_101.half true true

private def box_10110 : RayRectangle := box_1011.half true false

private def box_101100 : RayRectangle := box_10110.half false false

private def box_1011000 : RayRectangle := box_101100.half true false

private def box_10110000 : RayRectangle := box_1011000.half false false

private def box_101100000 : RayRectangle := box_10110000.half true false

private def box_1011000000 : RayRectangle := box_101100000.half false false

private def pw625 := cornerPower qLo qHi (32046001/33554432:ℚ) (9296911789383,9296911789391) (by decide +kernel)

private def pw626 := cornerPower qLo qHi (13171633/33554432:ℚ) (2271592628723,2271592628748) (by decide +kernel)

private def pw627 := cornerPower qLo qHi (18285647/33554432:ℚ) (3820684562687,3820684562715) (by decide +kernel)

private def pw628 := cornerPower qLo qHi (29948849/33554432:ℚ) (8351236619962,8351236619975) (by decide +kernel)

private def pt149 : CornerPoint qLo qHi := ⟨pw7,pw212,![pw625,pw626,pw627,pw628]⟩

private def pw629 := cornerPower qLo qHi (15971877/16777216:ℚ) (9249940900147,9249940900155) (by decide +kernel)

private def pw630 := cornerPower qLo qHi (7583269/16777216:ℚ) (2840562760591,2840562760618) (by decide +kernel)

private def pw631 := cornerPower qLo qHi (10242523/16777216:ℚ) (4574272298823,4574272298850) (by decide +kernel)

private def pw632 := cornerPower qLo qHi (14923301/16777216:ℚ) (8306091986285,8306091986298) (by decide +kernel)

private def pt150 : CornerPoint qLo qHi := ⟨pw168,pw7,![pw629,pw630,pw631,pw632]⟩

private def pw633 := cornerPower qLo qHi (8247007/8388608:ℚ) (9733779882403,9733779882407) (by decide +kernel)

private def pw634 := cornerPower qLo qHi (3528415/8388608:ℚ) (2534424583584,2534424583610) (by decide +kernel)

private def pw635 := cornerPower qLo qHi (4860193/8388608:ℚ) (4210233853428,4210233853455) (by decide +kernel)

private def pw636 := cornerPower qLo qHi (7198431/8388608:ℚ) (7846500126075,7846500126091) (by decide +kernel)

private def pt151 : CornerPoint qLo qHi := ⟨pw168,pw212,![pw633,pw634,pw635,pw636]⟩

private def gap61Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (9/16:ℚ) pw16.cert.values.hi

private theorem gap61 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((9/16:ℚ):ℝ) (gap61Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1011000000 : Fin 3 → ℚ := ![(15255/131072:ℚ), (-15615/1048576:ℚ), (-7590953/8388608:ℚ)]

private def mixed_1011000000 : ℚ := (2213/65536:ℚ)

private def form_1011000000 : CornerBilinear := cornerBilinearOf 2 shift_1011000000 mixed_1011000000

private theorem check_1011000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1011000000) (cross:=mixed_1011000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1011000000) (ps:=profiles) box_1011000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt84 pt149 pt150 pt151 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw32,pw160,pw147] (by decide +kernel) (gx:=gap61Cap) (gy:=gap51Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap61) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) hp (by decide +kernel) hx hy)

private def box_1011000001 : RayRectangle := box_101100000.half false true

private theorem check_1011000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011000001 :=
  adaptiveCornerCheck_omitted (r:=box_1011000001) (main:=2) ![⟨(4376936354876,4376936354903),
    (7142184228789,7142184228836),
    (7596218781107,7596218781148)⟩,⟨(3009222285514,3009222285541),
    (6666666666663,6666666666715),
    (6165745954114,6165745954171)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (8856253776909,8856253776931),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_101100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100000 :=
  adaptiveCornerCheck_split box_101100000 false check_1011000000 check_1011000001

private def box_101100001 : RayRectangle := box_10110000.half true true

private theorem check_101100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100001 :=
  adaptiveCornerCheck_omitted (r:=box_101100001) (main:=2) ![⟨(4017478628693,4017478628721),
    (6666666666663,6666666666715),
    (7596218781107,7596218781148)⟩,⟨(2398568731244,2398568731270),
    (6165745954114,6165745954171),
    (5634096291049,5634096291111)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110000 :=
  adaptiveCornerCheck_split box_10110000 true check_101100000 check_101100001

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

private theorem check_10111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10111 :=
  adaptiveCornerCheck_omitted (r:=box_10111) (main:=2) ![⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(370370370368,370370370380),
    (4444444444440,4444444444509),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (0,0),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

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

private def box_11000000000000 : RayRectangle := box_1100000000000.half true false

private def box_110000000000000 : RayRectangle := box_11000000000000.half false false

private def box_1100000000000000 : RayRectangle := box_110000000000000.half true false

private def pw637 := cornerPower qLo qHi (4163063/4194304:ℚ) (9882202552625,9882202552629) (by decide +kernel)

private def pw638 := cornerPower qLo qHi (64009/4194304:ℚ) (13214301687,13214301690) (by decide +kernel)

private def pw639 := cornerPower qLo qHi (31241/4194304:ℚ) (4239384974,4239384977) (by decide +kernel)

private def pw640 := cornerPower qLo qHi (4130295/4194304:ℚ) (9759201838340,9759201838345) (by decide +kernel)

private def pt152 : CornerPoint qLo qHi := ⟨pw3,pw291,![pw637,pw638,pw639,pw640]⟩

private def pw641 := cornerPower qLo qHi (4163495/4194304:ℚ) (9883827939271,9883827939274) (by decide +kernel)

private def pw642 := cornerPower qLo qHi (30809/4194304:ℚ) (4146847584,4146847587) (by decide +kernel)

private def pw643 := cornerPower qLo qHi (63577/4194304:ℚ) (13073227688,13073227691) (by decide +kernel)

private def pw644 := cornerPower qLo qHi (4130727/4194304:ℚ) (9760819729314,9760819729319) (by decide +kernel)

private def pt153 : CornerPoint qLo qHi := ⟨pw291,pw3,![pw641,pw642,pw643,pw644]⟩

private def pw645 := cornerPower qLo qHi (16722723/16777216:ℚ) (9948568776460,9948568776464) (by decide +kernel)

private def pw646 := cornerPower qLo qHi (185565/16777216:ℚ) (7933386017,7933386020) (by decide +kernel)

private def pw647 := cornerPower qLo qHi (16460579/16777216:ℚ) (9702525001790,9702525001795) (by decide +kernel)

private def pt154 : CornerPoint qLo qHi := ⟨pw291,pw291,![pw645,pw646,pw646,pw647]⟩

private def gap62Cap : ℚ := 4*(pw308.cert.values.hi)

private theorem gap62 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap62Cap:ℝ) :=
  momentBlendGap_rational_uniform pw308 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000000000 : Fin 3 → ℚ := ![(-2661/65536:ℚ), (-933/65536:ℚ), (-8197175/8388608:ℚ)]

private def mixed_1100000000000000 : ℚ := (-1137/256:ℚ)

private def form_1100000000000000 : CornerBilinear := cornerBilinearOf 2 shift_1100000000000000 mixed_1100000000000000

private theorem check_1100000000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000000000) (cross:=mixed_1100000000000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000000000) (ps:=profiles) box_1100000000000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt152 pt153 pt154 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw99,pw99,pw103] (by decide +kernel) (gx:=gap62Cap) (gy:=gap62Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) hp (by decide +kernel) hx hy)

private def box_1100000000000001 : RayRectangle := box_110000000000000.half true true

private def box_11000000000000010 : RayRectangle := box_1100000000000001.half false false

private def pw648 := cornerPower qLo qHi (33377367/33554432:ℚ) (9916491531099,9916491531103) (by decide +kernel)

private def pw649 := cornerPower qLo qHi (439209/33554432:ℚ) (10360743850,10360743853) (by decide +kernel)

private def pw650 := cornerPower qLo qHi (308137/33554432:ℚ) (5907745937,5907745941) (by decide +kernel)

private def pw651 := cornerPower qLo qHi (32984151/33554432:ℚ) (9731966768743,9731966768748) (by decide +kernel)

private def pt155 : CornerPoint qLo qHi := ⟨pw308,pw291,![pw648,pw649,pw650,pw651]⟩

private def pw652 := cornerPower qLo qHi (33486197/33554432:ℚ) (9967787989117,9967787989120) (by decide +kernel)

private def pw653 := cornerPower qLo qHi (592523/33554432:ℚ) (16652901849,16652901853) (by decide +kernel)

private def pw654 := cornerPower qLo qHi (199307/33554432:ℚ) (2961509626,2961509629) (by decide +kernel)

private def pw655 := cornerPower qLo qHi (32830837/33554432:ℚ) (9660368105510,9660368105515) (by decide +kernel)

private def pt156 : CornerPoint qLo qHi := ⟨pw308,pw259,![pw652,pw653,pw654,pw655]⟩

private def gap63Cap : ℚ := 4*(pw318.cert.values.hi)

private theorem gap63 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/256:ℚ):ℝ) (gap63Cap:ℝ) :=
  momentBlendGap_rational_uniform pw318 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap64Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (1/64:ℚ) pw309.cert.values.hi

private theorem gap64 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap64Cap:ℝ) :=
  momentBlendGap_rational_separated pw309 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000000010 : Fin 3 → ℚ := ![(2471/65536:ℚ), (4005/16384:ℚ), (-513383/524288:ℚ)]

private def mixed_11000000000000010 : ℚ := (-4899/256:ℚ)

private def form_11000000000000010 : CornerBilinear := cornerBilinearOf 2 shift_11000000000000010 mixed_11000000000000010

private theorem check_11000000000000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000000010) (cross:=mixed_11000000000000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000000010) (ps:=profiles) box_11000000000000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt152 pt65 pt155 pt156 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw99,pw99,pw103] (by decide +kernel) (gx:=gap63Cap) (gy:=gap64Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap64) hp (by decide +kernel) hx hy)

private def box_11000000000000011 : RayRectangle := box_1100000000000001.half false true

private def box_110000000000000110 : RayRectangle := box_11000000000000011.half true false

private def pw656 := cornerPower qLo qHi (3/256:ℚ) (8694593040,8694593044) (by decide +kernel)

private def pw657 := cornerPower qLo qHi (33434175/33554432:ℚ) (9943255502054,9943255502057) (by decide +kernel)

private def pw658 := cornerPower qLo qHi (513473/33554432:ℚ) (13271649594,13271649597) (by decide +kernel)

private def pw659 := cornerPower qLo qHi (251329/33554432:ℚ) (4277112296,4277112299) (by decide +kernel)

private def pw660 := cornerPower qLo qHi (32909887/33554432:ℚ) (9697260617111,9697260617116) (by decide +kernel)

private def pt157 : CornerPoint qLo qHi := ⟨pw308,pw656,![pw657,pw658,pw659,pw660]⟩

private def pw661 := cornerPower qLo qHi (33507009/33554432:ℚ) (9977608740235,9977608740238) (by decide +kernel)

private def pw662 := cornerPower qLo qHi (440639/33554432:ℚ) (10414260377,10414260380) (by decide +kernel)

private def pw663 := cornerPower qLo qHi (309567/33554432:ℚ) (5951259205,5951259208) (by decide +kernel)

private def pw664 := cornerPower qLo qHi (32851649/33554432:ℚ) (9670075999755,9670075999761) (by decide +kernel)

private def pt158 : CornerPoint qLo qHi := ⟨pw291,pw656,![pw661,pw662,pw663,pw664]⟩

private def gap65Cap : ℚ := cornerBlendUpper qHi (1/256:ℚ) (1/128:ℚ) pw319.cert.values.hi

private theorem gap65 : MomentBlendGap criticalQ ((1/256:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap65Cap:ℝ) :=
  momentBlendGap_rational_separated pw319 (B:=(1/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap66Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (3/256:ℚ) pw309.cert.values.hi

private theorem gap66 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((3/256:ℚ):ℝ) (gap66Cap:ℝ) :=
  momentBlendGap_rational_separated pw309 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000000000110 : Fin 3 → ℚ := ![(6967/65536:ℚ), (13483/65536:ℚ), (-8213983/8388608:ℚ)]

private def mixed_110000000000000110 : ℚ := (-4755/256:ℚ)

private def form_110000000000000110 : CornerBilinear := cornerBilinearOf 2 shift_110000000000000110 mixed_110000000000000110

private theorem check_110000000000000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000000110) (cross:=mixed_110000000000000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000000110) (ps:=profiles) box_110000000000000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt155 pt157 pt154 pt158 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw99,pw99,pw103] (by decide +kernel) (gx:=gap65Cap) (gy:=gap66Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap65) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap66) hp (by decide +kernel) hx hy)

private def box_110000000000000111 : RayRectangle := box_11000000000000011.half true true

private theorem check_110000000000000111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000000111 :=
  adaptiveCornerCheck_omitted (r:=box_110000000000000111) (main:=2) ![⟨(2898197679,2898197682),
    (390184423104,390184423130),
    (585276634656,585276634690)⟩,⟨(11100880060,11100880063),
    (741938606226,741938606264),
    (877914951986,877914952028)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9692210209335,9692210209340),
    (9862225117251,9862225117256),
    (9908301040253,9908301040258)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000000000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000000011 :=
  adaptiveCornerCheck_split box_11000000000000011 true check_110000000000000110 check_110000000000000111

private theorem check_1100000000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000001 :=
  adaptiveCornerCheck_split box_1100000000000001 false check_11000000000000010 check_11000000000000011

private theorem check_110000000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000000 :=
  adaptiveCornerCheck_split box_110000000000000 true check_1100000000000000 check_1100000000000001

private def box_110000000000001 : RayRectangle := box_11000000000000.half false true

private def box_1100000000000010 : RayRectangle := box_110000000000001.half true false

private def box_11000000000000100 : RayRectangle := box_1100000000000010.half true false

private def pw665 := cornerPower qLo qHi (4172391/4194304:ℚ) (9917320791678,9917320791682) (by decide +kernel)

private def pw666 := cornerPower qLo qHi (38297/4194304:ℚ) (5854322824,5854322828) (by decide +kernel)

private def pw667 := cornerPower qLo qHi (54681/4194304:ℚ) (10294979857,10294979860) (by decide +kernel)

private def pw668 := cornerPower qLo qHi (4123239/4194304:ℚ) (9732790300662,9732790300667) (by decide +kernel)

private def pt159 : CornerPoint qLo qHi := ⟨pw291,pw308,![pw665,pw666,pw667,pw668]⟩

private def pw669 := cornerPower qLo qHi (33491215/33554432:ℚ) (9970155552675,9970155552679) (by decide +kernel)

private def pw670 := cornerPower qLo qHi (194289/33554432:ℚ) (2844203957,2844203961) (by decide +kernel)

private def pw671 := cornerPower qLo qHi (587505/33554432:ℚ) (16429926930,16429926934) (by decide +kernel)

private def pw672 := cornerPower qLo qHi (32835855/33554432:ℚ) (9662708455357,9662708455362) (by decide +kernel)

private def pt160 : CornerPoint qLo qHi := ⟨pw259,pw308,![pw669,pw670,pw671,pw672]⟩

private def shift_11000000000000100 : Fin 3 → ℚ := ![(29139/131072:ℚ), (2261/32768:ℚ), (-16428811/16777216:ℚ)]

private def mixed_11000000000000100 : ℚ := (-5077/256:ℚ)

private def form_11000000000000100 : CornerBilinear := cornerBilinearOf 2 shift_11000000000000100 mixed_11000000000000100

private theorem check_11000000000000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000000100) (cross:=mixed_11000000000000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000000100) (ps:=profiles) box_11000000000000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt153 pt159 pt95 pt160 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw99,pw99,pw103] (by decide +kernel) (gx:=gap64Cap) (gy:=gap63Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap64) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) hp (by decide +kernel) hx hy)

private def box_11000000000000101 : RayRectangle := box_1100000000000010.half true true

private def box_110000000000001010 : RayRectangle := box_11000000000000101.half false false

private def pw673 := cornerPower qLo qHi (522463/524288:ℚ) (9944885058814,9944885058818) (by decide +kernel)

private def pw674 := cornerPower qLo qHi (3873/524288:ℚ) (4184242956,4184242959) (by decide +kernel)

private def pw675 := cornerPower qLo qHi (7969/524288:ℚ) (13130308376,13130308379) (by decide +kernel)

private def pw676 := cornerPower qLo qHi (514271/524288:ℚ) (9698875177860,9698875177865) (by decide +kernel)

private def pt161 : CornerPoint qLo qHi := ⟨pw656,pw308,![pw673,pw674,pw675,pw676]⟩

private def pw677 := cornerPower qLo qHi (33508771/33554432:ℚ) (9978440355366,9978440355369) (by decide +kernel)

private def pw678 := cornerPower qLo qHi (307805/33554432:ℚ) (5897660421,5897660424) (by decide +kernel)

private def pw679 := cornerPower qLo qHi (438877/33554432:ℚ) (10348333594,10348333597) (by decide +kernel)

private def pw680 := cornerPower qLo qHi (32853411/33554432:ℚ) (9670898061468,9670898061474) (by decide +kernel)

private def pt162 : CornerPoint qLo qHi := ⟨pw656,pw291,![pw677,pw678,pw679,pw680]⟩

private def shift_110000000000001010 : Fin 3 → ℚ := ![(11853/65536:ℚ), (2215/16384:ℚ), (-4107057/4194304:ℚ)]

private def mixed_110000000000001010 : ℚ := (-4821/256:ℚ)

private def form_110000000000001010 : CornerBilinear := cornerBilinearOf 2 shift_110000000000001010 mixed_110000000000001010

private theorem check_110000000000001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000001010) (cross:=mixed_110000000000001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000001010) (ps:=profiles) box_110000000000001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt159 pt154 pt161 pt162 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw99,pw99,pw103] (by decide +kernel) (gx:=gap66Cap) (gy:=gap65Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap66) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap65) hp (by decide +kernel) hx hy)

private def box_110000000000001011 : RayRectangle := box_11000000000000101.half false true

private theorem check_110000000000001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000001011 :=
  adaptiveCornerCheck_omitted (r:=box_110000000000001011) (main:=2) ![⟨(11100880060,11100880063),
    (741938606226,741938606264),
    (877914951986,877914952028)⟩,⟨(2898197679,2898197682),
    (390184423104,390184423130),
    (585276634656,585276634690)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9692210209335,9692210209340),
    (9862225117251,9862225117256),
    (9908301040253,9908301040258)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000000000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000000101 :=
  adaptiveCornerCheck_split box_11000000000000101 false check_110000000000001010 check_110000000000001011

private theorem check_1100000000000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000010 :=
  adaptiveCornerCheck_split box_1100000000000010 true check_11000000000000100 check_11000000000000101

private def box_1100000000000011 : RayRectangle := box_110000000000001.half true true

private theorem check_1100000000000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000011 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000000011) (main:=2) ![⟨(8694593040,8694593044),
    (585276634656,585276634690),
    (877914951986,877914952028)⟩,⟨(8694593040,8694593044),
    (585276634656,585276634690),
    (877914951986,877914952028)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9631079216065,9631079216070),
    (9815995952123,9815995952130),
    (9908301040253,9908301040258)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000001 :=
  adaptiveCornerCheck_split box_110000000000001 true check_1100000000000010 check_1100000000000011

private theorem check_11000000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000000 :=
  adaptiveCornerCheck_split box_11000000000000 false check_110000000000000 check_110000000000001

private def box_11000000000001 : RayRectangle := box_1100000000000.half true true

private theorem check_11000000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000001 :=
  adaptiveCornerCheck_omitted (r:=box_11000000000001) (main:=2) ![⟨(4572473707,4572473710),
    (0,0),
    (877914951986,877914952028)⟩,⟨(26083779124,26083779128),
    (877914951986,877914952028),
    (1316872427980,1316872428031)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (9723070854223,9723070854231),
    (9908301040253,9908301040258)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000 :=
  adaptiveCornerCheck_split box_1100000000000 true check_11000000000000 check_11000000000001

private def box_1100000000001 : RayRectangle := box_110000000000.half false true

private theorem check_1100000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000001) (main:=2) ![⟨(26083779124,26083779128),
    (877914951986,877914952028),
    (1316872427980,1316872428031)⟩,⟨(13717421123,13717421127),
    (0,0),
    (1316872427980,1316872428031)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9387986332496,9387986332503),
    (9629511313651,9629511313660),
    (9908301040253,9908301040258)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000 :=
  adaptiveCornerCheck_split box_110000000000 false check_1100000000000 check_1100000000001

private def box_110000000001 : RayRectangle := box_11000000000.half true true

private theorem check_110000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000001 :=
  adaptiveCornerCheck_omitted (r:=box_110000000001) (main:=2) ![⟨(13717421123,13717421127),
    (0,0),
    (1316872427980,1316872428031)⟩,⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9027666856548,9027666856557),
    (9440428223900,9440428223913),
    (9815995952123,9815995952130)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000 :=
  adaptiveCornerCheck_split box_11000000000 true check_110000000000 check_110000000001

private def box_11000000001 : RayRectangle := box_1100000000.half false true

private theorem check_11000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001 :=
  adaptiveCornerCheck_omitted (r:=box_11000000001) (main:=2) ![⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(41152263373,41152263377),
    (0,0),
    (1975308641971,1975308642033)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8790356821163,8790356821174),
    (9248618931175,9248618931191),
    (9815995952123,9815995952130)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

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

private theorem check_110000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000001 :=
  adaptiveCornerCheck_omitted (r:=box_110000001) (main:=2) ![⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(123456790122,123456790128),
    (0,0),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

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

private def pw681 := cornerPower qLo qHi (39096397/33554432:ℚ) (12741502945922,12741502945946) (by decide +kernel)

private def pw682 := cornerPower qLo qHi (5541965/33554432:ℚ) (576000471203,576000471217) (by decide +kernel)

private def pw683 := cornerPower qLo qHi (11235251/33554432:ℚ) (1765541560525,1765541560549) (by decide +kernel)

private def pw684 := cornerPower qLo qHi (22319181/33554432:ℚ) (5240202798544,5240202798570) (by decide +kernel)

private def pt163 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw681,pw682,pw683,pw684]⟩

private def pw685 := cornerPower qLo qHi (13724001/8388608:ℚ) (21819784930585,21819784930702) (by decide +kernel)

private def pw686 := cornerPower qLo qHi (3053215/8388608:ℚ) (2015154861707,2015154861732) (by decide +kernel)

private def pw687 := cornerPower qLo qHi (1141089/8388608:ℚ) (423482466292,423482466304) (by decide +kernel)

private def pt164 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw685,pw686,pw687,pw687]⟩

private def pw688 := cornerPower qLo qHi (46152123/33554432:ℚ) (16573912759921,16573912759981) (by decide +kernel)

private def pw689 := cornerPower qLo qHi (12597691/33554432:ℚ) (2116720591086,2116720591111) (by decide +kernel)

private def pw690 := cornerPower qLo qHi (20956741/33554432:ℚ) (4742334953580,4742334953606) (by decide +kernel)

private def pt165 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw688,pw689,pw690,pw689]⟩

private def pw691 := cornerPower qLo qHi (66169497/33554432:ℚ) (29337157251162,29337157251377) (by decide +kernel)

private def pw692 := cornerPower qLo qHi (939367/33554432:ℚ) (34569142307,34569142311) (by decide +kernel)

private def pt166 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw691,pw692,pw692,pw692]⟩

private def gap67Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw16.cert.values.hi

private theorem gap67 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap67Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap68Cap : ℚ := 4*(pw7.cert.values.hi)

private theorem gap68 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap68Cap:ℝ) :=
  momentBlendGap_rational_uniform pw7 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_111 : Fin 3 → ℚ := ![(666441/4194304:ℚ), (324711/1048576:ℚ), (-15263455/16777216:ℚ)]

private def mixed_111 : ℚ := (-4217767/8388608:ℚ)

private def form_111 : CornerBilinear := cornerBilinearOf 2 shift_111 mixed_111

private theorem check_111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111) (cross:=mixed_111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111) (ps:=profiles) box_111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt163 pt164 pt165 pt166 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw20,pw204,pw160,pw17] (by decide +kernel) (gx:=gap67Cap) (gy:=gap68Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap67) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap68) hp (by decide +kernel) hx hy)

private theorem check_11 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11 :=
  adaptiveCornerCheck_split box_11 false check_110 check_111

private theorem check_1 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_split box_1 true check_10 check_11

private theorem check_root : AdaptiveCornerCheck 2 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 6 → Fin 4 → ℚ := ![![(607/7920:ℚ), (911/1980:ℚ), (1223/2640:ℚ), (0:ℚ)], ![(607/8000:ℚ), (911/2000:ℚ), (3669/8000:ℚ), (1/100:ℚ)], ![(607/7920:ℚ), (223/495:ℚ), (749/1584:ℚ), (0:ℚ)], ![(607/8000:ℚ), (223/500:ℚ), (749/1600:ℚ), (1/100:ℚ)], ![(59/880:ℚ), (911/1980:ℚ), (749/1584:ℚ), (0:ℚ)], ![(531/8000:ℚ), (911/2000:ℚ), (749/1600:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(1223/2640:ℚ), (911/1980:ℚ), (607/7920:ℚ)], ![(3836451009/8388608000:ℚ), (3833388159/8388608000:ℚ), (11230763/131072000:ℚ)], ![(749/1584:ℚ), (223/495:ℚ), (607/7920:ℚ)], ![(783258211/1677721600:ℚ), (3753548233/8388608000:ℚ), (89846089/1048576000:ℚ)], ![(749/1584:ℚ), (911/1980:ℚ), (59/880:ℚ)], ![(391578927/838860800:ℚ), (3833614649/8388608000:ℚ), (639204081/8388608000:ℚ)]]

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


end HlawkaExplicitHighZeroBox10101000Ray2
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![x, y, 1]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 6 → Fin 4 → ℚ := ![![(607/7920:ℚ), (911/1980:ℚ), (1223/2640:ℚ), (0:ℚ)], ![(607/8000:ℚ), (911/2000:ℚ), (3669/8000:ℚ), (1/100:ℚ)], ![(607/7920:ℚ), (223/495:ℚ), (749/1584:ℚ), (0:ℚ)], ![(607/8000:ℚ), (223/500:ℚ), (749/1600:ℚ), (1/100:ℚ)], ![(59/880:ℚ), (911/1980:ℚ), (749/1584:ℚ), (0:ℚ)], ![(531/8000:ℚ), (911/2000:ℚ), (749/1600:ℚ), (1/100:ℚ)]]
      let A : Fin 6 → Fin 3 → ℚ := ![![(1223/2640:ℚ), (911/1980:ℚ), (607/7920:ℚ)], ![(3836451009/8388608000:ℚ), (3833388159/8388608000:ℚ), (11230763/131072000:ℚ)], ![(749/1584:ℚ), (223/495:ℚ), (607/7920:ℚ)], ![(783258211/1677721600:ℚ), (3753548233/8388608000:ℚ), (89846089/1048576000:ℚ)], ![(749/1584:ℚ), (911/1980:ℚ), (59/880:ℚ)], ![(391578927/838860800:ℚ), (3833614649/8388608000:ℚ), (639204081/8388608000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox10101000Ray2.verified x y hx hy
  refine ⟨h,?_⟩
  intro j
  have Hj := H j
  fin_cases j <;> exact Hj


#print axioms solution

