-- Prove2me | solution 2 for HlawkaSchatten.LpThreshold.critical_budget_thin_weight_interior_strip_ray95_group_3
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:34:52.651963+00:00
-- url     : https://prove2.me/submissions/86325ef5-2fd8-465a-bfd0-19e2a523a173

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

namespace HlawkaSeamThinStrip111001Chart0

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

private def profiles : List CornerProfile := rayProfiles.map (fun p => cornerProfileOf 0 p.weights p.coefficients)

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

private def box_0000 : RayRectangle := box_000.half false false

private def box_00000 : RayRectangle := box_0000.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (13576603/16777216:ℚ) (7149840201605,7149840201625) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (19977829/16777216:ℚ) (13188189030953,13188189030981) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw1,pw1]⟩

private def pw3 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (23112547/33554432:ℚ) (5538488619059,5538488619084) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (35607709/33554432:ℚ) (10987091602762,10987091602772) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (31501155/33554432:ℚ) (9047631776443,9047631776452) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (19891357/33554432:ℚ) (4365942687099,4365942687127) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (30440291/33554432:ℚ) (8569477756328,8569477756340) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (36668573/33554432:ℚ) (11510414972135,11510414972149) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw9,pw8,pw10]⟩

private def pw11 := cornerPower qLo qHi (16202959/33554432:ℚ) (3154316700486,3154316700514) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (25740081/33554432:ℚ) (6569123785784,6569123785805) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (24591567/33554432:ℚ) (6110652895387,6110652895410) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (32980175/33554432:ℚ) (9730107486326,9730107486330) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw11,pw12,pw13,pw14]⟩

private def pw15 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw17 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw18 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap1Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw18.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw19 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw20 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (by decide +kernel)

private def pw21 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw22 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def shift_00000 : Fin 3 → ℚ := ![(501943/524288:ℚ), (2535803/8388608:ℚ), (858167/4194304:ℚ)]

private def mixed_00000 : ℚ := (352261/2097152:ℚ)

private def form_00000 : CornerBilinear := cornerBilinearOf 0 shift_00000 mixed_00000

private theorem check_00000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00000) (cross:=mixed_00000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00000) (ps:=profiles) box_00000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw19,pw20,pw21,pw22] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_00001 : RayRectangle := box_0000.half true true

private def box_000010 : RayRectangle := box_00001.half false false

private def pw23 := cornerPower qLo qHi (18521795/33554432:ℚ) (3899184361387,3899184361415) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (31809853/33554432:ℚ) (9188561487361,9188561487369) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (35299011/33554432:ℚ) (10836504568947,10836504568956) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw23,pw24,pw25,pw23]⟩

private def pw26 := cornerPower qLo qHi (19808645/33554432:ℚ) (4337203642880,4337203642908) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (30523003/33554432:ℚ) (8606412743167,8606412743179) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (28197253/33554432:ℚ) (7590441444172,7590441444189) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw26,pw27,pw28,pw28]⟩

private def pw29 := cornerPower qLo qHi (15694319/33554432:ℚ) (2998821535059,2998821535086) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (26248721/33554432:ℚ) (6776053610880,6776053610901) (by decide +kernel)

private def pw31 := cornerPower qLo qHi (32471535/33554432:ℚ) (9493337578063,9493337578070) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (24082927/33554432:ℚ) (5911545205582,5911545205606) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw29,pw30,pw31,pw32]⟩

private def gap2Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw33 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def pw34 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def pw35 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def shift_000010 : Fin 3 → ℚ := ![(18619011/16777216:ℚ), (36245/65536:ℚ), (188657/524288:ℚ)]

private def mixed_000010 : ℚ := (238213/524288:ℚ)

private def form_000010 : CornerBilinear := cornerBilinearOf 0 shift_000010 mixed_000010

private theorem check_000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000010) (cross:=mixed_000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000010) (ps:=profiles) box_000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw33,pw34,pw34,pw35] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_000011 : RayRectangle := box_00001.half false true

private def pw36 := cornerPower qLo qHi (12571803/33554432:ℚ) (2109830437672,2109830437697) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (20982629/33554432:ℚ) (4751623394600,4751623394627) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (29349019/33554432:ℚ) (8087688982749,8087688982764) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw36,pw37,pw38,pw38]⟩

private def pw39 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def pw40 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw41 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def shift_000011 : Fin 3 → ℚ := ![(17774355/16777216:ℚ), (127383/262144:ℚ), (95593/262144:ℚ)]

private def mixed_000011 : ℚ := (241585/524288:ℚ)

private def form_000011 : CornerBilinear := cornerBilinearOf 0 shift_000011 mixed_000011

private theorem check_000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000011) (cross:=mixed_000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000011) (ps:=profiles) box_000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt6 pt3 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw39,pw40,pw21,pw41] (by decide +kernel) (gx:=gap2Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private theorem check_00001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00001 :=
  adaptiveCornerCheck_split box_00001 false check_000010 check_000011

private theorem check_0000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_split box_0000 true check_00000 check_00001

private def box_0001 : RayRectangle := box_000.half false true

private def box_00010 : RayRectangle := box_0001.half false false

private def pw42 := cornerPower qLo qHi (16311501/33554432:ℚ) (3187873232410,3187873232438) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (25631539/33554432:ℚ) (6525272930642,6525272930664) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (41477325/33554432:ℚ) (13993069524293,13993069524328) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw42,pw43,pw42,pw44]⟩

private def pw45 := cornerPower qLo qHi (9044049/33554432:ℚ) (1251823155053,1251823155074) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (16121775/33554432:ℚ) (3129303857985,3129303858012) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (25821265/33554432:ℚ) (6601992842727,6601992842748) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (34209873/33554432:ℚ) (10311365325168,10311365325173) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw45,pw46,pw47,pw48]⟩

private def pw49 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw49.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw49 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw50 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw51 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (by decide +kernel)

private def shift_00010 : Fin 3 → ℚ := ![(15078161/16777216:ℚ), (179663/1048576:ℚ), (586629/4194304:ℚ)]

private def mixed_00010 : ℚ := (26051/1048576:ℚ)

private def form_00010 : CornerBilinear := cornerBilinearOf 0 shift_00010 mixed_00010

private theorem check_00010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010) (cross:=mixed_00010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010) (ps:=profiles) box_00010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt7 pt8 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw39,pw40,pw50,pw51] (by decide +kernel) (gx:=gap3Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_00011 : RayRectangle := box_0001.half false true

private def pw52 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (3192777/8388608:ℚ) (2163089299853,2163089299878) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (5195831/8388608:ℚ) (4680287274575,4680287274601) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (11581385/8388608:ℚ) (16672727289166,16672727289227) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw52,pw0,![pw53,pw54,pw53,pw55]⟩

private def pw56 := cornerPower qLo qHi (699637/4194304:ℚ) (585108700869,585108700883) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (1397515/4194304:ℚ) (1751830032430,1751830032453) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (2796789/4194304:ℚ) (5260733237903,5260733237928) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (4893941/4194304:ℚ) (12769991987012,12769991987036) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw52,pw7,![pw56,pw57,pw58,pw59]⟩

private def gap4Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw60 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def pw61 := cornerPower (2-qHi) (2-qLo) (32/45:ℚ) (8680575036273,8680575036307) (by decide +kernel)

private def shift_00011 : Fin 3 → ℚ := ![(3800075/4194304:ℚ), (840791/4194304:ℚ), (303649/2097152:ℚ)]

private def mixed_00011 : ℚ := (365/8192:ℚ)

private def form_00011 : CornerBilinear := cornerBilinearOf 0 shift_00011 mixed_00011

private theorem check_00011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011) (cross:=mixed_00011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011) (ps:=profiles) box_00011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt9 pt10 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw60,pw60,pw61] (by decide +kernel) (gx:=gap4Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private theorem check_0001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001 :=
  adaptiveCornerCheck_split box_0001 false check_00010 check_00011

private theorem check_000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_split box_000 false check_0000 check_0001

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half false false

private def box_00100 : RayRectangle := box_0010.half true false

private def box_001000 : RayRectangle := box_00100.half false false

private def pw62 := cornerPower qLo qHi (13524081/33554432:ℚ) (2368683448275,2368683448301) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (28418959/33554432:ℚ) (7685251234251,7685251234268) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (38689905/33554432:ℚ) (12532173505447,12532173505469) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw62,pw63,pw64,pw62]⟩

private def pw65 := cornerPower qLo qHi (10917299/33554432:ℚ) (1687008642146,1687008642170) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (22637133/33554432:ℚ) (5359012698339,5359012698364) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (36083123/33554432:ℚ) (11220501464940,11220501464952) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (19305907/33554432:ℚ) (4164035337075,4164035337102) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw65,pw66,pw67,pw68]⟩

private def pw69 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def pw70 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private def shift_001000 : Fin 3 → ℚ := ![(15759231/16777216:ℚ), (226027/524288:ℚ), (39683/2097152:ℚ)]

private def mixed_001000 : ℚ := (110347/524288:ℚ)

private def form_001000 : CornerBilinear := cornerBilinearOf 0 shift_001000 mixed_001000

private theorem check_001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000) (cross:=mixed_001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000) (ps:=profiles) box_001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt12 pt6 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw69,pw21,pw70,pw33] (by decide +kernel) (gx:=gap1Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_001001 : RayRectangle := box_00100.half false true

private def pw71 := cornerPower qLo qHi (8473625/33554432:ℚ) (1129012058446,1129012058465) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (16692199/33554432:ℚ) (3306600868186,3306600868213) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (33639449/33554432:ℚ) (10040188008244,10040188008248) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (25250841/33554432:ℚ) (6372330170272,6372330170295) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw71,pw72,pw73,pw74]⟩

private def pw75 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def shift_001001 : Fin 3 → ℚ := ![(17622999/16777216:ℚ), (75921/131072:ℚ), (726905/2097152:ℚ)]

private def mixed_001001 : ℚ := (339421/524288:ℚ)

private def form_001001 : CornerBilinear := cornerBilinearOf 0 shift_001001 mixed_001001

private theorem check_001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001001) (cross:=mixed_001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001001) (ps:=profiles) box_001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt13 pt7 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw75,pw19,pw22,pw50] (by decide +kernel) (gx:=gap2Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private theorem check_00100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100 :=
  adaptiveCornerCheck_split box_00100 false check_001000 check_001001

private def box_00101 : RayRectangle := box_0010.half true true

private def box_001010 : RayRectangle := box_00101.half true false

private def pw76 := cornerPower qLo qHi (5884941/16777216:ℚ) (1900541142760,1900541142784) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (12989427/16777216:ℚ) (6665968729261,6665968729283) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (20565005/16777216:ℚ) (13807810829771,13807810829804) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw0,pw17,![pw76,pw77,pw78,pw76]⟩

private def pw79 := cornerPower qLo qHi (3054469/16777216:ℚ) (672155606366,672155606381) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (7431291/16777216:ℚ) (2750863821528,2750863821555) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (17734533/16777216:ℚ) (10919364807878,10919364807888) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (11443077/16777216:ℚ) (5452749751553,5452749751578) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw7,pw17,![pw79,pw80,pw81,pw82]⟩

private def pw83 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw84 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw84.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw84 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw85 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def shift_001010 : Fin 3 → ℚ := ![(14250035/16777216:ℚ), (264647/1048576:ℚ), (-878023/2097152:ℚ)]

private def mixed_001010 : ℚ := (-76311/131072:ℚ)

private def form_001010 : CornerBilinear := cornerBilinearOf 0 shift_001010 mixed_001010

private theorem check_001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001010) (cross:=mixed_001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001010) (ps:=profiles) box_001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt15 pt14 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw85,pw50,pw51,pw60] (by decide +kernel) (gx:=gap0Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_001011 : RayRectangle := box_00101.half true true

private def pw86 := cornerPower qLo qHi (10047363/33554432:ℚ) (1478967490203,1478967490225) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (23507069/33554432:ℚ) (5689076995516,5689076995541) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (43601795/33554432:ℚ) (15145952150926,15145952150971) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw0,pw52,![pw86,pw87,pw88,pw86]⟩

private def pw89 := cornerPower qLo qHi (4095043/33554432:ℚ) (356574552937,356574552948) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (12682173/33554432:ℚ) (2139263293352,2139263293377) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (37649475/33554432:ℚ) (12002243736679,12002243736696) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (20872259/33554432:ℚ) (4712070070075,4712070070102) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw7,pw52,![pw89,pw90,pw91,pw92]⟩

private def gap6Cap : ℚ := 4*(pw83.cert.values.hi)

private theorem gap6 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_uniform pw83 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw93 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def pw94 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (by decide +kernel)

private def pw95 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def shift_001011 : Fin 3 → ℚ := ![(14919939/16777216:ℚ), (38067/131072:ℚ), (-208119/2097152:ℚ)]

private def mixed_001011 : ℚ := (-18211/65536:ℚ)

private def form_001011 : CornerBilinear := cornerBilinearOf 0 shift_001011 mixed_001011

private theorem check_001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001011) (cross:=mixed_001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001011) (ps:=profiles) box_001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt17 pt16 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw93,pw60,pw94,pw95] (by decide +kernel) (gx:=gap0Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_00101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101 :=
  adaptiveCornerCheck_split box_00101 true check_001010 check_001011

private theorem check_0010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_split box_0010 true check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half false true

private def box_00110 : RayRectangle := box_0011.half true false

private def box_001100 : RayRectangle := box_00110.half false false

private def pw96 := cornerPower qLo qHi (5548177/33554432:ℚ) (577024122011,577024122025) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (11229039/33554432:ℚ) (1763994613783,1763994613806) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (30714001/33554432:ℚ) (8691926533698,8691926533709) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw96,pw97,pw98,pw98]⟩

private def pw99 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def pw100 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def shift_001100 : Fin 3 → ℚ := ![(16506379/16777216:ℚ), (935581/2097152:ℚ), (650369/2097152:ℚ)]

private def mixed_001100 : ℚ := (301153/524288:ℚ)

private def form_001100 : CornerBilinear := cornerBilinearOf 0 shift_001100 mixed_001100

private theorem check_001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001100) (cross:=mixed_001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001100) (ps:=profiles) box_001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt14 pt9 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw93,pw99,pw100,pw100] (by decide +kernel) (gx:=gap3Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_001101 : RayRectangle := box_00110.half false true

private def box_0011010 : RayRectangle := box_001101.half false false

private def pw101 := cornerPower qLo qHi (7308015/33554432:ℚ) (892962746969,892962746986) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (13663505/33554432:ℚ) (2407503980584,2407503980610) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (24085231/33554432:ℚ) (5912441612840,5912441612863) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (36668143/33554432:ℚ) (11510201036599,11510201036613) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw17,pw7,![pw101,pw102,pw103,pw104]⟩

private def pw105 := cornerPower qLo qHi (241873/2097152:ℚ) (326015152342,326015152353) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (544559/2097152:ℚ) (1179966787407,1179966787427) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (1814737/2097152:ℚ) (7951309434347,7951309434362) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (2076881/2097152:ℚ) (9847231763520,9847231763524) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw17,pw15,![pw105,pw106,pw107,pw108]⟩

private def pw109 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def shift_0011010 : Fin 3 → ℚ := ![(15588753/16777216:ℚ), (14899/65536:ℚ), (407041/2097152:ℚ)]

private def mixed_0011010 : ℚ := (57825/524288:ℚ)

private def form_0011010 : CornerBilinear := cornerBilinearOf 0 shift_0011010 mixed_0011010

private theorem check_0011010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011010) (cross:=mixed_0011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011010) (ps:=profiles) box_0011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt19 pt20 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw109,pw16,pw40,pw22] (by decide +kernel) (gx:=gap5Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_0011011 : RayRectangle := box_001101.half false true

private def pw110 := cornerPower qLo qHi (1125793/16777216:ℚ) (138173498394,138173498401) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (3068511/16777216:ℚ) (677059773372,677059773387) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (13708705/16777216:ℚ) (7260417542365,7260417542384) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (17903009/16777216:ℚ) (11084233467574,11084233467585) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw52,pw15,![pw110,pw111,pw112,pw113]⟩

private def pw114 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def pw115 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def pw116 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private def shift_0011011 : Fin 3 → ℚ := ![(3920823/4194304:ℚ), (571307/2097152:ℚ), (424397/2097152:ℚ)]

private def mixed_0011011 : ℚ := (92537/524288:ℚ)

private def form_0011011 : CornerBilinear := cornerBilinearOf 0 shift_0011011 mixed_0011011

private theorem check_0011011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011011) (cross:=mixed_0011011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011011) (ps:=profiles) box_0011011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt21 pt11 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw114,pw115,pw50,pw116] (by decide +kernel) (gx:=gap6Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private theorem check_001101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001101 :=
  adaptiveCornerCheck_split box_001101 false check_0011010 check_0011011

private theorem check_00110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_split box_00110 false check_001100 check_001101

private def box_00111 : RayRectangle := box_0011.half true true

private def box_001110 : RayRectangle := box_00111.half false false

private def box_0011100 : RayRectangle := box_001110.half true false

private def pw117 := cornerPower qLo qHi (3449215/33554432:ℚ) (271650240571,271650240581) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (9133697/33554432:ℚ) (1271547165896,1271547165917) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (32809343/33554432:ℚ) (9650345865926,9650345865931) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (28615039/33554432:ℚ) (7769463797780,7769463797796) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw15,pw17,![pw117,pw118,pw119,pw120]⟩

private def shift_0011100 : Fin 3 → ℚ := ![(15733471/16777216:ℚ), (900153/2097152:ℚ), (263915/2097152:ℚ)]

private def mixed_0011100 : ℚ := (265725/524288:ℚ)

private def form_0011100 : CornerBilinear := cornerBilinearOf 0 shift_0011100 mixed_0011100

private theorem check_0011100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011100) (cross:=mixed_0011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011100) (ps:=profiles) box_0011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt16 pt19 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw109,pw16,pw34,pw40] (by decide +kernel) (gx:=gap3Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_0011101 : RayRectangle := box_001110.half true true

private def box_00111010 : RayRectangle := box_0011101.half true false

private def pw121 := cornerPower qLo qHi (4892693/33554432:ℚ) (472771518380,472771518393) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (13981675/33554432:ℚ) (2496962472209,2496962472235) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (36349973/33554432:ℚ) (11352306428249,11352306428262) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (21669909/33554432:ℚ) (5000656534332,5000656534358) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw7,pw83,![pw121,pw122,pw123,pw124]⟩

private def pw125 := cornerPower qLo qHi (146867/2097152:ℚ) (147854582623,147854582630) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (508493/2097152:ℚ) (1058525587538,1058525587557) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (2112947/2097152:ℚ) (10119636406698,10119636406702) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (1719731/2097152:ℚ) (7301712850554,7301712850572) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw15,pw83,![pw125,pw126,pw127,pw128]⟩

private def pw129 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw130 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap7Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw130.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw130 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw131 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def shift_00111010 : Fin 3 → ℚ := ![(7800913/8388608:ℚ), (1768385/4194304:ℚ), (66135/1048576:ℚ)]

private def mixed_00111010 : ℚ := (58451/131072:ℚ)

private def form_00111010 : CornerBilinear := cornerBilinearOf 0 shift_00111010 mixed_00111010

private theorem check_00111010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111010) (cross:=mixed_00111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111010) (ps:=profiles) box_00111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt24 pt23 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw131,pw75,pw22,pw50] (by decide +kernel) (gx:=gap3Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_00111011 : RayRectangle := box_0011101.half true true

private def pw132 := cornerPower qLo qHi (1376015/33554432:ℚ) (63307645184,63307645189) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (7012593/33554432:ℚ) (836429903721,836429903738) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (34930447/33554432:ℚ) (10657720690423,10657720690431) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (26541839/33554432:ℚ) (6896375360514,6896375360534) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw15,pw52,![pw132,pw133,pw134,pw135]⟩

private def gap8Cap : ℚ := 4*(pw129.cert.values.hi)

private theorem gap8 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_uniform pw129 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw136 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def pw137 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def shift_00111011 : Fin 3 → ℚ := ![(15434203/16777216:ℚ), (368819/1048576:ℚ), (-6343/65536:ℚ)]

private def mixed_00111011 : ℚ := (-176207/262144:ℚ)

private def form_00111011 : CornerBilinear := cornerBilinearOf 0 shift_00111011 mixed_00111011

private theorem check_00111011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111011) (cross:=mixed_00111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111011) (ps:=profiles) box_00111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt18 pt25 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw136,pw115,pw137,pw35] (by decide +kernel) (gx:=gap3Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_0011101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011101 :=
  adaptiveCornerCheck_split box_0011101 true check_00111010 check_00111011

private theorem check_001110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001110 :=
  adaptiveCornerCheck_split box_001110 true check_0011100 check_0011101

private def box_001111 : RayRectangle := box_00111.half false true

private def box_0011110 : RayRectangle := box_001111.half true false

private def box_00111100 : RayRectangle := box_0011110.half false false

private def pw138 := cornerPower qLo qHi (2237503/33554432:ℚ) (136806227792,136806227799) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (6151105/33554432:ℚ) (679523966825,679523966840) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (31597631/33554432:ℚ) (9091589521329,9091589521338) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw17,pw17,![pw138,pw139,pw140,pw140]⟩

private def pw141 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def shift_00111100 : Fin 3 → ℚ := ![(16637039/16777216:ℚ), (1351937/2097152:ℚ), (58199/131072:ℚ)]

private def mixed_00111100 : ℚ := (466497/262144:ℚ)

private def form_00111100 : CornerBilinear := cornerBilinearOf 0 shift_00111100 mixed_00111100

private theorem check_00111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111100) (cross:=mixed_00111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111100) (ps:=profiles) box_00111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt23 pt21 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw131,pw141,pw41,pw41] (by decide +kernel) (gx:=gap5Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_00111101 : RayRectangle := box_0011110.half false true

private def pw142 := cornerPower qLo qHi (372717/16777216:ℚ) (23961665371,23961665375) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (1724435/16777216:ℚ) (271607176488,271607176497) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (15052781/16777216:ℚ) (8420604488943,8420604488955) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (17149933/16777216:ℚ) (10354390865379,10354390865385) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw52,pw17,![pw142,pw143,pw144,pw145]⟩

private def shift_00111101 : Fin 3 → ℚ := ![(8008249/8388608:ℚ), (182849/524288:ℚ), (73875/262144:ℚ)]

private def mixed_00111101 : ℚ := (126313/262144:ℚ)

private def form_00111101 : CornerBilinear := cornerBilinearOf 0 shift_00111101 mixed_00111101

private theorem check_00111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111101) (cross:=mixed_00111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111101) (ps:=profiles) box_00111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt27 pt22 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw84,pw109,pw21,pw22] (by decide +kernel) (gx:=gap6Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_0011110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011110 :=
  adaptiveCornerCheck_split box_0011110 false check_00111100 check_00111101

private def box_0011111 : RayRectangle := box_001111.half true true

private def box_00111110 : RayRectangle := box_0011111.half false false

private def box_001111100 : RayRectangle := box_00111110.half true false

private def pw146 := cornerPower qLo qHi (1447391/33554432:ℚ) (68590854762,68590854768) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (4844065/33554432:ℚ) (465345728032,465345728044) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (32904671/33554432:ℚ) (9694824719007,9694824719012) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (30807519/33554432:ℚ) (8733910192085,8733910192096) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw17,pw83,![pw146,pw147,pw148,pw149]⟩

private def shift_001111100 : Fin 3 → ℚ := ![(16841245/16777216:ℚ), (751951/1048576:ℚ), (567695/1048576:ℚ)]

private def mixed_001111100 : ℚ := (309231/131072:ℚ)

private def form_001111100 : CornerBilinear := cornerBilinearOf 0 shift_001111100 mixed_001111100

private theorem check_001111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111100) (cross:=mixed_001111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111100) (ps:=profiles) box_001111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt25 pt27 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw84,pw109,pw100,pw21] (by decide +kernel) (gx:=gap5Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_001111101 : RayRectangle := box_00111110.half true true

private def box_0011111010 : RayRectangle := box_001111101.half true false

private def pw150 := cornerPower qLo qHi (1958129/33554432:ℚ) (110739141419,110739141425) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (7479055/33554432:ℚ) (926313364591,926313364609) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (34463985/33554432:ℚ) (10433026055765,10433026055771) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (27123953/33554432:ℚ) (7137635483978,7137635483997) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw15,pw129,![pw150,pw151,pw152,pw153]⟩

private def pw154 := cornerPower qLo qHi (381491/16777216:ℚ) (24861835885,24861835889) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (2239949/16777216:ℚ) (411130024243,411130024255) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (16634419/16777216:ℚ) (9865434288479,9865434288483) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (15061555/16777216:ℚ) (8428385162145,8428385162158) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw17,pw129,![pw154,pw155,pw156,pw157]⟩

private def pw158 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def pw159 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap9Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw159.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw159 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw160 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def shift_0011111010 : Fin 3 → ℚ := ![(1920997/2097152:ℚ), (609339/2097152:ℚ), (-452787/524288:ℚ)]

private def mixed_0011111010 : ℚ := (-146333/32768:ℚ)

private def form_0011111010 : CornerBilinear := cornerBilinearOf 0 shift_0011111010 mixed_0011111010

private theorem check_0011111010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011111010) (cross:=mixed_0011111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011111010) (ps:=profiles) box_0011111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt30 pt29 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw160,pw49,pw100,pw40] (by decide +kernel) (gx:=gap5Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_0011111011 : RayRectangle := box_001111101.half true true

private def pw161 := cornerPower qLo qHi (163729/16777216:ℚ) (6505541497,6505541500) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (1933423/16777216:ℚ) (325598398315,325598398325) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (16940945/16777216:ℚ) (10155117534935,10155117534939) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (14843793/16777216:ℚ) (8236062026024,8236062026038) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw17,pw52,![pw161,pw162,pw163,pw164]⟩

private def gap10Cap : ℚ := 4*(pw158.cert.values.hi)

private theorem gap10 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_uniform pw158 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw165 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def shift_0011111011 : Fin 3 → ℚ := ![(16056117/16777216:ℚ), (1048595/2097152:ℚ), (117677/262144:ℚ)]

private def mixed_0011111011 : ℚ := (73295/32768:ℚ)

private def form_0011111011 : CornerBilinear := cornerBilinearOf 0 shift_0011111011 mixed_0011111011

private theorem check_0011111011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011111011) (cross:=mixed_0011111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011111011) (ps:=profiles) box_0011111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt26 pt31 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw130,pw49,pw34,pw165] (by decide +kernel) (gx:=gap5Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_001111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111101 :=
  adaptiveCornerCheck_split box_001111101 true check_0011111010 check_0011111011

private theorem check_00111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111110 :=
  adaptiveCornerCheck_split box_00111110 true check_001111100 check_001111101

private def box_00111111 : RayRectangle := box_0011111.half false true

private def box_001111110 : RayRectangle := box_00111111.half true false

private def box_0011111100 : RayRectangle := box_001111110.half false false

private def pw166 := cornerPower qLo qHi (91691/2097152:ℚ) (70073756772,70073756777) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (301525/2097152:ℚ) (462355099644,462355099657) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (1926699/2097152:ℚ) (8742748029454,8742748029465) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (2057771/2097152:ℚ) (9704009551736,9704009551740) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw83,pw17,![pw166,pw167,pw168,pw169]⟩

private def pw170 := cornerPower qLo qHi (370593/16777216:ℚ) (23745599457,23745599461) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (1726559/16777216:ℚ) (272137601892,272137601902) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (16099233/16777216:ℚ) (9367115091074,9367115091081) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw83,pw83,![pw170,pw171,pw172,pw172]⟩

private def shift_0011111100 : Fin 3 → ℚ := ![(16150569/16777216:ℚ), (406613/1048576:ℚ), (96737/262144:ℚ)]

private def mixed_0011111100 : ℚ := (32121/32768:ℚ)

private def form_0011111100 : CornerBilinear := cornerBilinearOf 0 shift_0011111100 mixed_0011111100

private theorem check_0011111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011111100) (cross:=mixed_0011111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011111100) (ps:=profiles) box_0011111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt29 pt33 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw160,pw131,pw41,pw41] (by decide +kernel) (gx:=gap7Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_0011111101 : RayRectangle := box_001111110.half false true

private def pw173 := cornerPower qLo qHi (66557/16777216:ℚ) (1561964270,1561964273) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (982019/16777216:ℚ) (111269263409,111269263415) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (15795197/16777216:ℚ) (9088289370678,9088289370687) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (16843773/16777216:ℚ) (10062950064523,10062950064526) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw52,pw83,![pw173,pw174,pw175,pw176]⟩

private def shift_0011111101 : Fin 3 → ℚ := ![(8149005/8388608:ℚ), (277027/524288:ℚ), (13633/32768:ℚ)]

private def mixed_0011111101 : ℚ := (56775/32768:ℚ)

private def form_0011111101 : CornerBilinear := cornerBilinearOf 0 shift_0011111101 mixed_0011111101

private theorem check_0011111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011111101) (cross:=mixed_0011111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011111101) (ps:=profiles) box_0011111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt34 pt28 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw130,pw136,pw21,pw100] (by decide +kernel) (gx:=gap8Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private theorem check_001111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111110 :=
  adaptiveCornerCheck_split box_001111110 false check_0011111100 check_0011111101

private def box_001111111 : RayRectangle := box_00111111.half true true

private def box_0011111110 : RayRectangle := box_001111111.half false false

private def box_00111111100 : RayRectangle := box_0011111110.half true false

private def pw177 := cornerPower qLo qHi (407665/33554432:ℚ) (9206386027,9206386030) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (2738063/33554432:ℚ) (188397475711,188397475719) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (32913521/33554432:ℚ) (9698957846787,9698957846792) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (31864945/33554432:ℚ) (9213797066670,9213797066679) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw83,pw129,![pw177,pw178,pw179,pw180]⟩

private def shift_00111111100 : Fin 3 → ℚ := ![(16846931/16777216:ℚ), (1044147/1048576:ℚ), (541655/524288:ℚ)]

private def mixed_00111111100 : ℚ := (43861/4096:ℚ)

private def form_00111111100 : CornerBilinear := cornerBilinearOf 0 shift_00111111100 mixed_00111111100

private theorem check_00111111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111111100) (cross:=mixed_00111111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111111100) (ps:=profiles) box_00111111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt31 pt34 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw130,pw136,pw41,pw21] (by decide +kernel) (gx:=gap7Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_00111111101 : RayRectangle := box_0011111110.half true true

private def pw181 := cornerPower qLo qHi (7865/16777216:ℚ) (52920784,52920787) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (1056441/16777216:ℚ) (124927691361,124927691367) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (16769351/16777216:ℚ) (9992570864705,9992570864708) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (15720775/16777216:ℚ) (9020513027722,9020513027731) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw83,pw52,![pw181,pw182,pw183,pw184]⟩

private def shift_00111111101 : Fin 3 → ℚ := ![(8209149/8388608:ℚ), (176347/262144:ℚ), (56511/262144:ℚ)]

private def mixed_00111111101 : ℚ := (12129/32768:ℚ)

private def form_00111111101 : CornerBilinear := cornerBilinearOf 0 shift_00111111101 mixed_00111111101

private theorem check_00111111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111111101) (cross:=mixed_00111111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111111101) (ps:=profiles) box_00111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt32 pt36 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw159,pw136,pw100,pw21] (by decide +kernel) (gx:=gap7Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_0011111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111110 :=
  adaptiveCornerCheck_split box_0011111110 true check_00111111100 check_00111111101

private def box_0011111111 : RayRectangle := box_001111111.half false true

private def box_00111111110 : RayRectangle := box_0011111111.half true false

private def pw185 := cornerPower qLo qHi (20495/33554432:ℚ) (80494999,80495002) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (1069071/33554432:ℚ) (42434386585,42434386590) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (32485361/33554432:ℚ) (9499745035467,9499745035473) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (33533937/33554432:ℚ) (9990320800892,9990320800895) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw52,pw129,![pw185,pw186,pw187,pw188]⟩

private def shift_00111111110 : Fin 3 → ℚ := ![(2075389/2097152:ℚ), (100041/131072:ℚ), (370679/524288:ℚ)]

private def mixed_00111111110 : ℚ := (22489/4096:ℚ)

private def form_00111111110 : CornerBilinear := cornerBilinearOf 0 shift_00111111110 mixed_00111111110

private theorem check_00111111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111111110) (cross:=mixed_00111111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111111110) (ps:=profiles) box_00111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt36 pt35 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw159,pw84,pw41,pw100] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_00111111111 : RayRectangle := box_0011111111.half true true

private def box_001111111110 : RayRectangle := box_00111111111.half false false

private def pw189 := cornerPower qLo qHi (132001/33554432:ℚ) (1541315371,1541315374) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (1965151/33554432:ℚ) (111369220004,111369220010) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (32637857/33554432:ℚ) (9570522855905,9570522855910) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw129,pw129,![pw189,pw190,pw191,pw191]⟩

private def pw192 := cornerPower qLo qHi (170501/33554432:ℚ) (2312382269,2312382272) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (1219077/33554432:ℚ) (52251620430,52251620435) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (33383931/33554432:ℚ) (9919582669955,9919582669958) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (32335355/33554432:ℚ) (9430312255469,9430312255476) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw129,pw52,![pw192,pw193,pw194,pw195]⟩

private def shift_001111111110 : Fin 3 → ℚ := ![(2056493/2097152:ℚ), (369517/524288:ℚ), (342679/524288:ℚ)]

private def mixed_001111111110 : ℚ := (120893/16384:ℚ)

private def form_001111111110 : CornerBilinear := cornerBilinearOf 0 shift_001111111110 mixed_001111111110

private theorem check_001111111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111111110) (cross:=mixed_001111111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111111110) (ps:=profiles) box_001111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt37 pt39 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw159,pw160,pw41,pw41] (by decide +kernel) (gx:=gap9Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_001111111111 : RayRectangle := box_00111111111.half false true

private def box_0011111111110 : RayRectangle := box_001111111111.half true false

private def pw196 := cornerPower qLo qHi (6961/8388608:ℚ) (130828264,130828267) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (386255/8388608:ℚ) (76067143696,76067143702) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (8264497/8388608:ℚ) (9766518714515,9766518714519) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (8133425/8388608:ℚ) (9522159575888,9522159575894) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw129,pw158,![pw196,pw197,pw198,pw199]⟩

private def pw200 := cornerPower qLo qHi (74669/16777216:ℚ) (1874280463,1874280466) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (336813/16777216:ℚ) (20407694013,20407694016) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (16440403/16777216:ℚ) (9683682525591,9683682525596) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (16702547/16777216:ℚ) (9929551235286,9929551235289) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw52,pw158,![pw200,pw201,pw202,pw203]⟩

private def pw204 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def pw205 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap11Cap : ℚ := cornerBlendUpper qHi (-1/32:ℚ) (-1/64:ℚ) pw205.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw205 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0011111111110 : Fin 3 → ℚ := ![(16499035/16777216:ℚ), (80605/131072:ℚ), (133301/262144:ℚ)]

private def mixed_0011111111110 : ℚ := (-12343/4096:ℚ)

private def form_0011111111110 : CornerBilinear := cornerBilinearOf 0 shift_0011111111110 mixed_0011111111110

private theorem check_0011111111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011111111110) (cross:=mixed_0011111111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011111111110) (ps:=profiles) box_0011111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt41 pt38 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw159,pw130,pw41,pw41] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_0011111111111 : RayRectangle := box_001111111111.half true true

private def box_00111111111110 : RayRectangle := box_0011111111111.half false false

private def pw206 := cornerPower qLo qHi (20769/33554432:ℚ) (82207308,82207311) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (1069345/33554432:ℚ) (42451625642,42451625646) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (33009375/33554432:ℚ) (9743765230084,9743765230089) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw158,pw158,![pw206,pw207,pw208,pw208]⟩

private def pw209 := cornerPower qLo qHi (156879/33554432:ℚ) (2026487967,2026487970) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (681167/33554432:ℚ) (20770973179,20770973183) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (33397553/33554432:ℚ) (9925998718173,9925998718176) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (32873265/33554432:ℚ) (9680162734509,9680162734514) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw158,pw52,![pw209,pw210,pw211,pw212]⟩

private def gap12Cap : ℚ := 4*(pw204.cert.values.hi)

private theorem gap12 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((0:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_uniform pw204 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_00111111111110 : Fin 3 → ℚ := ![(16633959/16777216:ℚ), (137883/131072:ℚ), (188269/262144:ℚ)]

private def mixed_00111111111110 : ℚ := (62235/4096:ℚ)

private def form_00111111111110 : CornerBilinear := cornerBilinearOf 0 shift_00111111111110 mixed_00111111111110

private theorem check_00111111111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111111111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111111111110) (cross:=mixed_00111111111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111111111110) (ps:=profiles) box_00111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt40 pt43 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw159,pw130,pw41,pw41] (by decide +kernel) (gx:=gap11Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_00111111111111 : RayRectangle := box_0011111111111.half false true

private def box_001111111111110 : RayRectangle := box_00111111111111.half true false

private def pw213 := cornerPower qLo qHi (74537/33554432:ℚ) (623010543,623010546) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (860969/33554432:ℚ) (30109343395,30109343399) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (33217751/33554432:ℚ) (9841434200805,9841434200809) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (32955607/33554432:ℚ) (9718621750229,9718621750234) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw158,pw204,![pw213,pw214,pw215,pw216]⟩

private def pw217 := cornerPower qLo qHi (245243/33554432:ℚ) (4114122025,4114122028) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (507387/33554432:ℚ) (13023194689,13023194692) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (33047045/33554432:ℚ) (9761395096924,9761395096929) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (33309189/33554432:ℚ) (9884405972364,9884405972368) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw52,pw204,![pw217,pw218,pw219,pw220]⟩

private def pw221 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def pw222 := cornerPower (2-qHi) (2-qLo) (128:ℚ) (74915409236218,74915409240096) (by decide +kernel)

private def gap13Cap : ℚ := cornerBlendUpper qHi (-1/64:ℚ) (-1/128:ℚ) pw222.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((-1/128:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw222 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001111111111110 : Fin 3 → ℚ := ![(4109017/4194304:ℚ), (49301/262144:ℚ), (35167/131072:ℚ)]

private def mixed_001111111111110 : ℚ := (-42137/2048:ℚ)

private def form_001111111111110 : CornerBilinear := cornerBilinearOf 0 shift_001111111111110 mixed_001111111111110

private theorem check_001111111111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111111111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111111111110) (cross:=mixed_001111111111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111111111110) (ps:=profiles) box_001111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt45 pt42 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw159,pw130,pw41,pw41] (by decide +kernel) (gx:=gap12Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_001111111111111 : RayRectangle := box_00111111111111.half true true

private def box_0011111111111110 : RayRectangle := box_001111111111111.half false false

private def pw223 := cornerPower qLo qHi (149579/33554432:ℚ) (1879076750,1879076753) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (673867/33554432:ℚ) (20419267295,20419267299) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (33142709/33554432:ℚ) (9806219466325,9806219466329) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw204,pw204,![pw223,pw224,pw225,pw225]⟩

private def pw226 := cornerPower qLo qHi (246329/33554432:ℚ) (4143034891,4143034895) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (508473/33554432:ℚ) (13067402471,13067402474) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (33308103/33554432:ℚ) (9883895195531,9883895195535) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (33045959/33554432:ℚ) (9760886675431,9760886675436) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw204,pw52,![pw226,pw227,pw228,pw229]⟩

private def gap14Cap : ℚ := 4*(pw221.cert.values.hi)

private theorem gap14 : MomentBlendGap criticalQ ((-1/128:ℚ):ℝ) ((0:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_uniform pw221 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0011111111111110 : Fin 3 → ℚ := ![(16441437/16777216:ℚ), (20811/65536:ℚ), (9957/65536:ℚ)]

private def mixed_0011111111111110 : ℚ := (-1801/128:ℚ)

private def form_0011111111111110 : CornerBilinear := cornerBilinearOf 0 shift_0011111111111110 mixed_0011111111111110

private theorem check_0011111111111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111111111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011111111111110) (cross:=mixed_0011111111111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011111111111110) (ps:=profiles) box_0011111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt44 pt47 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw159,pw159,pw41,pw41] (by decide +kernel) (gx:=gap13Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_0011111111111111 : RayRectangle := box_001111111111111.half false true

private def pw230 := cornerPower qLo qHi (45047/4194304:ℚ) (7572134099,7572134102) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (4149257/4194304:ℚ) (9830309886637,9830309886641) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw52,pw52,![pw230,pw230,pw231,pw231]⟩

private def shift_0011111111111111 : Fin 3 → ℚ := ![(2052105/2097152:ℚ), (17025/131072:ℚ), (15939/131072:ℚ)]

private def mixed_0011111111111111 : ℚ := (-18383/1024:ℚ)

private def form_0011111111111111 : CornerBilinear := cornerBilinearOf 0 shift_0011111111111111 mixed_0011111111111111

private theorem check_0011111111111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111111111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011111111111111) (cross:=mixed_0011111111111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011111111111111) (ps:=profiles) box_0011111111111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt48 pt46 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw159,pw159,pw41,pw41] (by decide +kernel) (gx:=gap14Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_001111111111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111111111111 :=
  adaptiveCornerCheck_split box_001111111111111 false check_0011111111111110 check_0011111111111111

private theorem check_00111111111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111111111111 :=
  adaptiveCornerCheck_split box_00111111111111 true check_001111111111110 check_001111111111111

private theorem check_0011111111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111111111 :=
  adaptiveCornerCheck_split box_0011111111111 false check_00111111111110 check_00111111111111

private theorem check_001111111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111111111 :=
  adaptiveCornerCheck_split box_001111111111 true check_0011111111110 check_0011111111111

private theorem check_00111111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111111111 :=
  adaptiveCornerCheck_split box_00111111111 false check_001111111110 check_001111111111

private theorem check_0011111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111111 :=
  adaptiveCornerCheck_split box_0011111111 true check_00111111110 check_00111111111

private theorem check_001111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111111 :=
  adaptiveCornerCheck_split box_001111111 false check_0011111110 check_0011111111

private theorem check_00111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111111 :=
  adaptiveCornerCheck_split box_00111111 true check_001111110 check_001111111

private theorem check_0011111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111 :=
  adaptiveCornerCheck_split box_0011111 false check_00111110 check_00111111

private theorem check_001111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111 :=
  adaptiveCornerCheck_split box_001111 true check_0011110 check_0011111

private theorem check_00111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111 :=
  adaptiveCornerCheck_split box_00111 false check_001110 check_001111

private theorem check_0011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011 :=
  adaptiveCornerCheck_split box_0011 true check_00110 check_00111

private theorem check_001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_split box_001 false check_0010 check_0011

private theorem check_00 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 true check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half true false

private def pw232 := cornerPower qLo qHi (87871/16777216:ℚ) (2426049861,2426049864) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (33466561/16777216:ℚ) (29875576322498,29875576322721) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw232,pw232,pw232,pw233]⟩

private def pw234 := cornerPower qLo qHi (9606153/33554432:ℚ) (1377360893328,1377360893350) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (7171063/33554432:ℚ) (866585584183,866585584201) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (57502711/33554432:ℚ) (23484625382640,23484625382778) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw234,pw235,pw235,pw236]⟩

private def gap15Cap : ℚ := 4*(pw7.cert.values.hi)

private theorem gap15 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_uniform pw7 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw237 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def pw238 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def shift_010 : Fin 3 → ℚ := ![(3800075/4194304:ℚ), (-10663/262144:ℚ), (303649/2097152:ℚ)]

private def mixed_010 : ℚ := (-2256399/8388608:ℚ)

private def form_010 : CornerBilinear := cornerBilinearOf 0 shift_010 mixed_010

private theorem check_010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010) (cross:=mixed_010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010) (ps:=profiles) box_010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt11 pt50 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw85,pw237,pw95,pw238] (by decide +kernel) (gx:=gap15Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def pw239 := cornerPower qLo qHi (80821/8388608:ℚ) (6374600918,6374600921) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (4113483/8388608:ℚ) (3232105279723,3232105279751) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (12502091/8388608:ℚ) (18821859145284,18821859145367) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw239,pw239,pw240,pw241]⟩

private def pw242 := cornerPower qLo qHi (5442123/33554432:ℚ) (559640177229,559640177243) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (2946485/33554432:ℚ) (211628059374,211628059382) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (19723701/33554432:ℚ) (4307762045119,4307762045147) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (44889525/33554432:ℚ) (15861034976240,15861034976292) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw242,pw243,pw244,pw245]⟩

private def gap16Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap16 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw246 := cornerPower (2-qHi) (2-qLo) (2/3:ℚ) (8451144436543,8451144436583) (by decide +kernel)

private def shift_01100 : Fin 3 → ℚ := ![(3920823/4194304:ℚ), (-539215/4194304:ℚ), (424397/2097152:ℚ)]

private def mixed_01100 : ℚ := (-1773329/2097152:ℚ)

private def form_01100 : CornerBilinear := cornerBilinearOf 0 shift_01100 mixed_01100

private theorem check_01100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100) (cross:=mixed_01100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100) (ps:=profiles) box_01100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt22 pt52 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw131,pw141,pw35,pw246] (by decide +kernel) (gx:=gap16Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_01101 : RayRectangle := box_0110.half true true

private def box_011010 : RayRectangle := box_01101.half false false

private def box_0110100 : RayRectangle := box_011010.half true false

private def pw247 := cornerPower qLo qHi (173557/16777216:ℚ) (7135250007,7135250010) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (12409355/16777216:ℚ) (6200352380838,6200352380861) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (20797963/16777216:ℚ) (14056540110767,14056540110802) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw247,pw247,pw248,pw249]⟩

private def pw250 := cornerPower qLo qHi (785429/8388608:ℚ) (234279650324,234279650333) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (263147/8388608:ℚ) (41402101784,41402101788) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (6554603/8388608:ℚ) (6763656726061,6763656726082) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (9700331/8388608:ℚ) (12589423109082,12589423109104) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw15,pw17,![pw250,pw251,pw252,pw253]⟩

private def gap17Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap17 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0110100 : Fin 3 → ℚ := ![(8008249/8388608:ℚ), (-61331/262144:ℚ), (73875/262144:ℚ)]

private def mixed_0110100 : ℚ := (-644225/262144:ℚ)

private def form_0110100 : CornerBilinear := cornerBilinearOf 0 shift_0110100 mixed_0110100

private theorem check_0110100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110100) (cross:=mixed_0110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110100) (ps:=profiles) box_0110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt28 pt54 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw160,pw131,pw165,pw51] (by decide +kernel) (gx:=gap17Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_0110101 : RayRectangle := box_011010.half true true

private def box_01101010 : RayRectangle := box_0110101.half false false

private def box_011010100 : RayRectangle := box_01101010.half true false

private def pw254 := cornerPower qLo qHi (177475/16777216:ℚ) (7392230252,7392230255) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (14502589/16777216:ℚ) (7938026008974,7938026008989) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (18696893/16777216:ℚ) (11873308913224,11873308913241) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw17,pw17,![pw254,pw254,pw255,pw256]⟩

private def pw257 := cornerPower qLo qHi (925267/16777216:ℚ) (101251033987,101251033994) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (123309/16777216:ℚ) (4150741599,4150741602) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (14803373/16777216:ℚ) (8200544405324,8200544405338) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (17949101/16777216:ℚ) (11129497262851,11129497262862) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw17,pw83,![pw257,pw258,pw259,pw260]⟩

private def gap18Cap : ℚ := 4*(pw83.cert.values.hi)

private theorem gap18 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_uniform pw83 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_011010100 : Fin 3 → ℚ := ![(8149005/8388608:ℚ), (-24055/65536:ℚ), (13633/32768:ℚ)]

private def mixed_011010100 : ℚ := (-13801/2048:ℚ)

private def form_011010100 : CornerBilinear := cornerBilinearOf 0 shift_011010100 mixed_011010100

private theorem check_011010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010100) (cross:=mixed_011010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010100) (ps:=profiles) box_011010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt35 pt56 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw130,pw84,pw21,pw137] (by decide +kernel) (gx:=gap18Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_011010101 : RayRectangle := box_01101010.half true true

private def box_0110101010 : RayRectangle := box_011010101.half false false

private def box_01101010100 : RayRectangle := box_0110101010.half true false

private def pw261 := cornerPower qLo qHi (178979/16777216:ℚ) (7491765978,7491765982) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (15549661/16777216:ℚ) (8865390480566,8865390480577) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (17646813/16777216:ℚ) (10833884504335,10833884504344) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw83,pw83,![pw261,pw261,pw262,pw263]⟩

private def pw264 := cornerPower qLo qHi (1049403/33554432:ℚ) (41203717294,41203717298) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (827/33554432:ℚ) (496711,496714) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (31456453/33554432:ℚ) (9027290694031,9027290694040) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (34602181/33554432:ℚ) (10499410760631,10499410760637) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw83,pw129,![pw264,pw265,pw266,pw267]⟩

private def gap19Cap : ℚ := 4*(pw129.cert.values.hi)

private theorem gap19 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_uniform pw129 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01101010100 : Fin 3 → ℚ := ![(2075389/2097152:ℚ), (-64771/131072:ℚ), (370679/524288:ℚ)]

private def mixed_01101010100 : ℚ := (-134459/8192:ℚ)

private def form_01101010100 : CornerBilinear := cornerBilinearOf 0 shift_01101010100 mixed_01101010100

private theorem check_01101010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101010100) (cross:=mixed_01101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101010100) (ps:=profiles) box_01101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt38 pt58 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw130,pw130,pw21,pw34] (by decide +kernel) (gx:=gap19Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_01101010101 : RayRectangle := box_0110101010.half true true

private def box_011010101010 : RayRectangle := box_01101010101.half false false

private def box_0110101010100 : RayRectangle := box_011010101010.half true false

private def pw268 := cornerPower qLo qHi (44905/4194304:ℚ) (7534336954,7534336958) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (4018327/4194304:ℚ) (9343218619233,9343218619240) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (4280471/4194304:ℚ) (10327562719677,10327562719682) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw129,pw129,![pw268,pw268,pw269,pw270]⟩

private def pw271 := cornerPower qLo qHi (81283/4194304:ℚ) (19297357276,19297357280) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (15747/4194304:ℚ) (1431309522,1431309525) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (4047485/4194304:ℚ) (9450901774361,9450901774368) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (4244093/4194304:ℚ) (10188797075918,10188797075923) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw129,pw158,![pw271,pw272,pw273,pw274]⟩

private def gap20Cap : ℚ := 4*(pw158.cert.values.hi)

private theorem gap20 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_uniform pw158 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0110101010100 : Fin 3 → ℚ := ![(16499035/16777216:ℚ), (-138819/524288:ℚ), (133301/262144:ℚ)]

private def mixed_0110101010100 : ℚ := (-162181/8192:ℚ)

private def form_0110101010100 : CornerBilinear := cornerBilinearOf 0 shift_0110101010100 mixed_0110101010100

private theorem check_0110101010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101010100) (cross:=mixed_0110101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101010100) (ps:=profiles) box_0110101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt42 pt60 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw159,pw130,pw41,pw100] (by decide +kernel) (gx:=gap20Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_0110101010101 : RayRectangle := box_011010101010.half true true

private def box_01101010101010 : RayRectangle := box_0110101010101.half false false

private def pw275 := cornerPower qLo qHi (179913/16777216:ℚ) (7553825708,7553825711) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (16335159/16777216:ℚ) (9585613966944,9585613966949) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (16859447/16777216:ℚ) (10077795841835,10077795841839) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw158,pw158,![pw275,pw275,pw276,pw277]⟩

private def pw278 := cornerPower qLo qHi (650761/33554432:ℚ) (19320739218,19320739222) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (126473/33554432:ℚ) (1440269804,1440269807) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (32903671/33554432:ℚ) (9694357739803,9694357739808) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (33427959/33554432:ℚ) (9940325658922,9940325658926) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw158,pw52,![pw278,pw279,pw280,pw281]⟩

private def gap21Cap : ℚ := 4*(pw204.cert.values.hi)

private theorem gap21 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_uniform pw204 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01101010101010 : Fin 3 → ℚ := ![(2052105/2097152:ℚ), (-28241/262144:ℚ), (25553/131072:ℚ)]

private def mixed_01101010101010 : ℚ := (-79897/4096:ℚ)

private def form_01101010101010 : CornerBilinear := cornerBilinearOf 0 shift_01101010101010 mixed_01101010101010

private theorem check_01101010101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01101010101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101010101010) (cross:=mixed_01101010101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101010101010) (ps:=profiles) box_01101010101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt49 pt62 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw159,pw159,pw41,pw100] (by decide +kernel) (gx:=gap21Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_01101010101011 : RayRectangle := box_0110101010101.half false true

private def pw282 := cornerPower qLo qHi (131201/4194304:ℚ) (41216475563,41216475567) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (129/4194304:ℚ) (705565,705568) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (4063103/4194304:ℚ) (9508767581712,9508767581718) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (4194175/4194304:ℚ) (9999512533369,9999512533372) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw129,pw52,![pw282,pw283,pw284,pw285]⟩

private def gap22Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (1/32:ℚ) pw205.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw205 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01101010101011 : Fin 3 → ℚ := ![(8262651/8388608:ℚ), (-136703/262144:ℚ), (39809/131072:ℚ)]

private def mixed_01101010101011 : ℚ := (-108409/4096:ℚ)

private def form_01101010101011 : CornerBilinear := cornerBilinearOf 0 shift_01101010101011 mixed_01101010101011

private theorem check_01101010101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01101010101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101010101011) (cross:=mixed_01101010101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101010101011) (ps:=profiles) box_01101010101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt62 pt63 pt61 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw130,pw159,pw41,pw100] (by decide +kernel) (gx:=gap22Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_0110101010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110101010101 :=
  adaptiveCornerCheck_split box_0110101010101 false check_01101010101010 check_01101010101011

private theorem check_011010101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011010101010 :=
  adaptiveCornerCheck_split box_011010101010 true check_0110101010100 check_0110101010101

private def box_011010101011 : RayRectangle := box_01101010101.half false true

private def pw286 := cornerPower qLo qHi (1853855/33554432:ℚ) (101539183644,101539183650) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (243297/33554432:ℚ) (4062500341,4062500344) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (31700577/33554432:ℚ) (9138581878048,9138581878056) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (33797729/33554432:ℚ) (10115166184637,10115166184640) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw83,pw52,![pw286,pw287,pw288,pw289]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw159.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw159 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011010101011 : Fin 3 → ℚ := ![(16531855/16777216:ℚ), (-279959/524288:ℚ), (-12999/131072:ℚ)]

private def mixed_011010101011 : ℚ := (-28521/4096:ℚ)

private def form_011010101011 : CornerBilinear := cornerBilinearOf 0 shift_011010101011 mixed_011010101011

private theorem check_011010101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011010101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010101011) (cross:=mixed_011010101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010101011) (ps:=profiles) box_011010101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt60 pt64 pt59 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw130,pw159,pw21,pw100] (by decide +kernel) (gx:=gap23Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_01101010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01101010101 :=
  adaptiveCornerCheck_split box_01101010101 false check_011010101010 check_011010101011

private theorem check_0110101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110101010 :=
  adaptiveCornerCheck_split box_0110101010 true check_01101010100 check_01101010101

private def box_0110101011 : RayRectangle := box_011010101.half false true

private def pw290 := cornerPower qLo qHi (3154637/33554432:ℚ) (235808640028,235808640037) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (1039667/33554432:ℚ) (40599473700,40599473704) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (30399795/33554432:ℚ) (8551415681910,8551415681922) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (34594099/33554432:ℚ) (10495524162655,10495524162662) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw17,pw52,![pw290,pw291,pw292,pw293]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw130.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw130 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110101011 : Fin 3 → ℚ := ![(16224143/16777216:ℚ), (-126103/524288:ℚ), (-639115/1048576:ℚ)]

private def mixed_0110101011 : ℚ := (95897/32768:ℚ)

private def form_0110101011 : CornerBilinear := cornerBilinearOf 0 shift_0110101011 mixed_0110101011

private theorem check_0110101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101011) (cross:=mixed_0110101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101011) (ps:=profiles) box_0110101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt58 pt65 pt57 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw84,pw159,pw21,pw22] (by decide +kernel) (gx:=gap24Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_011010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011010101 :=
  adaptiveCornerCheck_split box_011010101 false check_0110101010 check_0110101011

private theorem check_01101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01101010 :=
  adaptiveCornerCheck_split box_01101010 true check_011010100 check_011010101

private def box_01101011 : RayRectangle := box_0110101.half false true

private def pw294 := cornerPower qLo qHi (2746481/16777216:ℚ) (567949009629,567949009643) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (1447823/16777216:ℚ) (205869915701,205869915709) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (14030735/16777216:ℚ) (7532590279149,7532590279166) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (18225039/16777216:ℚ) (11401897593356,11401897593369) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw15,pw52,![pw294,pw295,pw296,pw297]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw84.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw84 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01101011 : Fin 3 → ℚ := ![(1995113/2097152:ℚ), (-241173/2097152:ℚ), (-281/512:ℚ)]

private def mixed_01101011 : ℚ := (448441/262144:ℚ)

private def form_01101011 : CornerBilinear := cornerBilinearOf 0 shift_01101011 mixed_01101011

private theorem check_01101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101011) (cross:=mixed_01101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101011) (ps:=profiles) box_01101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt56 pt66 pt55 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw131,pw160,pw165,pw116] (by decide +kernel) (gx:=gap25Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_0110101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110101 :=
  adaptiveCornerCheck_split box_0110101 false check_01101010 check_01101011

private theorem check_011010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011010 :=
  adaptiveCornerCheck_split box_011010 true check_0110100 check_0110101

private def box_011011 : RayRectangle := box_01101.half false true

private def pw298 := cornerPower qLo qHi (1231931/4194304:ℚ) (1434443417639,1434443417661) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (865221/4194304:ℚ) (819324865260,819324865277) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (2962373/4194304:ℚ) (5762868416484,5762868416509) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (5059525/4194304:ℚ) (13461546154654,13461546154684) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw7,pw52,![pw298,pw299,pw300,pw301]⟩

private def gap26Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw49.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw49 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw302 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def pw303 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def shift_011011 : Fin 3 → ℚ := ![(3911685/4194304:ℚ), (-84091/2097152:ℚ), (-1684067/4194304:ℚ)]

private def mixed_011011 : ℚ := (732523/1048576:ℚ)

private def form_011011 : CornerBilinear := cornerBilinearOf 0 shift_011011 mixed_011011

private theorem check_011011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011011) (cross:=mixed_011011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011011) (ps:=profiles) box_011011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt54 pt67 pt53 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw302,pw114,pw35,pw303] (by decide +kernel) (gx:=gap26Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private theorem check_01101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01101 :=
  adaptiveCornerCheck_split box_01101 false check_011010 check_011011

private theorem check_0110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def pw304 := cornerPower qLo qHi (4535179/8388608:ℚ) (3772799277645,3772799277672) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (3853429/8388608:ℚ) (2914286502195,2914286502222) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (12242037/8388608:ℚ) (18205115858317,18205115858393) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw0,pw52,![pw304,pw305,pw305,pw306]⟩

private def gap27Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw16.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap28Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap28 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw307 := cornerPower (2-qHi) (2-qLo) (32/55:ℚ) (7986893704408,7986893704457) (by decide +kernel)

private def shift_0111 : Fin 3 → ℚ := ![(3801759/4194304:ℚ), (25835/2097152:ℚ), (-2141157/8388608:ℚ)]

private def mixed_0111 : ℚ := (997601/4194304:ℚ)

private def form_0111 : CornerBilinear := cornerBilinearOf 0 shift_0111 mixed_0111

private theorem check_0111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111) (cross:=mixed_0111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111) (ps:=profiles) box_0111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt52 pt68 pt51 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw69,pw75,pw33,pw307] (by decide +kernel) (gx:=gap27Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private theorem check_011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 true check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half true true

private def box_10 : RayRectangle := box_1.half false false

private def box_100 : RayRectangle := box_10.half true false

private def box_1000 : RayRectangle := box_100.half false false

private def pw308 := cornerPower qLo qHi (3598183/33554432:ℚ) (290478993218,290478993228) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (13179033/33554432:ℚ) (2273615707957,2273615707983) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (53929831/33554432:ℚ) (21214253445955,21214253446066) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw308,pw309,pw310,pw308]⟩

private def pw311 := cornerPower qLo qHi (909007/33554432:ℚ) (32815138817,32815138821) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (49422641/33554432:ℚ) (18473651420478,18473651420557) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (15868209/33554432:ℚ) (3051654467536,3051654467563) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw311,pw311,pw312,pw313]⟩

private def pw314 := cornerPower (2-qHi) (2-qLo) (8/13:ℚ) (8175003486338,8175003486383) (by decide +kernel)

private def shift_1000 : Fin 3 → ℚ := ![(14919939/16777216:ℚ), (38067/131072:ℚ), (603711/1048576:ℚ)]

private def mixed_1000 : ℚ := (722565/2097152:ℚ)

private def form_1000 : CornerBilinear := cornerBilinearOf 0 shift_1000 mixed_1000

private theorem check_1000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1000) (cross:=mixed_1000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1000) (ps:=profiles) box_1000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt70 pt18 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw302,pw33,pw314,pw237] (by decide +kernel) (gx:=gap0Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_1001 : RayRectangle := box_100.half false true

private def box_10010 : RayRectangle := box_1001.half true false

private def box_100100 : RayRectangle := box_10010.half false false

private def pw315 := cornerPower qLo qHi (589003/16777216:ℚ) (49489123233,49489123237) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (3605301/16777216:ℚ) (874170868494,874170868511) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (21560523/16777216:ℚ) (14882121872809,14882121872852) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (8977611/16777216:ℚ) (3711837799084,3711837799112) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw315,pw316,pw317,pw318]⟩

private def pw319 := cornerPower qLo qHi (197481/8388608:ℚ) (26267587743,26267587747) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (10288279/8388608:ℚ) (13820107318652,13820107318685) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (6093975/8388608:ℚ) (6025932626827,6025932626850) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw319,pw319,pw320,pw321]⟩

private def shift_100100 : Fin 3 → ℚ := ![(15434203/16777216:ℚ), (368819/1048576:ℚ), (2779463/4194304:ℚ)]

private def mixed_100100 : ℚ := (375549/524288:ℚ)

private def form_100100 : CornerBilinear := cornerBilinearOf 0 shift_100100 mixed_100100

private theorem check_100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100100) (cross:=mixed_100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100100) (ps:=profiles) box_100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt72 pt26 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw84,pw85,pw94,pw19] (by decide +kernel) (gx:=gap3Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_100101 : RayRectangle := box_10010.half false true

private def box_1001010 : RayRectangle := box_100101.half true false

private def box_10010100 : RayRectangle := box_1001010.half false false

private def pw322 := cornerPower qLo qHi (196091/33554432:ℚ) (2886127823,2886127826) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (3998213/33554432:ℚ) (343303760741,343303760752) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (37944827/33554432:ℚ) (12151817932137,12151817932155) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (25361915/33554432:ℚ) (6416814994583,6416814994605) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw15,pw17,![pw322,pw323,pw324,pw325]⟩

private def pw326 := cornerPower qLo qHi (363751/16777216:ℚ) (23054516101,23054516105) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (18510617/16777216:ℚ) (11686365962106,11686365962122) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (14316313/16777216:ℚ) (7777033617139,7777033617155) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw17,pw17,![pw326,pw326,pw327,pw328]⟩

private def shift_10010100 : Fin 3 → ℚ := ![(16056117/16777216:ℚ), (1048595/2097152:ℚ), (291789/524288:ℚ)]

private def mixed_10010100 : ℚ := (31241/65536:ℚ)

private def form_10010100 : CornerBilinear := cornerBilinearOf 0 shift_10010100 mixed_10010100

private theorem check_10010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010100) (cross:=mixed_10010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010100) (ps:=profiles) box_10010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt74 pt32 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw130,pw114,pw70,pw165] (by decide +kernel) (gx:=gap5Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_10010101 : RayRectangle := box_1001010.half false true

private def box_100101010 : RayRectangle := box_10010101.half true false

private def box_1001010100 : RayRectangle := box_100101010.half false false

private def pw329 := cornerPower qLo qHi (47357/33554432:ℚ) (303582851,303582854) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (2144509/33554432:ℚ) (127904519585,127904519592) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (35604227/33554432:ℚ) (10985388761952,10985388761962) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (29312771/33554432:ℚ) (8071862771586,8071862771600) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw17,pw83,![pw329,pw330,pw331,pw332]⟩

private def pw333 := cornerPower qLo qHi (695641/33554432:ℚ) (21474845221,21474845225) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (34955943/33554432:ℚ) (10670052986105,10670052986112) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (30761639/33554432:ℚ) (8713303648650,8713303648661) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw83,pw83,![pw333,pw333,pw334,pw335]⟩

private def shift_1001010100 : Fin 3 → ℚ := ![(8209149/8388608:ℚ), (176347/262144:ℚ), (63569/1048576:ℚ)]

private def mixed_1001010100 : ℚ := (-38137/8192:ℚ)

private def form_1001010100 : CornerBilinear := cornerBilinearOf 0 shift_1001010100 mixed_1001010100

private theorem check_1001010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010100) (cross:=mixed_1001010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010100) (ps:=profiles) box_1001010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt76 pt37 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw159,pw84,pw34,pw40] (by decide +kernel) (gx:=gap7Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_1001010101 : RayRectangle := box_100101010.half false true

private def box_10010101010 : RayRectangle := box_1001010101.half true false

private def box_100101010100 : RayRectangle := box_10010101010.half false false

private def box_1001010101000 : RayRectangle := box_100101010100.half true false

private def pw336 := cornerPower qLo qHi (55743/16777216:ℚ) (1179298085,1179298088) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (842175/16777216:ℚ) (87222876607,87222876613) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (16983617/16777216:ℚ) (10195689779683,10195689779688) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (15672897/16777216:ℚ) (8977009438380,8977009438390) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw83,pw158,![pw336,pw337,pw338,pw339]⟩

private def pw340 := cornerPower qLo qHi (443093/33554432:ℚ) (10506336143,10506336147) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (967381/33554432:ℚ) (36217319002,36217319006) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (33635627/33554432:ℚ) (10038380050760,10038380050763) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (32062763/33554432:ℚ) (9304620400325,9304620400332) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw129,pw158,![pw340,pw341,pw342,pw343]⟩

private def shift_1001010101000 : Fin 3 → ℚ := ![(2056493/2097152:ℚ), (369517/524288:ℚ), (-46821/65536:ℚ)]

private def mixed_1001010101000 : ℚ := (-44209/2048:ℚ)

private def form_1001010101000 : CornerBilinear := cornerBilinearOf 0 shift_1001010101000 mixed_1001010101000

private theorem check_1001010101000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101000) (cross:=mixed_1001010101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101000) (ps:=profiles) box_1001010101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt78 pt40 pt79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw159,pw160,pw100,pw21] (by decide +kernel) (gx:=gap9Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_1001010101001 : RayRectangle := box_100101010100.half true true

private def pw344 := cornerPower qLo qHi (262727/33554432:ℚ) (4588601731,4588601734) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (1311303/33554432:ℚ) (58654125540,58654125545) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (34340281/33554432:ℚ) (10373734733620,10373734733626) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (31194553/33554432:ℚ) (8908456319336,8908456319346) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw83,pw129,![pw344,pw345,pw346,pw347]⟩

private def pw348 := cornerPower qLo qHi (5309/262144:ℚ) (20692973395,20692973399) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (265027/262144:ℚ) (10174870410471,10174870410475) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (248643/262144:ℚ) (9196094398424,9196094398432) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw129,pw129,![pw348,pw348,pw349,pw350]⟩

private def shift_1001010101001 : Fin 3 → ℚ := ![(16324193/16777216:ℚ), (277899/524288:ℚ), (-59533/262144:ℚ)]

private def mixed_1001010101001 : ℚ := (-42609/4096:ℚ)

private def form_1001010101001 : CornerBilinear := cornerBilinearOf 0 shift_1001010101001 mixed_1001010101001

private theorem check_1001010101001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101001) (cross:=mixed_1001010101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101001) (ps:=profiles) box_1001010101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt78 pt80 pt79 pt81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw159,pw130,pw100,pw21] (by decide +kernel) (gx:=gap9Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private theorem check_100101010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010100 :=
  adaptiveCornerCheck_split box_100101010100 true check_1001010101000 check_1001010101001

private def box_100101010101 : RayRectangle := box_10010101010.half false true

private def box_1001010101010 : RayRectangle := box_100101010101.half true false

private def box_10010101010100 : RayRectangle := box_1001010101010.half false false

private def box_100101010101000 : RayRectangle := box_10010101010100.half true false

private def pw351 := cornerPower qLo qHi (21277/2097152:ℚ) (6918776969,6918776973) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (70429/2097152:ℚ) (46127299106,46127299111) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (2092259/2097152:ℚ) (9963045465513,9963045465516) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (2010339/2097152:ℚ) (9351884189754,9351884189761) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw129,pw204,![pw351,pw352,pw353,pw354]⟩

private def pw355 := cornerPower qLo qHi (51351/4194304:ℚ) (9319138559,9319138562) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (84119/4194304:ℚ) (20375340097,20375340101) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (4175721/4194304:ℚ) (9929868775237,9929868775240) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (4077417/4194304:ℚ) (9561916379957,9561916379962) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw158,pw204,![pw355,pw356,pw357,pw358]⟩

private def gap29Cap : ℚ := 4*(pw221.cert.values.hi)

private theorem gap29 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_uniform pw221 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_100101010101000 : Fin 3 → ℚ := ![(16633959/16777216:ℚ), (137883/131072:ℚ), (-206855/131072:ℚ)]

private def mixed_100101010101000 : ℚ := (-41999/1024:ℚ)

private def form_100101010101000 : CornerBilinear := cornerBilinearOf 0 shift_100101010101000 mixed_100101010101000

private theorem check_100101010101000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010101000) (cross:=mixed_100101010101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010101000) (ps:=profiles) box_100101010101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt82 pt44 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw159,pw130,pw41,pw41] (by decide +kernel) (gx:=gap11Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private def box_100101010101001 : RayRectangle := box_10010101010100.half true true

private def pw359 := cornerPower qLo qHi (325401/16777216:ℚ) (19322668577,19322668581) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (16713959/16777216:ℚ) (9940306335082,9940306335085) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (16189671/16777216:ℚ) (9450652890251,9450652890257) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw158,pw158,![pw359,pw359,pw360,pw361]⟩

private def gap30Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (1/64:ℚ) pw222.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw222 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101010101001 : Fin 3 → ℚ := ![(16673359/16777216:ℚ), (329101/262144:ℚ), (-246255/131072:ℚ)]

private def mixed_100101010101001 : ℚ := (-137333/2048:ℚ)

private def form_100101010101001 : CornerBilinear := cornerBilinearOf 0 shift_100101010101001 mixed_100101010101001

private theorem check_100101010101001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010101001) (cross:=mixed_100101010101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010101001) (ps:=profiles) box_100101010101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt82 pt79 pt83 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw159,pw130,pw100,pw41] (by decide +kernel) (gx:=gap11Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private theorem check_10010101010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010100 :=
  adaptiveCornerCheck_split box_10010101010100 true check_100101010101000 check_100101010101001

private def box_10010101010101 : RayRectangle := box_1001010101010.half false true

private def box_100101010101010 : RayRectangle := box_10010101010101.half true false

private def box_1001010101010100 : RayRectangle := box_100101010101010.half false false

private def box_10010101010101000 : RayRectangle := box_1001010101010100.half true false

private def pw362 := cornerPower qLo qHi (283675/33554432:ℚ) (5181858394,5181858397) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (676891/33554432:ℚ) (20564691279,20564691283) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (33401829/33554432:ℚ) (9928013056970,9928013056974) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (32746469/33554432:ℚ) (9621050975736,9621050975742) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw158,pw221,![pw362,pw363,pw364,pw365]⟩

private def pw366 := cornerPower qLo qHi (301937/33554432:ℚ) (5720454439,5720454442) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (433009/33554432:ℚ) (10129893760,10129893763) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (33383567/33554432:ℚ) (9919411244655,9919411244658) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (32990351/33554432:ℚ) (9734866313811,9734866313816) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw204,pw221,![pw366,pw367,pw368,pw369]⟩

private def pw370 := cornerPower qLo qHi (1/512:ℚ) (508052633,508052636) (by decide +kernel)

private def gap31Cap : ℚ := 4*(pw370.cert.values.hi)

private theorem gap31 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/256:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_uniform pw370 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101010101000 : Fin 3 → ℚ := ![(16441437/16777216:ℚ), (20811/65536:ℚ), (20279/16384:ℚ)]

private def mixed_10010101010101000 : ℚ := (17797/128:ℚ)

private def form_10010101010101000 : CornerBilinear := cornerBilinearOf 0 shift_10010101010101000 mixed_10010101010101000

private theorem check_10010101010101000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101010101000) (cross:=mixed_10010101010101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101010101000) (ps:=profiles) box_10010101010101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt85 pt48 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw159,pw159,pw41,pw41] (by decide +kernel) (gx:=gap13Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private def box_10010101010101001 : RayRectangle := box_1001010101010100.half true true

private def pw371 := cornerPower qLo qHi (406401/33554432:ℚ) (9161184029,9161184033) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (33410175/33554432:ℚ) (9931945126600,9931945126603) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (32885887/33554432:ℚ) (9686054368395,9686054368400) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw204,pw204,![pw371,pw371,pw372,pw373]⟩

private def pw374 := cornerPower (2-qHi) (2-qLo) (256:ℚ) (99887212314924,99887212320832) (by decide +kernel)

private def gap32Cap : ℚ := cornerBlendUpper qHi (1/256:ℚ) (1/128:ℚ) pw374.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((1/256:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw374 (B:=(1/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101010101001 : Fin 3 → ℚ := ![(4134703/4194304:ℚ), (90141/131072:ℚ), (-16259/65536:ℚ)]

private def mixed_10010101010101001 : ℚ := (22669/512:ℚ)

private def form_10010101010101001 : CornerBilinear := cornerBilinearOf 0 shift_10010101010101001 mixed_10010101010101001

private theorem check_10010101010101001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101010101001) (cross:=mixed_10010101010101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101010101001) (ps:=profiles) box_10010101010101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt85 pt83 pt86 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw159,pw159,pw41,pw41] (by decide +kernel) (gx:=gap13Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private theorem check_1001010101010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101010100 :=
  adaptiveCornerCheck_split box_1001010101010100 true check_10010101010101000 check_10010101010101001

private def box_1001010101010101 : RayRectangle := box_100101010101010.half false true

private def box_10010101010101010 : RayRectangle := box_1001010101010101.half true false

private def pw375 := cornerPower qLo qHi (447203/33554432:ℚ) (10661215076,10661215079) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (316131/33554432:ℚ) (6152501394,6152501397) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (33238301/33554432:ℚ) (9851085761673,9851085761677) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (33107229/33554432:ℚ) (9789586098735,9789586098739) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw52,pw221,![pw375,pw376,pw377,pw378]⟩

private def shift_10010101010101010 : Fin 3 → ℚ := ![(2052105/2097152:ℚ), (17025/131072:ℚ), (-21291/65536:ℚ)]

private def mixed_10010101010101010 : ℚ := (-31219/512:ℚ)

private def form_10010101010101010 : CornerBilinear := cornerBilinearOf 0 shift_10010101010101010 mixed_10010101010101010

private theorem check_10010101010101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101010101010) (cross:=mixed_10010101010101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101010101010) (ps:=profiles) box_10010101010101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt86 pt49 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw159,pw159,pw41,pw41] (by decide +kernel) (gx:=gap14Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private def box_10010101010101011 : RayRectangle := box_1001010101010101.half true true

private def box_100101010101010110 : RayRectangle := box_10010101010101011.half false false

private def pw379 := cornerPower qLo qHi (180679/16777216:ℚ) (7604863554,7604863557) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (16662073/16777216:ℚ) (9891441667801,9891441667805) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (16531001/16777216:ℚ) (9768398356562,9768398356567) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw221,pw221,![pw379,pw379,pw380,pw381]⟩

private def pw382 := cornerPower qLo qHi (426627/33554432:ℚ) (9894278344,9894278348) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (295555/33554432:ℚ) (5530000997,5530001000) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (33389949/33554432:ℚ) (9922416997248,9922416997251) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (32996733/33554432:ℚ) (9737851307507,9737851307512) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw221,pw204,![pw382,pw383,pw384,pw385]⟩

private def gap33Cap : ℚ := cornerBlendUpper qHi (-1/128:ℚ) (-1/256:ℚ) pw374.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((-1/128:ℚ):ℝ) ((-1/256:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw374 (B:=(1/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101010101010110 : Fin 3 → ℚ := ![(16382511/16777216:ℚ), (-4135/8192:ℚ), (19731/32768:ℚ)]

private def mixed_100101010101010110 : ℚ := (39195/256:ℚ)

private def form_100101010101010110 : CornerBilinear := cornerBilinearOf 0 shift_100101010101010110 mixed_100101010101010110

private theorem check_100101010101010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010101010110) (cross:=mixed_100101010101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010101010110) (ps:=profiles) box_100101010101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt86 pt87 pt89 pt90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw159,pw159,pw41,pw41] (by decide +kernel) (gx:=gap33Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private def box_100101010101010111 : RayRectangle := box_10010101010101011.half false true

private def pw386 := cornerPower qLo qHi (61995/4194304:ℚ) (12561398665,12561398669) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (29227/4194304:ℚ) (3814459007,3814459010) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (4165077/4194304:ℚ) (9889781007489,9889781007493) (by decide +kernel)

private def pw389 := cornerPower qLo qHi (4132309/4194304:ℚ) (9766745350872,9766745350877) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw52,pw204,![pw386,pw387,pw388,pw389]⟩

private def gap34Cap : ℚ := 4*(pw370.cert.values.hi)

private theorem gap34 : MomentBlendGap criticalQ ((-1/256:ℚ):ℝ) ((0:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_uniform pw370 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_100101010101010111 : Fin 3 → ℚ := ![(8189385/8388608:ℚ), (-36821/65536:ℚ), (16779/65536:ℚ)]

private def mixed_100101010101010111 : ℚ := (129/2:ℚ)

private def form_100101010101010111 : CornerBilinear := cornerBilinearOf 0 shift_100101010101010111 mixed_100101010101010111

private theorem check_100101010101010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010101010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010101010111) (cross:=mixed_100101010101010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010101010111) (ps:=profiles) box_100101010101010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt89 pt90 pt88 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw159,pw159,pw41,pw41] (by decide +kernel) (gx:=gap34Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private theorem check_10010101010101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010101011 :=
  adaptiveCornerCheck_split box_10010101010101011 false check_100101010101010110 check_100101010101010111

private theorem check_1001010101010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101010101 :=
  adaptiveCornerCheck_split box_1001010101010101 true check_10010101010101010 check_10010101010101011

private theorem check_100101010101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010101010 :=
  adaptiveCornerCheck_split box_100101010101010 false check_1001010101010100 check_1001010101010101

private def box_100101010101011 : RayRectangle := box_10010101010101.half true true

private def box_1001010101010110 : RayRectangle := box_100101010101011.half false false

private def pw390 := cornerPower qLo qHi (10389/524288:ℚ) (19990098290,19990098293) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (6293/524288:ℚ) (9031153224,9031153227) (by decide +kernel)

private def pw392 := cornerPower qLo qHi (522091/524288:ℚ) (9933664468665,9933664468669) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (509803/524288:ℚ) (9565659550744,9565659550750) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw204,pw158,![pw390,pw391,pw392,pw393]⟩

private def shift_1001010101010110 : Fin 3 → ℚ := ![(8326109/8388608:ℚ), (38495/32768:ℚ), (-36481/32768:ℚ)]

private def mixed_1001010101010110 : ℚ := (-18501/1024:ℚ)

private def form_1001010101010110 : CornerBilinear := cornerBilinearOf 0 shift_1001010101010110 mixed_1001010101010110

private theorem check_1001010101010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101010110) (cross:=mixed_1001010101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101010110) (ps:=profiles) box_1001010101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt83 pt84 pt87 pt92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw159,pw159,pw41,pw41] (by decide +kernel) (gx:=gap13Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private def box_1001010101010111 : RayRectangle := box_100101010101011.half false true

private def box_10010101010101110 : RayRectangle := box_1001010101010111.half false false

private def pw394 := cornerPower qLo qHi (333905/16777216:ℚ) (20129133805,20129133809) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (137297/16777216:ℚ) (4921415002,4921415005) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (16705455/16777216:ℚ) (9932291436324,9932291436327) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (16377775/16777216:ℚ) (9625280055999,9625280056004) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw221,pw158,![pw394,pw395,pw396,pw397]⟩

private def shift_10010101010101110 : Fin 3 → ℚ := ![(8277117/8388608:ℚ), (13999/32768:ℚ), (-92799/131072:ℚ)]

private def mixed_10010101010101110 : ℚ := (541/16:ℚ)

private def form_10010101010101110 : CornerBilinear := cornerBilinearOf 0 shift_10010101010101110 mixed_10010101010101110

private theorem check_10010101010101110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101010101110) (cross:=mixed_10010101010101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101010101110) (ps:=profiles) box_10010101010101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt87 pt92 pt90 pt93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw159,pw159,pw41,pw41] (by decide +kernel) (gx:=gap33Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private def box_10010101010101111 : RayRectangle := box_1001010101010111.half false true

private def pw398 := cornerPower qLo qHi (83933/4194304:ℚ) (20303978977,20303978981) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (18397/4194304:ℚ) (1831455957,1831455960) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (4175907/4194304:ℚ) (9930569826263,9930569826266) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (4110371/4194304:ℚ) (9684691734606,9684691734611) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw52,pw158,![pw398,pw399,pw400,pw401]⟩

private def shift_10010101010101111 : Fin 3 → ℚ := ![(2057095/2097152:ℚ), (-17369/16384:ℚ), (-2777/8192:ℚ)]

private def mixed_10010101010101111 : ℚ := (65679/512:ℚ)

private def form_10010101010101111 : CornerBilinear := cornerBilinearOf 0 shift_10010101010101111 mixed_10010101010101111

private theorem check_10010101010101111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010101111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101010101111) (cross:=mixed_10010101010101111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101010101111) (ps:=profiles) box_10010101010101111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt90 pt93 pt91 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw159,pw159,pw41,pw41] (by decide +kernel) (gx:=gap34Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private theorem check_1001010101010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101010111 :=
  adaptiveCornerCheck_split box_1001010101010111 false check_10010101010101110 check_10010101010101111

private theorem check_100101010101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010101011 :=
  adaptiveCornerCheck_split box_100101010101011 false check_1001010101010110 check_1001010101010111

private theorem check_10010101010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010101 :=
  adaptiveCornerCheck_split box_10010101010101 true check_100101010101010 check_100101010101011

private theorem check_1001010101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101010 :=
  adaptiveCornerCheck_split box_1001010101010 false check_10010101010100 check_10010101010101

private def box_1001010101011 : RayRectangle := box_100101010101.half true true

private def box_10010101010110 : RayRectangle := box_1001010101011.half false false

private def pw402 := cornerPower qLo qHi (941667/33554432:ℚ) (34703391265,34703391270) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (417379/33554432:ℚ) (9556499863,9556499866) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (33661341/33554432:ℚ) (10050546107107,10050546107111) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (32088477/33554432:ℚ) (9316450494286,9316450494294) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw158,pw129,![pw402,pw403,pw404,pw405]⟩

private def shift_10010101010110 : Fin 3 → ℚ := ![(2032997/2097152:ℚ), (108841/262144:ℚ), (-83127/262144:ℚ)]

private def mixed_10010101010110 : ℚ := (-27203/2048:ℚ)

private def form_10010101010110 : CornerBilinear := cornerBilinearOf 0 shift_10010101010110 mixed_10010101010110

private theorem check_10010101010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101010110) (cross:=mixed_10010101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101010110) (ps:=profiles) box_10010101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt79 pt81 pt84 pt95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw159,pw159,pw100,pw21] (by decide +kernel) (gx:=gap11Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private def box_10010101010111 : RayRectangle := box_1001010101011.half false true

private def box_100101010101110 : RayRectangle := box_10010101010111.half false false

private def pw406 := cornerPower qLo qHi (1087669/33554432:ℚ) (43610354567,43610354571) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (301237/33554432:ℚ) (5699448769,5699448772) (by decide +kernel)

private def pw408 := cornerPower qLo qHi (33515339/33554432:ℚ) (9981540494590,9981540494593) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (32204619/33554432:ℚ) (9369952362300,9369952362307) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw204,pw129,![pw406,pw407,pw408,pw409]⟩

private def shift_100101010101110 : Fin 3 → ℚ := ![(16652907/16777216:ℚ), (124443/65536:ℚ), (-292537/262144:ℚ)]

private def mixed_100101010101110 : ℚ := (-32977/512:ℚ)

private def form_100101010101110 : CornerBilinear := cornerBilinearOf 0 shift_100101010101110 mixed_100101010101110

private theorem check_100101010101110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010101110) (cross:=mixed_100101010101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010101110) (ps:=profiles) box_100101010101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt84 pt95 pt92 pt96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw130,pw159,pw100,pw41] (by decide +kernel) (gx:=gap13Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private def box_100101010101111 : RayRectangle := box_10010101010111.half false true

private def pw410 := cornerPower qLo qHi (600535/16777216:ℚ) (51033627442,51033627447) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (76247/16777216:ℚ) (1937447229,1937447232) (by decide +kernel)

private def pw412 := cornerPower qLo qHi (16700969/16777216:ℚ) (9928064406680,9928064406684) (by decide +kernel)

private def pw413 := cornerPower qLo qHi (16176681/16777216:ℚ) (9438637164985,9438637164991) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw52,pw129,![pw410,pw411,pw412,pw413]⟩

private def shift_100101010101111 : Fin 3 → ℚ := ![(8317679/8388608:ℚ), (231337/131072:ℚ), (-133731/131072:ℚ)]

private def mixed_100101010101111 : ℚ := (-106833/2048:ℚ)

private def form_100101010101111 : CornerBilinear := cornerBilinearOf 0 shift_100101010101111 mixed_100101010101111

private theorem check_100101010101111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010101111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010101111) (cross:=mixed_100101010101111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010101111) (ps:=profiles) box_100101010101111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt92 pt96 pt94 pt97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw130,pw159,pw41,pw41] (by decide +kernel) (gx:=gap14Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private theorem check_10010101010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010111 :=
  adaptiveCornerCheck_split box_10010101010111 false check_100101010101110 check_100101010101111

private theorem check_1001010101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101011 :=
  adaptiveCornerCheck_split box_1001010101011 false check_10010101010110 check_10010101010111

private theorem check_100101010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010101 :=
  adaptiveCornerCheck_split box_100101010101 true check_1001010101010 check_1001010101011

private theorem check_10010101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010 :=
  adaptiveCornerCheck_split box_10010101010 false check_100101010100 check_100101010101

private def box_10010101011 : RayRectangle := box_1001010101.half true true

private def box_100101010110 : RayRectangle := box_10010101011.half false false

private def pw414 := cornerPower qLo qHi (319735/8388608:ℚ) (56376375325,56376375330) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (57591/8388608:ℚ) (3725586948,3725586952) (by decide +kernel)

private def pw416 := cornerPower qLo qHi (8593161/8388608:ℚ) (10389234270995,10389234271001) (by decide +kernel)

private def pw417 := cornerPower qLo qHi (7806729/8388608:ℚ) (8923109206145,8923109206155) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw129,pw83,![pw414,pw415,pw416,pw417]⟩

private def shift_100101010110 : Fin 3 → ℚ := ![(16446701/16777216:ℚ), (273937/524288:ℚ), (-120787/262144:ℚ)]

private def mixed_100101010110 : ℚ := (-83237/8192:ℚ)

private def form_100101010110 : CornerBilinear := cornerBilinearOf 0 shift_100101010110 mixed_100101010110

private theorem check_100101010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010110) (cross:=mixed_100101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010110) (ps:=profiles) box_100101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt80 pt77 pt81 pt98 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw130,pw130,pw34,pw21] (by decide +kernel) (gx:=gap9Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private def box_100101010111 : RayRectangle := box_10010101011.half false true

private def box_1001010101110 : RayRectangle := box_100101010111.half false false

private def pw418 := cornerPower qLo qHi (1638749/33554432:ℚ) (83509870297,83509870303) (by decide +kernel)

private def pw419 := cornerPower qLo qHi (65885/33554432:ℚ) (512347489,512347492) (by decide +kernel)

private def pw420 := cornerPower qLo qHi (34012835/33554432:ℚ) (10217392803704,10217392803709) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (31391395/33554432:ℚ) (8997717072259,8997717072268) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw158,pw83,![pw418,pw419,pw420,pw421]⟩

private def shift_1001010101110 : Fin 3 → ℚ := ![(8184105/8388608:ℚ), (97723/262144:ℚ), (-33811/65536:ℚ)]

private def mixed_1001010101110 : ℚ := (-48847/4096:ℚ)

private def form_1001010101110 : CornerBilinear := cornerBilinearOf 0 shift_1001010101110 mixed_1001010101110

private theorem check_1001010101110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101110) (cross:=mixed_1001010101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101110) (ps:=profiles) box_1001010101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt81 pt98 pt95 pt99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw130,pw159,pw100,pw21] (by decide +kernel) (gx:=gap11Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private def box_1001010101111 : RayRectangle := box_100101010111.half false true

private def pw422 := cornerPower qLo qHi (2067157/33554432:ℚ) (120669843086,120669843093) (by decide +kernel)

private def pw423 := cornerPower qLo qHi (29995/33554432:ℚ) (147205215,147205218) (by decide +kernel)

private def pw424 := cornerPower qLo qHi (33584427/33554432:ℚ) (10014172011163,10014172011166) (by decide +kernel)

private def pw425 := cornerPower qLo qHi (31487275/33554432:ℚ) (9041314048480,9041314048490) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw52,pw83,![pw422,pw423,pw424,pw425]⟩

private def shift_1001010101111 : Fin 3 → ℚ := ![(16442233/16777216:ℚ), (85873/131072:ℚ), (-341799/524288:ℚ)]

private def mixed_1001010101111 : ℚ := (-169005/8192:ℚ)

private def form_1001010101111 : CornerBilinear := cornerBilinearOf 0 shift_1001010101111 mixed_1001010101111

private theorem check_1001010101111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101111) (cross:=mixed_1001010101111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101111) (ps:=profiles) box_1001010101111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt95 pt99 pt97 pt100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw130,pw159,pw100,pw21] (by decide +kernel) (gx:=gap12Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private theorem check_100101010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010111 :=
  adaptiveCornerCheck_split box_100101010111 false check_1001010101110 check_1001010101111

private theorem check_10010101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101011 :=
  adaptiveCornerCheck_split box_10010101011 false check_100101010110 check_100101010111

private theorem check_1001010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101 :=
  adaptiveCornerCheck_split box_1001010101 true check_10010101010 check_10010101011

private theorem check_100101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010 :=
  adaptiveCornerCheck_split box_100101010 false check_1001010100 check_1001010101

private def box_100101011 : RayRectangle := box_10010101.half true true

private def box_1001010110 : RayRectangle := box_100101011.half false false

private def pw426 := cornerPower qLo qHi (2099979/33554432:ℚ) (123720666817,123720666823) (by decide +kernel)

private def pw427 := cornerPower qLo qHi (2827/33554432:ℚ) (3484901,3484904) (by decide +kernel)

private def pw428 := cornerPower qLo qHi (35648757/33554432:ℚ) (11007173099940,11007173099950) (by decide +kernel)

private def pw429 := cornerPower qLo qHi (29357301/33554432:ℚ) (8091306585805,8091306585820) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw83,pw17,![pw426,pw427,pw428,pw429]⟩

private def shift_1001010110 : Fin 3 → ℚ := ![(8780911/8388608:ℚ), (1124485/1048576:ℚ), (-1079955/1048576:ℚ)]

private def mixed_1001010110 : ℚ := (-724193/65536:ℚ)

private def form_1001010110 : CornerBilinear := cornerBilinearOf 0 shift_1001010110 mixed_1001010110

private theorem check_1001010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010110) (cross:=mixed_1001010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010110) (ps:=profiles) box_1001010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt76 pt75 pt77 pt101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw160,pw160,pw137,pw40] (by decide +kernel) (gx:=gap7Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_1001010111 : RayRectangle := box_100101011.half false true

private def pw430 := cornerPower qLo qHi (225523/2097152:ℚ) (291783273022,291783273032) (by decide +kernel)

private def pw431 := cornerPower qLo qHi (36621/2097152:ℚ) (16360436258,16360436262) (by decide +kernel)

private def pw432 := cornerPower qLo qHi (2133773/2097152:ℚ) (10278180347765,10278180347770) (by decide +kernel)

private def pw433 := cornerPower qLo qHi (1871629/2097152:ℚ) (8350005775910,8350005775923) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw52,pw17,![pw430,pw431,pw432,pw433]⟩

private def shift_1001010111 : Fin 3 → ℚ := ![(8125635/8388608:ℚ), (-186067/1048576:ℚ), (-492635/1048576:ℚ)]

private def mixed_1001010111 : ℚ := (-136873/65536:ℚ)

private def form_1001010111 : CornerBilinear := cornerBilinearOf 0 shift_1001010111 mixed_1001010111

private theorem check_1001010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010111) (cross:=mixed_1001010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010111) (ps:=profiles) box_1001010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt77 pt101 pt100 pt102 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw84,pw159,pw34,pw21] (by decide +kernel) (gx:=gap8Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_100101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101011 :=
  adaptiveCornerCheck_split box_100101011 false check_1001010110 check_1001010111

private theorem check_10010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101 :=
  adaptiveCornerCheck_split box_10010101 true check_100101010 check_100101011

private theorem check_1001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010 :=
  adaptiveCornerCheck_split box_1001010 false check_10010100 check_10010101

private def box_1001011 : RayRectangle := box_100101.half true true

private def box_10010110 : RayRectangle := box_1001011.half false false

private def pw434 := cornerPower qLo qHi (3778703/33554432:ℚ) (313913691783,313913691794) (by decide +kernel)

private def pw435 := cornerPower qLo qHi (415601/33554432:ℚ) (9492056640,9492056644) (by decide +kernel)

private def pw436 := cornerPower qLo qHi (38164337/33554432:ℚ) (12263426001732,12263426001752) (by decide +kernel)

private def pw437 := cornerPower qLo qHi (25581425/33554432:ℚ) (6505063523726,6505063523748) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw17,pw15,![pw434,pw435,pw436,pw437]⟩

private def shift_10010110 : Fin 3 → ℚ := ![(5060627/4194304:ℚ), (3238745/2097152:ℚ), (-3019235/2097152:ℚ)]

private def mixed_10010110 : ℚ := (-1032593/131072:ℚ)

private def form_10010110 : CornerBilinear := cornerBilinearOf 0 shift_10010110 mixed_10010110

private theorem check_10010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010110) (cross:=mixed_10010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010110) (ps:=profiles) box_10010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt74 pt73 pt75 pt103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw84,pw84,pw51,pw50] (by decide +kernel) (gx:=gap5Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private def box_10010111 : RayRectangle := box_1001011.half false true

private def pw438 := cornerPower qLo qHi (6391195/33554432:ℚ) (722039581779,722039581795) (by decide +kernel)

private def pw439 := cornerPower qLo qHi (1997413/33554432:ℚ) (114280977462,114280977468) (by decide +kernel)

private def pw440 := cornerPower qLo qHi (35551845/33554432:ℚ) (10959783573359,10959783573369) (by decide +kernel)

private def pw441 := cornerPower qLo qHi (27163237/33554432:ℚ) (7154027031950,7154027031969) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw52,pw15,![pw438,pw439,pw440,pw441]⟩

private def shift_10010111 : Fin 3 → ℚ := ![(15951675/16777216:ℚ), (-131511/262144:ℚ), (-685675/2097152:ℚ)]

private def mixed_10010111 : ℚ := (134187/131072:ℚ)

private def form_10010111 : CornerBilinear := cornerBilinearOf 0 shift_10010111 mixed_10010111

private theorem check_10010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010111) (cross:=mixed_10010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010111) (ps:=profiles) box_10010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt75 pt103 pt102 pt104 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw114,pw130,pw70,pw165] (by decide +kernel) (gx:=gap6Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private theorem check_1001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001011 :=
  adaptiveCornerCheck_split box_1001011 false check_10010110 check_10010111

private theorem check_100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101 :=
  adaptiveCornerCheck_split box_100101 true check_1001010 check_1001011

private theorem check_10010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010 :=
  adaptiveCornerCheck_split box_10010 false check_100100 check_100101

private def box_10011 : RayRectangle := box_1001.half true true

private def pw442 := cornerPower qLo qHi (2832077/8388608:ℚ) (1788774962866,1788774962890) (by decide +kernel)

private def pw443 := cornerPower qLo qHi (1362227/8388608:ℚ) (560746463916,560746463930) (by decide +kernel)

private def pw444 := cornerPower qLo qHi (9750835/8388608:ℚ) (12693468872494,12693468872517) (by decide +kernel)

private def pw445 := cornerPower qLo qHi (5556531/8388608:ℚ) (5205616216657,5205616216683) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw52,pw7,![pw442,pw443,pw444,pw445]⟩

private def shift_10011 : Fin 3 → ℚ := ![(7661567/8388608:ℚ), (3669507/8388608:ℚ), (-742809/4194304:ℚ)]

private def mixed_10011 : ℚ := (-712525/524288:ℚ)

private def form_10011 : CornerBilinear := cornerBilinearOf 0 shift_10011 mixed_10011

private theorem check_10011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011) (cross:=mixed_10011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011) (ps:=profiles) box_10011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt72 pt71 pt104 pt105 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw141,pw114,pw246,pw19] (by decide +kernel) (gx:=gap28Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private theorem check_1001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001 :=
  adaptiveCornerCheck_split box_1001 true check_10010 check_10011

private theorem check_100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100 :=
  adaptiveCornerCheck_split box_100 false check_1000 check_1001

private def box_101 : RayRectangle := box_10.half true true

private def pw446 := cornerPower qLo qHi (1074877/33554432:ℚ) (42800230795,42800230800) (by decide +kernel)

private def pw447 := cornerPower qLo qHi (66033987/33554432:ℚ) (29241989403510,29241989403724) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw446,pw446,pw447,pw446]⟩

private def pw448 := cornerPower qLo qHi (20731363/33554432:ℚ) (4661754681297,4661754681324) (by decide +kernel)

private def pw449 := cornerPower qLo qHi (12823069/33554432:ℚ) (2177054866977,2177054867002) (by decide +kernel)

private def pw450 := cornerPower qLo qHi (46377501/33554432:ℚ) (16702377315132,16702377315193) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw52,pw0,![pw448,pw449,pw450,pw449]⟩

private def gap35Cap : ℚ := 4*(pw7.cert.values.hi)

private theorem gap35 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_uniform pw7 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw451 := cornerPower (2-qHi) (2-qLo) (32/63:ℚ) (7549181744902,7549181744960) (by decide +kernel)

private def shift_101 : Fin 3 → ℚ := ![(14851963/16777216:ℚ), (411295/1048576:ℚ), (-1014447/8388608:ℚ)]

private def mixed_101 : ℚ := (-4729995/8388608:ℚ)

private def form_101 : CornerBilinear := cornerBilinearOf 0 shift_101 mixed_101

private theorem check_101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101) (cross:=mixed_101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101) (ps:=profiles) box_101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt70 pt106 pt105 pt107 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw237,pw85,pw451,pw95] (by decide +kernel) (gx:=gap35Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private theorem check_10 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10 :=
  adaptiveCornerCheck_split box_10 true check_100 check_101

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

private def box_1100000000000 : RayRectangle := box_110000000000.half true false

private def box_11000000000000 : RayRectangle := box_1100000000000.half false false

private def box_110000000000000 : RayRectangle := box_11000000000000.half true false

private def pw452 := cornerPower qLo qHi (416111/16777216:ℚ) (28531575054,28531575058) (by decide +kernel)

private def pw453 := cornerPower qLo qHi (22895/16777216:ℚ) (287816259,287816262) (by decide +kernel)

private def pw454 := cornerPower qLo qHi (16492177/16777216:ℚ) (9732061700413,9732061700417) (by decide +kernel)

private def pw455 := cornerPower qLo qHi (16623249/16777216:ℚ) (9854936557864,9854936557868) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw158,pw204,![pw452,pw453,pw454,pw455]⟩

private def shift_110000000000000 : Fin 3 → ℚ := ![(2052105/2097152:ℚ), (-28241/262144:ℚ), (-141/4096:ℚ)]

private def mixed_110000000000000 : ℚ := (-45877/2048:ℚ)

private def form_110000000000000 : CornerBilinear := cornerBilinearOf 0 shift_110000000000000 mixed_110000000000000

private theorem check_110000000000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000000) (cross:=mixed_110000000000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000000) (ps:=profiles) box_110000000000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt91 pt63 pt108 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw159,pw159,pw41,pw41] (by decide +kernel) (gx:=gap21Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private def box_110000000000001 : RayRectangle := box_11000000000000.half true true

private def pw456 := cornerPower qLo qHi (524853/16777216:ℚ) (41222575153,41222575157) (by decide +kernel)

private def pw457 := cornerPower qLo qHi (565/16777216:ℚ) (814672,814675) (by decide +kernel)

private def pw458 := cornerPower qLo qHi (16514507/16777216:ℚ) (9752954974465,9752954974470) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw158,pw158,![pw456,pw457,pw458,pw458]⟩

private def shift_110000000000001 : Fin 3 → ℚ := ![(2057095/2097152:ℚ), (-16069/131072:ℚ), (-2777/8192:ℚ)]

private def mixed_110000000000001 : ℚ := (-10495/512:ℚ)

private def form_110000000000001 : CornerBilinear := cornerBilinearOf 0 shift_110000000000001 mixed_110000000000001

private theorem check_110000000000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000001) (cross:=mixed_110000000000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000001) (ps:=profiles) box_110000000000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt91 pt94 pt108 pt109 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw130,pw159,pw41,pw41] (by decide +kernel) (gx:=gap21Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private theorem check_11000000000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000000000 :=
  adaptiveCornerCheck_split box_11000000000000 true check_110000000000000 check_110000000000001

private def box_11000000000001 : RayRectangle := box_1100000000000.half false true

private def pw459 := cornerPower qLo qHi (1485153/33554432:ℚ) (71448734673,71448734678) (by decide +kernel)

private def pw460 := cornerPower qLo qHi (87711/33554432:ℚ) (806350685,806350688) (by decide +kernel)

private def pw461 := cornerPower qLo qHi (32593567/33554432:ℚ) (9549946604251,9549946604257) (by decide +kernel)

private def pw462 := cornerPower qLo qHi (33117855/33554432:ℚ) (9794566577191,9794566577195) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw129,pw158,![pw459,pw460,pw461,pw462]⟩

private def shift_11000000000001 : Fin 3 → ℚ := ![(8262651/8388608:ℚ), (-136703/262144:ℚ), (-100201/262144:ℚ)]

private def mixed_11000000000001 : ℚ := (-4575/512:ℚ)

private def form_11000000000001 : CornerBilinear := cornerBilinearOf 0 shift_11000000000001 mixed_11000000000001

private theorem check_11000000000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000001) (cross:=mixed_11000000000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000001) (ps:=profiles) box_11000000000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt63 pt109 pt64 pt110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw130,pw159,pw41,pw41] (by decide +kernel) (gx:=gap22Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_1100000000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000000000 :=
  adaptiveCornerCheck_split box_1100000000000 false check_11000000000000 check_11000000000001

private def box_1100000000001 : RayRectangle := box_110000000000.half true true

private def box_11000000000010 : RayRectangle := box_1100000000001.half false false

private def pw463 := cornerPower qLo qHi (1487105/33554432:ℚ) (71597632733,71597632738) (by decide +kernel)

private def pw464 := cornerPower qLo qHi (85759/33554432:ℚ) (778093835,778093838) (by decide +kernel)

private def pw465 := cornerPower qLo qHi (33115903/33554432:ℚ) (9793651591421,9793651591425) (by decide +kernel)

private def pw466 := cornerPower qLo qHi (32591615/33554432:ℚ) (9549040120029,9549040120035) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw158,pw129,![pw463,pw464,pw465,pw466]⟩

private def shift_11000000000010 : Fin 3 → ℚ := ![(8317679/8388608:ℚ), (-208305/262144:ℚ), (-133731/131072:ℚ)]

private def mixed_11000000000010 : ℚ := (92207/4096:ℚ)

private def form_11000000000010 : CornerBilinear := cornerBilinearOf 0 shift_11000000000010 mixed_11000000000010

private theorem check_11000000000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000010) (cross:=mixed_11000000000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000010) (ps:=profiles) box_11000000000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt94 pt97 pt109 pt111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw130,pw159,pw41,pw41] (by decide +kernel) (gx:=gap21Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private def box_11000000000011 : RayRectangle := box_1100000000001.half false true

private def pw467 := cornerPower qLo qHi (1855237/33554432:ℚ) (101659183193,101659183199) (by decide +kernel)

private def pw468 := cornerPower qLo qHi (241915/33554432:ℚ) (4025986208,4025986211) (by decide +kernel)

private def pw469 := cornerPower qLo qHi (32747771/33554432:ℚ) (9621657283409,9621657283414) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw129,pw129,![pw467,pw468,pw469,pw469]⟩

private def shift_11000000000011 : Fin 3 → ℚ := ![(16667671/16777216:ℚ), (-120309/131072:ℚ), (-121285/131072:ℚ)]

private def mixed_11000000000011 : ℚ := (67315/4096:ℚ)

private def form_11000000000011 : CornerBilinear := cornerBilinearOf 0 shift_11000000000011 mixed_11000000000011

private theorem check_11000000000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000011) (cross:=mixed_11000000000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000011) (ps:=profiles) box_11000000000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt109 pt111 pt110 pt112 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw130,pw159,pw41,pw41] (by decide +kernel) (gx:=gap22Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private theorem check_1100000000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000000001 :=
  adaptiveCornerCheck_split box_1100000000001 false check_11000000000010 check_11000000000011

private theorem check_110000000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000000 :=
  adaptiveCornerCheck_split box_110000000000 true check_1100000000000 check_1100000000001

private def box_110000000001 : RayRectangle := box_11000000000.half false true

private def pw470 := cornerPower qLo qHi (2527873/33554432:ℚ) (165995229279,165995229287) (by decide +kernel)

private def pw471 := cornerPower qLo qHi (617855/33554432:ℚ) (17795356153,17795356157) (by decide +kernel)

private def pw472 := cornerPower qLo qHi (32075135/33554432:ℚ) (9310311623636,9310311623643) (by decide +kernel)

private def pw473 := cornerPower qLo qHi (33123711/33554432:ℚ) (9797311723786,9797311723790) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw83,pw129,![pw470,pw471,pw472,pw473]⟩

private def shift_110000000001 : Fin 3 → ℚ := ![(16531855/16777216:ℚ), (-279959/524288:ℚ), (-51619/65536:ℚ)]

private def mixed_110000000001 : ℚ := (131611/16384:ℚ)

private def form_110000000001 : CornerBilinear := cornerBilinearOf 0 shift_110000000001 mixed_110000000001

private theorem check_110000000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000001) (cross:=mixed_110000000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000001) (ps:=profiles) box_110000000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt64 pt112 pt65 pt113 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw160,pw159,pw41,pw100] (by decide +kernel) (gx:=gap23Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_11000000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000000 :=
  adaptiveCornerCheck_split box_11000000000 false check_110000000000 check_110000000001

private def box_11000000001 : RayRectangle := box_1100000000.half true true

private def box_110000000010 : RayRectangle := box_11000000001.half false false

private def box_1100000000100 : RayRectangle := box_110000000010.half false false

private def pw474 := cornerPower qLo qHi (2281917/33554432:ℚ) (141135235670,141135235677) (by decide +kernel)

private def pw475 := cornerPower qLo qHi (339523/33554432:ℚ) (6889519120,6889519123) (by decide +kernel)

private def pw476 := cornerPower qLo qHi (33369667/33554432:ℚ) (9912865876883,9912865876887) (by decide +kernel)

private def pw477 := cornerPower qLo qHi (31796803/33554432:ℚ) (9182587514441,9182587514449) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw158,pw83,![pw474,pw475,pw476,pw477]⟩

private def shift_1100000000100 : Fin 3 → ℚ := ![(16442233/16777216:ℚ), (-47583/131072:ℚ), (-341799/524288:ℚ)]

private def mixed_1100000000100 : ℚ := (71275/8192:ℚ)

private def form_1100000000100 : CornerBilinear := cornerBilinearOf 0 shift_1100000000100 mixed_1100000000100

private theorem check_1100000000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100) (cross:=mixed_1100000000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100) (ps:=profiles) box_1100000000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt97 pt100 pt111 pt114 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw160,pw159,pw100,pw41] (by decide +kernel) (gx:=gap21Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private def box_1100000000101 : RayRectangle := box_110000000010.half false true

private def pw478 := cornerPower qLo qHi (633785/8388608:ℚ) (166752200499,166752200507) (by decide +kernel)

private def pw479 := cornerPower qLo qHi (152647/8388608:ℚ) (17464761942,17464761946) (by decide +kernel)

private def pw480 := cornerPower qLo qHi (8279111/8388608:ℚ) (9793905178067,9793905178071) (by decide +kernel)

private def pw481 := cornerPower qLo qHi (8016967/8388608:ℚ) (9306968587310,9306968587317) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw129,pw83,![pw478,pw479,pw480,pw481]⟩

private def shift_1100000000101 : Fin 3 → ℚ := ![(4141991/4194304:ℚ), (-220897/262144:ℚ), (-385433/524288:ℚ)]

private def mixed_1100000000101 : ℚ := (114909/8192:ℚ)

private def form_1100000000101 : CornerBilinear := cornerBilinearOf 0 shift_1100000000101 mixed_1100000000101

private theorem check_1100000000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000101) (cross:=mixed_1100000000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000101) (ps:=profiles) box_1100000000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt111 pt114 pt112 pt115 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw160,pw159,pw41,pw41] (by decide +kernel) (gx:=gap22Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private theorem check_110000000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000010 :=
  adaptiveCornerCheck_split box_110000000010 false check_1100000000100 check_1100000000101

private def box_110000000011 : RayRectangle := box_11000000001.half false true

private def pw482 := cornerPower qLo qHi (3159303/33554432:ℚ) (236361686781,236361686790) (by decide +kernel)

private def pw483 := cornerPower qLo qHi (1035001/33554432:ℚ) (40311057888,40311057893) (by decide +kernel)

private def pw484 := cornerPower qLo qHi (32492281/33554432:ℚ) (9502952607326,9502952607333) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw83,pw83,![pw482,pw483,pw484,pw484]⟩

private def shift_110000000011 : Fin 3 → ℚ := ![(16322991/16777216:ℚ), (-196821/524288:ℚ), (-25511/65536:ℚ)]

private def mixed_110000000011 : ℚ := (48473/16384:ℚ)

private def form_110000000011 : CornerBilinear := cornerBilinearOf 0 shift_110000000011 mixed_110000000011

private theorem check_110000000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000011) (cross:=mixed_110000000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000011) (ps:=profiles) box_110000000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt112 pt115 pt113 pt116 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw84,pw159,pw41,pw41] (by decide +kernel) (gx:=gap23Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private theorem check_11000000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000001 :=
  adaptiveCornerCheck_split box_11000000001 false check_110000000010 check_110000000011

private theorem check_1100000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000000 :=
  adaptiveCornerCheck_split box_1100000000 true check_11000000000 check_11000000001

private def box_1100000001 : RayRectangle := box_110000000.half false true

private def pw485 := cornerPower qLo qHi (4354253/33554432:ℚ) (393004776024,393004776036) (by decide +kernel)

private def pw486 := cornerPower qLo qHi (1937203/33554432:ℚ) (108869305674,108869305681) (by decide +kernel)

private def pw487 := cornerPower qLo qHi (31297331/33554432:ℚ) (8955021464158,8955021464167) (by decide +kernel)

private def pw488 := cornerPower qLo qHi (33394483/33554432:ℚ) (9924552595093,9924552595096) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw17,pw83,![pw485,pw486,pw487,pw488]⟩

private def shift_1100000001 : Fin 3 → ℚ := ![(16224143/16777216:ℚ), (-126103/524288:ℚ), (-22669/65536:ℚ)]

private def mixed_1100000001 : ℚ := (13229/8192:ℚ)

private def form_1100000001 : CornerBilinear := cornerBilinearOf 0 shift_1100000001 mixed_1100000001

private theorem check_1100000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000001) (cross:=mixed_1100000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000001) (ps:=profiles) box_1100000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt65 pt116 pt66 pt117 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw136,pw130,pw21,pw100] (by decide +kernel) (gx:=gap24Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private theorem check_110000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000 :=
  adaptiveCornerCheck_split box_110000000 false check_1100000000 check_1100000001

private def box_110000001 : RayRectangle := box_11000000.half true true

private def box_1100000010 : RayRectangle := box_110000001.half false false

private def box_11000000100 : RayRectangle := box_1100000010.half false false

private def box_110000001000 : RayRectangle := box_11000000100.half false false

private def pw489 := cornerPower qLo qHi (1960277/16777216:ℚ) (332795219116,332795219127) (by decide +kernel)

private def pw490 := cornerPower qLo qHi (399019/16777216:ℚ) (26696521122,26696521126) (by decide +kernel)

private def pw491 := cornerPower qLo qHi (16914091/16777216:ℚ) (10129615557564,10129615557568) (by decide +kernel)

private def pw492 := cornerPower qLo qHi (15079083/16777216:ℚ) (8443936712573,8443936712586) (by decide +kernel)

private def pt118 : CornerPoint qLo qHi := ⟨pw158,pw17,![pw489,pw490,pw491,pw492]⟩

private def shift_110000001000 : Fin 3 → ℚ := ![(8125635/8388608:ℚ), (72405/131072:ℚ), (-492635/1048576:ℚ)]

private def mixed_110000001000 : ℚ := (-48713/8192:ℚ)

private def form_110000001000 : CornerBilinear := cornerBilinearOf 0 shift_110000001000 mixed_110000001000

private theorem check_110000001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000001000) (cross:=mixed_110000001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000001000) (ps:=profiles) box_110000001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt100 pt102 pt114 pt118 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw84,pw159,pw100,pw21] (by decide +kernel) (gx:=gap21Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_110000001001 : RayRectangle := box_11000000100.half false true

private def pw493 := cornerPower qLo qHi (4175703/33554432:ℚ) (367770404908,367770404919) (by decide +kernel)

private def pw494 := cornerPower qLo qHi (1067177/33554432:ℚ) (42315293871,42315293875) (by decide +kernel)

private def pw495 := cornerPower qLo qHi (33573033/33554432:ℚ) (10008787711631,10008787711634) (by decide +kernel)

private def pw496 := cornerPower qLo qHi (30427305/33554432:ℚ) (8563684193103,8563684193115) (by decide +kernel)

private def pt119 : CornerPoint qLo qHi := ⟨pw129,pw17,![pw493,pw494,pw495,pw496]⟩

private def shift_110000001001 : Fin 3 → ℚ := ![(16385233/16777216:ℚ), (10847/262144:ℚ), (-588135/1048576:ℚ)]

private def mixed_110000001001 : ℚ := (-963/8192:ℚ)

private def form_110000001001 : CornerBilinear := cornerBilinearOf 0 shift_110000001001 mixed_110000001001

private theorem check_110000001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000001001) (cross:=mixed_110000001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000001001) (ps:=profiles) box_110000001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt114 pt118 pt115 pt119 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw84,pw130,pw100,pw21] (by decide +kernel) (gx:=gap22Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_11000000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000100 :=
  adaptiveCornerCheck_split box_11000000100 false check_110000001000 check_110000001001

private def box_11000000101 : RayRectangle := box_1100000010.half false true

private def pw497 := cornerPower qLo qHi (2218585/16777216:ℚ) (404932363299,404932363311) (by decide +kernel)

private def pw498 := cornerPower qLo qHi (927143/16777216:ℚ) (101576601914,101576601920) (by decide +kernel)

private def pw499 := cornerPower qLo qHi (16655783/16777216:ℚ) (9885523977383,9885523977387) (by decide +kernel)

private def pw500 := cornerPower qLo qHi (15607207/16777216:ℚ) (8917447664079,8917447664089) (by decide +kernel)

private def pt120 : CornerPoint qLo qHi := ⟨pw83,pw17,![pw497,pw498,pw499,pw500]⟩

private def shift_11000000101 : Fin 3 → ℚ := ![(8434749/8388608:ℚ), (-462571/524288:ℚ), (-954683/1048576:ℚ)]

private def mixed_11000000101 : ℚ := (45337/4096:ℚ)

private def form_11000000101 : CornerBilinear := cornerBilinearOf 0 shift_11000000101 mixed_11000000101

private theorem check_11000000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000101) (cross:=mixed_11000000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000101) (ps:=profiles) box_11000000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt115 pt119 pt116 pt120 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw136,pw130,pw100,pw21] (by decide +kernel) (gx:=gap23Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_1100000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000010 :=
  adaptiveCornerCheck_split box_1100000010 false check_11000000100 check_11000000101

private def box_1100000011 : RayRectangle := box_110000001.half false true

private def pw501 := cornerPower qLo qHi (1376921/8388608:ℚ) (570363518132,570363518146) (by decide +kernel)

private def pw502 := cornerPower qLo qHi (720231/8388608:ℚ) (204213434622,204213434630) (by decide +kernel)

private def pw503 := cornerPower qLo qHi (8060263/8388608:ℚ) (9386758843622,9386758843629) (by decide +kernel)

private def pt121 : CornerPoint qLo qHi := ⟨pw17,pw17,![pw501,pw502,pw503,pw503]⟩

private def shift_1100000011 : Fin 3 → ℚ := ![(8107583/8388608:ℚ), (-135405/524288:ℚ), (-353727/1048576:ℚ)]

private def mixed_1100000011 : ℚ := (31109/16384:ℚ)

private def form_1100000011 : CornerBilinear := cornerBilinearOf 0 shift_1100000011 mixed_1100000011

private theorem check_1100000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000011) (cross:=mixed_1100000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000011) (ps:=profiles) box_1100000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt116 pt120 pt117 pt121 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw131,pw160,pw41,pw41] (by decide +kernel) (gx:=gap24Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_110000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000001 :=
  adaptiveCornerCheck_split box_110000001 false check_1100000010 check_1100000011

private theorem check_11000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000 :=
  adaptiveCornerCheck_split box_11000000 true check_110000000 check_110000001

private def box_11000001 : RayRectangle := box_1100000.half false true

private def box_110000010 : RayRectangle := box_11000001.half true false

private def pw504 := cornerPower qLo qHi (1654775/8388608:ℚ) (763271735813,763271735829) (by decide +kernel)

private def pw505 := cornerPower qLo qHi (966665/8388608:ℚ) (325573575490,325573575500) (by decide +kernel)

private def pw506 := cornerPower qLo qHi (7258121/8388608:ℚ) (7949873696997,7949873697012) (by decide +kernel)

private def pw507 := cornerPower qLo qHi (8830985/8388608:ℚ) (10848636787316,10848636787325) (by decide +kernel)

private def pt122 : CornerPoint qLo qHi := ⟨pw15,pw83,![pw504,pw505,pw506,pw507]⟩

private def shift_110000010 : Fin 3 → ℚ := ![(1995113/2097152:ℚ), (-241173/2097152:ℚ), (-112259/524288:ℚ)]

private def mixed_110000010 : ℚ := (36739/65536:ℚ)

private def form_110000010 : CornerBilinear := cornerBilinearOf 0 shift_110000010 mixed_110000010

private theorem check_110000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000010) (cross:=mixed_110000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000010) (ps:=profiles) box_110000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt66 pt117 pt67 pt122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw114,pw84,pw40,pw22] (by decide +kernel) (gx:=gap25Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_110000011 : RayRectangle := box_11000001.half true true

private def pw508 := cornerPower qLo qHi (3863421/16777216:ℚ) (975424270035,975424270053) (by decide +kernel)

private def pw509 := cornerPower qLo qHi (2428035/16777216:ℚ) (467174929340,467174929352) (by decide +kernel)

private def pw510 := cornerPower qLo qHi (15010947/16777216:ℚ) (8383543106624,8383543106637) (by decide +kernel)

private def pw511 := cornerPower qLo qHi (17108099/16777216:ℚ) (10314387139086,10314387139091) (by decide +kernel)

private def pt123 : CornerPoint qLo qHi := ⟨pw15,pw17,![pw508,pw509,pw510,pw511]⟩

private def shift_110000011 : Fin 3 → ℚ := ![(7943465/8388608:ℚ), (-26673/262144:ℚ), (-9409/65536:ℚ)]

private def mixed_110000011 : ℚ := (45689/131072:ℚ)

private def form_110000011 : CornerBilinear := cornerBilinearOf 0 shift_110000011 mixed_110000011

private theorem check_110000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000011) (cross:=mixed_110000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000011) (ps:=profiles) box_110000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt117 pt121 pt122 pt123 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw49,pw136,pw21,pw34] (by decide +kernel) (gx:=gap25Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_11000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000001 :=
  adaptiveCornerCheck_split box_11000001 true check_110000010 check_110000011

private theorem check_1100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000 :=
  adaptiveCornerCheck_split box_1100000 false check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half true true

private def box_11000010 : RayRectangle := box_1100001.half false false

private def box_110000100 : RayRectangle := box_11000010.half false false

private def box_1100001000 : RayRectangle := box_110000100.half false false

private def pw512 := cornerPower qLo qHi (6996349/33554432:ℚ) (833361104616,833361104633) (by decide +kernel)

private def pw513 := cornerPower qLo qHi (2440835/33554432:ℚ) (157028145995,157028146003) (by decide +kernel)

private def pw514 := cornerPower qLo qHi (34946691/33554432:ℚ) (10665577228619,10665577228626) (by decide +kernel)

private def pw515 := cornerPower qLo qHi (27606659/33554432:ℚ) (7340008332488,7340008332506) (by decide +kernel)

private def pt124 : CornerPoint qLo qHi := ⟨pw129,pw15,![pw512,pw513,pw514,pw515]⟩

private def shift_1100001000 : Fin 3 → ℚ := ![(15951675/16777216:ℚ), (-1307/131072:ℚ), (-685675/2097152:ℚ)]

private def mixed_1100001000 : ℚ := (-37819/65536:ℚ)

private def form_1100001000 : CornerBilinear := cornerBilinearOf 0 shift_1100001000 mixed_1100001000

private theorem check_1100001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100001000) (cross:=mixed_1100001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100001000) (ps:=profiles) box_1100001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt102 pt104 pt119 pt124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw114,pw160,pw34,pw40] (by decide +kernel) (gx:=gap20Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private def box_1100001001 : RayRectangle := box_110000100.half false true

private def pw516 := cornerPower qLo qHi (7454077/33554432:ℚ) (921414863265,921414863283) (by decide +kernel)

private def pw517 := cornerPower qLo qHi (3031683/33554432:ℚ) (221408545159,221408545168) (by decide +kernel)

private def pw518 := cornerPower qLo qHi (34488963/33554432:ℚ) (10445013138255,10445013138261) (by decide +kernel)

private def pw519 := cornerPower qLo qHi (28197507/33554432:ℚ) (7590549815422,7590549815439) (by decide +kernel)

private def pt125 : CornerPoint qLo qHi := ⟨pw83,pw15,![pw516,pw517,pw518,pw519]⟩

private def shift_1100001001 : Fin 3 → ℚ := ![(15487365/16777216:ℚ), (229541/262144:ℚ), (-527233/2097152:ℚ)]

private def mixed_1100001001 : ℚ := (-196261/65536:ℚ)

private def form_1100001001 : CornerBilinear := cornerBilinearOf 0 shift_1100001001 mixed_1100001001

private theorem check_1100001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100001001) (cross:=mixed_1100001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100001001) (ps:=profiles) box_1100001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt119 pt124 pt120 pt125 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw49,pw160,pw34,pw40] (by decide +kernel) (gx:=gap23Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private theorem check_110000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000100 :=
  adaptiveCornerCheck_split box_110000100 false check_1100001000 check_1100001001

private def box_110000101 : RayRectangle := box_11000010.half false true

private def box_1100001010 : RayRectangle := box_110000101.half true false

private def pw520 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw521 := cornerPower qLo qHi (5993339/33554432:ℚ) (652108094327,652108094342) (by decide +kernel)

private def pw522 := cornerPower qLo qHi (2395269/33554432:ℚ) (152407369196,152407369203) (by decide +kernel)

private def pw523 := cornerPower qLo qHi (33852549/33554432:ℚ) (10141182720085,10141182720089) (by decide +kernel)

private def pw524 := cornerPower qLo qHi (29658245/33554432:ℚ) (8223164302858,8223164302871) (by decide +kernel)

private def pt126 : CornerPoint qLo qHi := ⟨pw83,pw520,![pw521,pw522,pw523,pw524]⟩

private def pw525 := cornerPower qLo qHi (1663421/8388608:ℚ) (769602223194,769602223210) (by decide +kernel)

private def pw526 := cornerPower qLo qHi (958019/8388608:ℚ) (320970285214,320970285224) (by decide +kernel)

private def pw527 := cornerPower qLo qHi (8298051/8388608:ℚ) (9829440606466,9829440606470) (by decide +kernel)

private def pw528 := cornerPower qLo qHi (7773763/8388608:ℚ) (8863461284475,8863461284485) (by decide +kernel)

private def pt127 : CornerPoint qLo qHi := ⟨pw17,pw520,![pw525,pw526,pw527,pw528]⟩

private def gap36Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (3/16:ℚ) pw84.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw84 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100001010 : Fin 3 → ℚ := ![(4335809/4194304:ℚ), (-210569/262144:ℚ), (-458881/524288:ℚ)]

private def mixed_1100001010 : ℚ := (410169/65536:ℚ)

private def form_1100001010 : CornerBilinear := cornerBilinearOf 0 shift_1100001010 mixed_1100001010

private theorem check_1100001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100001010) (cross:=mixed_1100001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100001010) (ps:=profiles) box_1100001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt120 pt126 pt121 pt127 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw114,pw84,pw100,pw21] (by decide +kernel) (gx:=gap24Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private def box_1100001011 : RayRectangle := box_110000101.half true true

private def pw529 := cornerPower qLo qHi (1031977/4194304:ℚ) (1083362669587,1083362669606) (by decide +kernel)

private def pw530 := cornerPower qLo qHi (540887/4194304:ℚ) (389126923275,389126923286) (by decide +kernel)

private def pw531 := cornerPower qLo qHi (4210903/4194304:ℚ) (10062797613764,10062797613767) (by decide +kernel)

private def pw532 := cornerPower qLo qHi (3686615/4194304:ℚ) (8150630266178,8150630266192) (by decide +kernel)

private def pt128 : CornerPoint qLo qHi := ⟨pw17,pw15,![pw529,pw530,pw531,pw532]⟩

private def gap37Cap : ℚ := cornerBlendUpper qHi (3/16:ℚ) (1/4:ℚ) pw131.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((3/16:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw131 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100001011 : Fin 3 → ℚ := ![(7701127/8388608:ℚ), (812413/1048576:ℚ), (-16923/65536:ℚ)]

private def mixed_1100001011 : ℚ := (-70697/32768:ℚ)

private def form_1100001011 : CornerBilinear := cornerBilinearOf 0 shift_1100001011 mixed_1100001011

private theorem check_1100001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100001011) (cross:=mixed_1100001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100001011) (ps:=profiles) box_1100001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt126 pt125 pt127 pt128 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw49,pw136,pw100,pw40] (by decide +kernel) (gx:=gap24Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private theorem check_110000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000101 :=
  adaptiveCornerCheck_split box_110000101 true check_1100001010 check_1100001011

private theorem check_11000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000010 :=
  adaptiveCornerCheck_split box_11000010 false check_110000100 check_110000101

private def box_11000011 : RayRectangle := box_1100001.half false true

private def box_110000110 : RayRectangle := box_11000011.half true false

private def pw533 := cornerPower qLo qHi (8820965/33554432:ℚ) (1203237051839,1203237051860) (by decide +kernel)

private def pw534 := cornerPower qLo qHi (5859099/33554432:ℚ) (629110188518,629110188532) (by decide +kernel)

private def pw535 := cornerPower qLo qHi (31024923/33554432:ℚ) (8831799014917,8831799014927) (by decide +kernel)

private def pw536 := cornerPower qLo qHi (33122075/33554432:ℚ) (9796544779252,9796544779256) (by decide +kernel)

private def pt129 : CornerPoint qLo qHi := ⟨pw15,pw520,![pw533,pw534,pw535,pw536]⟩

private def shift_110000110 : Fin 3 → ℚ := ![(3971111/4194304:ℚ), (-7055/65536:ℚ), (-149301/1048576:ℚ)]

private def mixed_110000110 : ℚ := (51877/131072:ℚ)

private def form_110000110 : CornerBilinear := cornerBilinearOf 0 shift_110000110 mixed_110000110

private theorem check_110000110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000110) (cross:=mixed_110000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000110) (ps:=profiles) box_110000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt121 pt127 pt123 pt129 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw109,pw131,pw41,pw100] (by decide +kernel) (gx:=gap25Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private def box_110000111 : RayRectangle := box_11000011.half true true

private def box_1100001110 : RayRectangle := box_110000111.half false false

private def pw537 := cornerPower qLo qHi (7734639/33554432:ℚ) (976984778723,976984778741) (by decide +kernel)

private def pw538 := cornerPower qLo qHi (4848273/33554432:ℚ) (465986599310,465986599323) (by decide +kernel)

private def pw539 := cornerPower qLo qHi (32111249/33554432:ℚ) (9326931710202,9326931710209) (by decide +kernel)

private def pt130 : CornerPoint qLo qHi := ⟨pw520,pw520,![pw537,pw538,pw539,pw539]⟩

private def pw540 := cornerPower qLo qHi (8851519/33554432:ℚ) (1209849491349,1209849491369) (by decide +kernel)

private def pw541 := cornerPower qLo qHi (5828545/33554432:ℚ) (623918369269,623918369284) (by decide +kernel)

private def pw542 := cornerPower qLo qHi (33091521/33554432:ℚ) (9782225365027,9782225365031) (by decide +kernel)

private def pw543 := cornerPower qLo qHi (30994369/33554432:ℚ) (8818017390798,8818017390808) (by decide +kernel)

private def pt131 : CornerPoint qLo qHi := ⟨pw520,pw15,![pw540,pw541,pw542,pw543]⟩

private def shift_1100001110 : Fin 3 → ℚ := ![(10001675/8388608:ℚ), (-1488135/1048576:ℚ), (-381015/262144:ℚ)]

private def mixed_1100001110 : ℚ := (121313/16384:ℚ)

private def form_1100001110 : CornerBilinear := cornerBilinearOf 0 shift_1100001110 mixed_1100001110

private theorem check_1100001110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100001110) (cross:=mixed_1100001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100001110) (ps:=profiles) box_1100001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt127 pt128 pt130 pt131 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw109,pw131,pw100,pw21] (by decide +kernel) (gx:=gap36Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private def box_1100001111 : RayRectangle := box_110000111.half false true

private def pw544 := cornerPower qLo qHi (9904445/33554432:ℚ) (1445762888969,1445762888991) (by decide +kernel)

private def pw545 := cornerPower qLo qHi (6872771/33554432:ℚ) (810151543951,810151543967) (by decide +kernel)

private def pw546 := cornerPower qLo qHi (32038595/33554432:ℚ) (9293506623998,9293506624005) (by decide +kernel)

private def pt132 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw544,pw545,pw546,pw546]⟩

private def shift_1100001111 : Fin 3 → ℚ := ![(15952795/16777216:ℚ), (-68975/524288:ℚ), (-21063/131072:ℚ)]

private def mixed_1100001111 : ℚ := (4175/8192:ℚ)

private def form_1100001111 : CornerBilinear := cornerBilinearOf 0 shift_1100001111 mixed_1100001111

private theorem check_1100001111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100001111) (cross:=mixed_1100001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100001111) (ps:=profiles) box_1100001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt130 pt131 pt129 pt132 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw302,pw114,pw41,pw41] (by decide +kernel) (gx:=gap37Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private theorem check_110000111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000111 :=
  adaptiveCornerCheck_split box_110000111 false check_1100001110 check_1100001111

private theorem check_11000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000011 :=
  adaptiveCornerCheck_split box_11000011 true check_110000110 check_110000111

private theorem check_1100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100001 :=
  adaptiveCornerCheck_split box_1100001 false check_11000010 check_11000011

private theorem check_110000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000 :=
  adaptiveCornerCheck_split box_110000 true check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half false true

private def box_1100010 : RayRectangle := box_110001.half true false

private def pw547 := cornerPower qLo qHi (12003207/33554432:ℚ) (1960601710583,1960601710608) (by decide +kernel)

private def pw548 := cornerPower qLo qHi (8968313/33554432:ℚ) (1235248855675,1235248855695) (by decide +kernel)

private def pw549 := cornerPower qLo qHi (25745529/33554432:ℚ) (6571327628061,6571327628083) (by decide +kernel)

private def pw550 := cornerPower qLo qHi (38328441/33554432:ℚ) (12347109104450,12347109104470) (by decide +kernel)

private def pt133 : CornerPoint qLo qHi := ⟨pw7,pw17,![pw547,pw548,pw549,pw550]⟩

private def shift_1100010 : Fin 3 → ℚ := ![(3911685/4194304:ℚ), (-84091/2097152:ℚ), (-222849/2097152:ℚ)]

private def mixed_1100010 : ℚ := (86121/524288:ℚ)

private def form_1100010 : CornerBilinear := cornerBilinearOf 0 shift_1100010 mixed_1100010

private theorem check_1100010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100010) (cross:=mixed_1100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100010) (ps:=profiles) box_1100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt67 pt123 pt68 pt133 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw93,pw109,pw165,pw20] (by decide +kernel) (gx:=gap26Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_1100011 : RayRectangle := box_110001.half true true

private def pw551 := cornerPower qLo qHi (7063849/16777216:ℚ) (2538421179658,2538421179684) (by decide +kernel)

private def pw552 := cornerPower qLo qHi (5519063/16777216:ℚ) (1716697022378,1716697022402) (by decide +kernel)

private def pw553 := cornerPower qLo qHi (13907671/16777216:ℚ) (7428143024736,7428143024754) (by decide +kernel)

private def pw554 := cornerPower qLo qHi (18101975/16777216:ℚ) (11280111046496,11280111046509) (by decide +kernel)

private def pt134 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw551,pw552,pw553,pw554]⟩

private def shift_1100011 : Fin 3 → ℚ := ![(7778727/8388608:ℚ), (-135173/4194304:ℚ), (-133563/2097152:ℚ)]

private def mixed_1100011 : ℚ := (6639/65536:ℚ)

private def form_1100011 : CornerBilinear := cornerBilinearOf 0 shift_1100011 mixed_1100011

private theorem check_1100011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100011) (cross:=mixed_1100011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100011) (ps:=profiles) box_1100011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt123 pt132 pt133 pt134 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw115,pw141,pw21,pw70] (by decide +kernel) (gx:=gap26Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private theorem check_110001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110001 :=
  adaptiveCornerCheck_split box_110001 true check_1100010 check_1100011

private theorem check_11000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000 :=
  adaptiveCornerCheck_split box_11000 false check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half true true

private def box_110010 : RayRectangle := box_11001.half false false

private def box_1100100 : RayRectangle := box_110010.half false false

private def box_11001000 : RayRectangle := box_1100100.half false false

private def pw555 := cornerPower qLo qHi (12443543/33554432:ℚ) (2075816217270,2075816217295) (by decide +kernel)

private def pw556 := cornerPower qLo qHi (6430825/33554432:ℚ) (729148577437,729148577452) (by decide +kernel)

private def pw557 := cornerPower qLo qHi (37888105/33554432:ℚ) (12123039360014,12123039360033) (by decide +kernel)

private def pw558 := cornerPower qLo qHi (23208041/33554432:ℚ) (5574801670200,5574801670225) (by decide +kernel)

private def pt135 : CornerPoint qLo qHi := ⟨pw83,pw7,![pw555,pw556,pw557,pw558]⟩

private def shift_11001000 : Fin 3 → ℚ := ![(7661567/8388608:ℚ), (38047/1048576:ℚ), (-742809/4194304:ℚ)]

private def mixed_11001000 : ℚ := (-52353/262144:ℚ)

private def form_11001000 : CornerBilinear := cornerBilinearOf 0 shift_11001000 mixed_11001000

private theorem check_11001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11001000) (cross:=mixed_11001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11001000) (ps:=profiles) box_11001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt104 pt105 pt125 pt135 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw93,pw114,pw116,pw35] (by decide +kernel) (gx:=gap19Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private def box_11001001 : RayRectangle := box_1100100.half false true

private def pw559 := cornerPower qLo qHi (6771177/16777216:ℚ) (2373758023192,2373758023218) (by decide +kernel)

private def pw560 := cornerPower qLo qHi (3714583/16777216:ℚ) (916539055373,916539055391) (by decide +kernel)

private def pw561 := cornerPower qLo qHi (18394647/16777216:ℚ) (11570534641569,11570534641583) (by decide +kernel)

private def pw562 := cornerPower qLo qHi (12103191/16777216:ℚ) (5959647924439,5959647924463) (by decide +kernel)

private def pt136 : CornerPoint qLo qHi := ⟨pw17,pw7,![pw559,pw560,pw561,pw562]⟩

private def shift_11001001 : Fin 3 → ℚ := ![(1852159/2097152:ℚ), (543909/1048576:ℚ), (-249045/2097152:ℚ)]

private def mixed_11001001 : ℚ := (-18567/16384:ℚ)

private def form_11001001 : CornerBilinear := cornerBilinearOf 0 shift_11001001 mixed_11001001

private theorem check_11001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11001001) (cross:=mixed_11001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11001001) (ps:=profiles) box_11001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt125 pt135 pt128 pt136 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw85,pw49,pw70,pw165] (by decide +kernel) (gx:=gap24Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private theorem check_1100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100100 :=
  adaptiveCornerCheck_split box_1100100 false check_11001000 check_11001001

private def box_1100101 : RayRectangle := box_110010.half false true

private def box_11001010 : RayRectangle := box_1100101.half true false

private def box_110010100 : RayRectangle := box_11001010.half false false

private def pw563 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw564 := cornerPower qLo qHi (11166205/33554432:ℚ) (1748375497779,1748375497803) (by decide +kernel)

private def pw565 := cornerPower qLo qHi (5611011/33554432:ℚ) (587415934496,587415934510) (by decide +kernel)

private def pw566 := cornerPower qLo qHi (34971139/33554432:ℚ) (10677405723281,10677405723289) (by decide +kernel)

private def pw567 := cornerPower qLo qHi (26582531/33554432:ℚ) (6913140708254,6913140708275) (by decide +kernel)

private def pt137 : CornerPoint qLo qHi := ⟨pw17,pw563,![pw564,pw565,pw566,pw567]⟩

private def pw568 := cornerPower qLo qHi (11617985/33554432:ℚ) (1861812881626,1861812881650) (by decide +kernel)

private def pw569 := cornerPower qLo qHi (7256383/33554432:ℚ) (882984078168,882984078185) (by decide +kernel)

private def pw570 := cornerPower qLo qHi (34519359/33554432:ℚ) (10459607200765,10459607200771) (by decide +kernel)

private def pw571 := cornerPower qLo qHi (28227903/33554432:ℚ) (7603522648610,7603522648627) (by decide +kernel)

private def pt138 : CornerPoint qLo qHi := ⟨pw520,pw563,![pw568,pw569,pw570,pw571]⟩

private def gap38Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw49.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw49 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110010100 : Fin 3 → ℚ := ![(4027319/4194304:ℚ), (165027/1048576:ℚ), (-1101083/2097152:ℚ)]

private def mixed_110010100 : ℚ := (143923/131072:ℚ)

private def form_110010100 : CornerBilinear := cornerBilinearOf 0 shift_110010100 mixed_110010100

private theorem check_110010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110010100) (cross:=mixed_110010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110010100) (ps:=profiles) box_110010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt128 pt137 pt131 pt138 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw93,pw114,pw34,pw40] (by decide +kernel) (gx:=gap36Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel) hx hy)

private def box_110010101 : RayRectangle := box_11001010.half false true

private def pw572 := cornerPower qLo qHi (12564591/33554432:ℚ) (2107912423483,2107912423509) (by decide +kernel)

private def pw573 := cornerPower qLo qHi (8406929/33554432:ℚ) (1114959801776,1114959801795) (by decide +kernel)

private def pw574 := cornerPower qLo qHi (33572753/33554432:ℚ) (10008655409492,10008655409495) (by decide +kernel)

private def pw575 := cornerPower qLo qHi (29378449/33554432:ℚ) (8100546805755,8100546805770) (by decide +kernel)

private def pt139 : CornerPoint qLo qHi := ⟨pw15,pw563,![pw572,pw573,pw574,pw575]⟩

private def shift_110010101 : Fin 3 → ℚ := ![(17255327/16777216:ℚ), (-108495/524288:ℚ), (-494137/1048576:ℚ)]

private def mixed_110010101 : ℚ := (6645/8192:ℚ)

private def form_110010101 : CornerBilinear := cornerBilinearOf 0 shift_110010101 mixed_110010101

private theorem check_110010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110010101) (cross:=mixed_110010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110010101) (ps:=profiles) box_110010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt131 pt138 pt132 pt139 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw93,pw109,pw100,pw21] (by decide +kernel) (gx:=gap37Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel) hx hy)

private theorem check_11001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001010 :=
  adaptiveCornerCheck_split box_11001010 false check_110010100 check_110010101

private def box_11001011 : RayRectangle := box_1100101.half true true

private def pw576 := cornerPower qLo qHi (7723913/16777216:ℚ) (2924514874401,2924514874428) (by decide +kernel)

private def pw577 := cornerPower qLo qHi (4858999/16777216:ℚ) (1402864868284,1402864868306) (by decide +kernel)

private def pw578 := cornerPower qLo qHi (17441911/16777216:ℚ) (10635182013759,10635182013766) (by decide +kernel)

private def pw579 := cornerPower qLo qHi (13247607/16777216:ℚ) (6877184057196,6877184057216) (by decide +kernel)

private def pt140 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw576,pw577,pw578,pw579]⟩

private def gap39Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw93.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw93 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11001011 : Fin 3 → ℚ := ![(6308293/8388608:ℚ), (277503/262144:ℚ), (228089/2097152:ℚ)]

private def mixed_11001011 : ℚ := (-253543/131072:ℚ)

private def form_11001011 : CornerBilinear := cornerBilinearOf 0 shift_11001011 mixed_11001011

private theorem check_11001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11001011) (cross:=mixed_11001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11001011) (ps:=profiles) box_11001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt137 pt136 pt139 pt140 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw75,pw302,pw137,pw165] (by decide +kernel) (gx:=gap25Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel) hx hy)

private theorem check_1100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100101 :=
  adaptiveCornerCheck_split box_1100101 true check_11001010 check_11001011

private theorem check_110010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110010 :=
  adaptiveCornerCheck_split box_110010 false check_1100100 check_1100101

private def box_110011 : RayRectangle := box_11001.half false true

private def box_1100110 : RayRectangle := box_110011.half true false

private def box_11001100 : RayRectangle := box_1100110.half false false

private def box_110011000 : RayRectangle := box_11001100.half true false

private def pw580 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (by decide +kernel)

private def pw581 := cornerPower qLo qHi (11005113/33554432:ℚ) (1708566432333,1708566432356) (by decide +kernel)

private def pw582 := cornerPower qLo qHi (7869255/33554432:ℚ) (1004071927754,1004071927772) (by decide +kernel)

private def pw583 := cornerPower qLo qHi (33035079/33554432:ℚ) (9755793636768,9755793636773) (by decide +kernel)

private def pw584 := cornerPower qLo qHi (30937927/33554432:ℚ) (8792579675415,8792579675426) (by decide +kernel)

private def pt141 : CornerPoint qLo qHi := ⟨pw15,pw580,![pw581,pw582,pw583,pw584]⟩

private def pw585 := cornerPower qLo qHi (12029975/33554432:ℚ) (1967536129706,1967536129730) (by decide +kernel)

private def pw586 := cornerPower qLo qHi (8941545/33554432:ℚ) (1229410384149,1229410384169) (by decide +kernel)

private def pw587 := cornerPower qLo qHi (29913065/33554432:ℚ) (8335426807946,8335426807959) (by decide +kernel)

private def pw588 := cornerPower qLo qHi (34107369/33554432:ℚ) (10262438888266,10262438888271) (by decide +kernel)

private def pt142 : CornerPoint qLo qHi := ⟨pw563,pw15,![pw585,pw586,pw587,pw588]⟩

private def pw589 := cornerPower qLo qHi (6546587/16777216:ℚ) (2250183713120,2250183713146) (by decide +kernel)

private def pw590 := cornerPower qLo qHi (4987749/16777216:ℚ) (1462236079745,1462236079766) (by decide +kernel)

private def pw591 := cornerPower qLo qHi (15473509/16777216:ℚ) (8796675044744,8796675044755) (by decide +kernel)

private def pw592 := cornerPower qLo qHi (16522085/16777216:ℚ) (9760049158942,9760049158946) (by decide +kernel)

private def pt143 : CornerPoint qLo qHi := ⟨pw563,pw580,![pw589,pw590,pw591,pw592]⟩

private def gap40Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (5/16:ℚ) pw49.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((5/16:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw49 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110011000 : Fin 3 → ℚ := ![(15826255/16777216:ℚ), (-89127/1048576:ℚ), (-63515/524288:ℚ)]

private def mixed_110011000 : ℚ := (37469/131072:ℚ)

private def form_110011000 : CornerBilinear := cornerBilinearOf 0 shift_110011000 mixed_110011000

private theorem check_110011000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110011000) (cross:=mixed_110011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110011000) (ps:=profiles) box_110011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt132 pt141 pt142 pt143 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw85,pw302,pw41,pw100] (by decide +kernel) (gx:=gap38Cap) (gy:=gap40Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel) hx hy)

private def box_110011001 : RayRectangle := box_11001100.half true true

private def pw593 := cornerPower qLo qHi (7075565/16777216:ℚ) (2545097408420,2545097408446) (by decide +kernel)

private def pw594 := cornerPower qLo qHi (5507347/16777216:ℚ) (1710924616686,1710924616709) (by decide +kernel)

private def pw595 := cornerPower qLo qHi (15993107/16777216:ℚ) (9269435788988,9269435788996) (by decide +kernel)

private def pt144 : CornerPoint qLo qHi := ⟨pw563,pw563,![pw593,pw594,pw595,pw595]⟩

private def gap41Cap : ℚ := cornerBlendUpper qHi (5/16:ℚ) (3/8:ℚ) pw302.cert.values.hi

private theorem gap41 : MomentBlendGap criticalQ ((5/16:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_separated pw302 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110011001 : Fin 3 → ℚ := ![(22760835/16777216:ℚ), (-2498519/2097152:ℚ), (-756973/524288:ℚ)]

private def mixed_110011001 : ℚ := (250761/65536:ℚ)

private def form_110011001 : CornerBilinear := cornerBilinearOf 0 shift_110011001 mixed_110011001

private theorem check_110011001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110011001) (cross:=mixed_110011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110011001) (ps:=profiles) box_110011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt141 pt139 pt143 pt144 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw115,pw141,pw100,pw41] (by decide +kernel) (gx:=gap38Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel) hx hy)

private theorem check_11001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001100 :=
  adaptiveCornerCheck_split box_11001100 true check_110011000 check_110011001

private def box_11001101 : RayRectangle := box_1100110.half false true

private def pw596 := cornerPower qLo qHi (16234197/33554432:ℚ) (3163960716663,3163960716691) (by decide +kernel)

private def pw597 := cornerPower qLo qHi (13125931/33554432:ℚ) (2259112937054,2259112937080) (by decide +kernel)

private def pw598 := cornerPower qLo qHi (29903147/33554432:ℚ) (8331046870547,8331046870560) (by decide +kernel)

private def pw599 := cornerPower qLo qHi (34097451/33554432:ℚ) (10257709461337,10257709461342) (by decide +kernel)

private def pt145 : CornerPoint qLo qHi := ⟨pw7,pw563,![pw596,pw597,pw598,pw599]⟩

private def shift_11001101 : Fin 3 → ℚ := ![(480333/524288:ℚ), (-29883/2097152:ℚ), (-67971/2097152:ℚ)]

private def mixed_11001101 : ℚ := (229/4096:ℚ)

private def form_11001101 : CornerBilinear := cornerBilinearOf 0 shift_11001101 mixed_11001101

private theorem check_11001101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11001101) (cross:=mixed_11001101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11001101) (ps:=profiles) box_11001101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt142 pt144 pt134 pt145 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw85,pw21,pw22] (by decide +kernel) (gx:=gap39Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel) hx hy)

private theorem check_1100110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100110 :=
  adaptiveCornerCheck_split box_1100110 false check_11001100 check_11001101

private def box_1100111 : RayRectangle := box_110011.half true true

private def box_11001110 : RayRectangle := box_1100111.half false false

private def box_110011100 : RayRectangle := box_11001110.half false false

private def pw600 := cornerPower qLo qHi (13129987/33554432:ℚ) (2260219469139,2260219469164) (by decide +kernel)

private def pw601 := cornerPower qLo qHi (9938685/33554432:ℚ) (1453692618361,1453692618383) (by decide +kernel)

private def pw602 := cornerPower qLo qHi (33007357/33554432:ℚ) (9742821121606,9742821121610) (by decide +kernel)

private def pw603 := cornerPower qLo qHi (30910205/33554432:ℚ) (8780095645390,8780095645401) (by decide +kernel)

private def pt146 : CornerPoint qLo qHi := ⟨pw580,pw563,![pw600,pw601,pw602,pw603]⟩

private def pw604 := cornerPower qLo qHi (7887515/16777216:ℚ) (3023301576610,3023301576637) (by decide +kernel)

private def pw605 := cornerPower qLo qHi (5743973/16777216:ℚ) (1828891994795,1828891994819) (by decide +kernel)

private def pw606 := cornerPower qLo qHi (17278309/16777216:ℚ) (10477506659607,10477506659613) (by decide +kernel)

private def pw607 := cornerPower qLo qHi (14132581/16777216:ℚ) (7619435720062,7619435720079) (by decide +kernel)

private def pt147 : CornerPoint qLo qHi := ⟨pw580,pw7,![pw604,pw605,pw606,pw607]⟩

private def shift_110011100 : Fin 3 → ℚ := ![(8991109/8388608:ℚ), (-57849/262144:ℚ), (-1738851/2097152:ℚ)]

private def mixed_110011100 : ℚ := (14887/8192:ℚ)

private def form_110011100 : CornerBilinear := cornerBilinearOf 0 shift_110011100 mixed_110011100

private theorem check_110011100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110011100) (cross:=mixed_110011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110011100) (ps:=profiles) box_110011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt139 pt140 pt146 pt147 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw141,pw34,pw40] (by decide +kernel) (gx:=gap40Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel) hx hy)

private def box_110011101 : RayRectangle := box_11001110.half false true

private def pw608 := cornerPower qLo qHi (8366523/16777216:ℚ) (3319434748853,3319434748880) (by decide +kernel)

private def pw609 := cornerPower qLo qHi (6313541/16777216:ℚ) (2124553121523,2124553121548) (by decide +kernel)

private def pw610 := cornerPower qLo qHi (16799301/16777216:ℚ) (10020871979792,10020871979795) (by decide +kernel)

private def pw611 := cornerPower qLo qHi (14702149/16777216:ℚ) (8111846324440,8111846324455) (by decide +kernel)

private def pt148 : CornerPoint qLo qHi := ⟨pw563,pw7,![pw608,pw609,pw610,pw611]⟩

private def shift_110011101 : Fin 3 → ℚ := ![(8817489/8388608:ℚ), (-40487/262144:ℚ), (-431763/1048576:ℚ)]

private def mixed_110011101 : ℚ := (63127/131072:ℚ)

private def form_110011101 : CornerBilinear := cornerBilinearOf 0 shift_110011101 mixed_110011101

private theorem check_110011101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110011101) (cross:=mixed_110011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110011101) (ps:=profiles) box_110011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt146 pt147 pt144 pt148 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw85,pw100,pw21] (by decide +kernel) (gx:=gap41Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel) hx hy)

private theorem check_11001110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001110 :=
  adaptiveCornerCheck_split box_11001110 false check_110011100 check_110011101

private def box_11001111 : RayRectangle := box_1100111.half false true

private def box_110011110 : RayRectangle := box_11001111.half true false

private def pw612 := cornerPower qLo qHi (7/16:ℚ) (2697513854924,2697513854951) (by decide +kernel)

private def pw613 := cornerPower qLo qHi (15234427/33554432:ℚ) (2860741972296,2860741972323) (by decide +kernel)

private def pw614 := cornerPower qLo qHi (12028549/33554432:ℚ) (1967166487587,1967166487612) (by decide +kernel)

private def pw615 := cornerPower qLo qHi (33000069/33554432:ℚ) (9739411758276,9739411758281) (by decide +kernel)

private def pw616 := cornerPower qLo qHi (30902917/33554432:ℚ) (8776814732004,8776814732014) (by decide +kernel)

private def pt149 : CornerPoint qLo qHi := ⟨pw563,pw612,![pw613,pw614,pw615,pw616]⟩

private def pw617 := cornerPower qLo qHi (4320441/8388608:ℚ) (3493609169591,3493609169618) (by decide +kernel)

private def pw618 := cornerPower qLo qHi (3543879/8388608:ℚ) (2552052320347,2552052320374) (by decide +kernel)

private def pw619 := cornerPower qLo qHi (7738183/8388608:ℚ) (8799249482650,8799249482660) (by decide +kernel)

private def pw620 := cornerPower qLo qHi (8262471/8388608:ℚ) (9762724248638,9762724248643) (by decide +kernel)

private def pt150 : CornerPoint qLo qHi := ⟨pw7,pw612,![pw617,pw618,pw619,pw620]⟩

private def gap42Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (7/16:ℚ) pw93.cert.values.hi

private theorem gap42 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((7/16:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_separated pw93 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw621 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def shift_110011110 : Fin 3 → ℚ := ![(16018209/16777216:ℚ), (-200295/2097152:ℚ), (-141911/1048576:ℚ)]

private def mixed_110011110 : ℚ := (17865/65536:ℚ)

private def form_110011110 : CornerBilinear := cornerBilinearOf 0 shift_110011110 mixed_110011110

private theorem check_110011110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110011110) (cross:=mixed_110011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110011110) (ps:=profiles) box_110011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt144 pt149 pt145 pt150 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw621,pw115,pw41,pw100] (by decide +kernel) (gx:=gap39Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel) hx hy)

private def box_110011111 : RayRectangle := box_11001111.half true true

private def pw622 := cornerPower qLo qHi (4581487/8388608:ℚ) (3834039610447,3834039610474) (by decide +kernel)

private def pw623 := cornerPower qLo qHi (3807121/8388608:ℚ) (2858973380004,2858973380031) (by decide +kernel)

private def pw624 := cornerPower qLo qHi (8001425/8388608:ℚ) (9278387571465,9278387571473) (by decide +kernel)

private def pt151 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw622,pw623,pw624,pw624]⟩

private def gap43Cap : ℚ := cornerBlendUpper qHi (7/16:ℚ) (1/2:ℚ) pw115.cert.values.hi

private theorem gap43 : MomentBlendGap criticalQ ((7/16:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_separated pw115 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110011111 : Fin 3 → ℚ := ![(6929567/4194304:ℚ), (-1565615/1048576:ℚ), (-453337/262144:ℚ)]

private def mixed_110011111 : ℚ := (454435/131072:ℚ)

private def form_110011111 : CornerBilinear := cornerBilinearOf 0 shift_110011111 mixed_110011111

private theorem check_110011111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110011111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110011111) (cross:=mixed_110011111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110011111) (ps:=profiles) box_110011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt149 pt148 pt150 pt151 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw69,pw75,pw100,pw41] (by decide +kernel) (gx:=gap39Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel) hx hy)

private theorem check_11001111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001111 :=
  adaptiveCornerCheck_split box_11001111 true check_110011110 check_110011111

private theorem check_1100111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100111 :=
  adaptiveCornerCheck_split box_1100111 false check_11001110 check_11001111

private theorem check_110011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110011 :=
  adaptiveCornerCheck_split box_110011 true check_1100110 check_1100111

private theorem check_11001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001 :=
  adaptiveCornerCheck_split box_11001 false check_110010 check_110011

private theorem check_1100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100 :=
  adaptiveCornerCheck_split box_1100 true check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half false true

private def box_11010 : RayRectangle := box_1101.half true false

private def pw625 := cornerPower qLo qHi (22329637/33554432:ℚ) (5244094270508,5244094270534) (by decide +kernel)

private def pw626 := cornerPower qLo qHi (19613403/33554432:ℚ) (4269643311953,4269643311981) (by decide +kernel)

private def pw627 := cornerPower qLo qHi (44779227/33554432:ℚ) (15799310016479,15799310016531) (by decide +kernel)

private def pt152 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw625,pw626,pw626,pw627]⟩

private def pw628 := cornerPower (2-qHi) (2-qLo) (32/47:ℚ) (8525313722457,8525313722495) (by decide +kernel)

private def shift_11010 : Fin 3 → ℚ := ![(3801759/4194304:ℚ), (25835/2097152:ℚ), (-161275/4194304:ℚ)]

private def mixed_11010 : ℚ := (83329/2097152:ℚ)

private def form_11010 : CornerBilinear := cornerBilinearOf 0 shift_11010 mixed_11010

private theorem check_11010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11010) (cross:=mixed_11010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11010) (ps:=profiles) box_11010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt68 pt134 pt69 pt152 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw39,pw35,pw628] (by decide +kernel) (gx:=gap27Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_11011 : RayRectangle := box_1101.half true true

private def box_110110 : RayRectangle := box_11011.half false false

private def pw629 := cornerPower qLo qHi (4565277/8388608:ℚ) (3812561193776,3812561193803) (by decide +kernel)

private def pw630 := cornerPower qLo qHi (3823331/8388608:ℚ) (2878291089183,2878291089211) (by decide +kernel)

private def pw631 := cornerPower qLo qHi (5920483/8388608:ℚ) (5756297712893,5756297712917) (by decide +kernel)

private def pw632 := cornerPower qLo qHi (10114787/8388608:ℚ) (13452558714579,13452558714609) (by decide +kernel)

private def pt153 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw629,pw630,pw631,pw632]⟩

private def pw633 := cornerPower qLo qHi (11214245/16777216:ℚ) (5280937636004,5280937636030) (by decide +kernel)

private def pw634 := cornerPower qLo qHi (9757275/16777216:ℚ) (4235586313992,4235586314020) (by decide +kernel)

private def pw635 := cornerPower qLo qHi (13951579/16777216:ℚ) (7465346984082,7465346984100) (by decide +kernel)

private def pw636 := cornerPower qLo qHi (18145883/16777216:ℚ) (11323507871295,11323507871307) (by decide +kernel)

private def pt154 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw633,pw634,pw635,pw636]⟩

private def gap44Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw16.cert.values.hi

private theorem gap44 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110110 : Fin 3 → ℚ := ![(3794081/4194304:ℚ), (15013/2097152:ℚ), (-32841/2097152:ℚ)]

private def mixed_110110 : ℚ := (7717/262144:ℚ)

private def form_110110 : CornerBilinear := cornerBilinearOf 0 shift_110110 mixed_110110

private theorem check_110110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110110) (cross:=mixed_110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110110) (ps:=profiles) box_110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt134 pt151 pt153 pt154 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw39,pw21,pw20] (by decide +kernel) (gx:=gap44Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private def box_110111 : RayRectangle := box_11011.half false true

private def pw637 := cornerPower qLo qHi (13241431/16777216:ℚ) (6872103161670,6872103161690) (by decide +kernel)

private def pw638 := cornerPower qLo qHi (11924393/16777216:ℚ) (5820710916384,5820710916408) (by decide +kernel)

private def pw639 := cornerPower qLo qHi (20313001/16777216:ℚ) (13540596073967,13540596073997) (by decide +kernel)

private def pt155 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw637,pw638,pw638,pw639]⟩

private def gap45Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw18.cert.values.hi

private theorem gap45 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110111 : Fin 3 → ℚ := ![(3732887/4194304:ℚ), (55809/2097152:ℚ), (-15549/4194304:ℚ)]

private def mixed_110111 : ℚ := (14157/1048576:ℚ)

private def form_110111 : CornerBilinear := cornerBilinearOf 0 shift_110111 mixed_110111

private theorem check_110111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110111) (cross:=mixed_110111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110111) (ps:=profiles) box_110111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt153 pt154 pt152 pt155 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw19,pw33,pw35,pw303] (by decide +kernel) (gx:=gap45Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private theorem check_11011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11011 :=
  adaptiveCornerCheck_split box_11011 false check_110110 check_110111

private theorem check_1101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1101 :=
  adaptiveCornerCheck_split box_1101 true check_11010 check_11011

private theorem check_110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110 :=
  adaptiveCornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half true true

private def box_1110 : RayRectangle := box_111.half false false

private def box_11100 : RayRectangle := box_1110.half false false

private def box_111000 : RayRectangle := box_11100.half false false

private def pw640 := cornerPower qLo qHi (11423259/16777216:ℚ) (5437789755972,5437789755997) (by decide +kernel)

private def pw641 := cornerPower qLo qHi (7451109/16777216:ℚ) (2762500315028,2762500315055) (by decide +kernel)

private def pw642 := cornerPower qLo qHi (22131173/16777216:ℚ) (15511238686054,15511238686103) (by decide +kernel)

private def pt156 : CornerPoint qLo qHi := ⟨pw17,pw0,![pw640,pw641,pw642,pw641]⟩

private def shift_111000 : Fin 3 → ℚ := ![(14851963/16777216:ℚ), (-215785/2097152:ℚ), (-1014447/8388608:ℚ)]

private def mixed_111000 : ℚ := (98891/1048576:ℚ)

private def form_111000 : CornerBilinear := cornerBilinearOf 0 shift_111000 mixed_111000

private theorem check_111000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111000) (cross:=mixed_111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111000) (ps:=profiles) box_111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt105 pt107 pt136 pt156 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw75,pw61,pw18] (by decide +kernel) (gx:=gap18Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private def box_111001 : RayRectangle := box_11100.half false true

private def pw643 := cornerPower qLo qHi (24933299/33554432:ℚ) (6245786780076,6245786780099) (by decide +kernel)

private def pw644 := cornerPower qLo qHi (17009741/33554432:ℚ) (3406852584316,3406852584344) (by decide +kernel)

private def pw645 := cornerPower qLo qHi (42175565/33554432:ℚ) (14368262010812,14368262010851) (by decide +kernel)

private def pt157 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw643,pw644,pw645,pw644]⟩

private def shift_111001 : Fin 3 → ℚ := ![(14263189/16777216:ℚ), (372989/2097152:ℚ), (-734247/8388608:ℚ)]

private def mixed_111001 : ℚ := (-181309/1048576:ℚ)

private def form_111001 : CornerBilinear := cornerBilinearOf 0 shift_111001 mixed_111001

private theorem check_111001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111001) (cross:=mixed_111001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111001) (ps:=profiles) box_111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt136 pt156 pt140 pt157 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw621,pw303,pw19] (by decide +kernel) (gx:=gap25Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private theorem check_11100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11100 :=
  adaptiveCornerCheck_split box_11100 false check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half false true

private def box_111010 : RayRectangle := box_11101.half true false

private def box_1110100 : RayRectangle := box_111010.half false false

private def pw646 := cornerPower qLo qHi (10168623/16777216:ℚ) (4522073544970,4522073544997) (by decide +kernel)

private def pw647 := cornerPower qLo qHi (6608593/16777216:ℚ) (2284056864947,2284056864973) (by decide +kernel)

private def pw648 := cornerPower qLo qHi (19191505/16777216:ℚ) (12374982500763,12374982500784) (by decide +kernel)

private def pw649 := cornerPower qLo qHi (10802897/16777216:ℚ) (4977226526389,4977226526415) (by decide +kernel)

private def pt158 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw646,pw647,pw648,pw649]⟩

private def pw650 := cornerPower qLo qHi (700571/1048576:ℚ) (5277124888757,5277124888782) (by decide +kernel)

private def pw651 := cornerPower qLo qHi (479077/1048576:ℚ) (2889377781076,2889377781103) (by decide +kernel)

private def pw652 := cornerPower qLo qHi (1134437/1048576:ℚ) (11328561386012,11328561386025) (by decide +kernel)

private def pw653 := cornerPower qLo qHi (741221/1048576:ℚ) (5770612540685,5770612540710) (by decide +kernel)

private def pt159 : CornerPoint qLo qHi := ⟨pw563,pw3,![pw650,pw651,pw652,pw653]⟩

private def shift_1110100 : Fin 3 → ℚ := ![(5247723/8388608:ℚ), (300443/262144:ℚ), (56031/262144:ℚ)]

private def mixed_1110100 : ℚ := (-397903/262144:ℚ)

private def form_1110100 : CornerBilinear := cornerBilinearOf 0 shift_1110100 mixed_1110100

private theorem check_1110100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110100) (cross:=mixed_1110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110100) (ps:=profiles) box_1110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt140 pt158 pt148 pt159 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw75,pw70,pw165] (by decide +kernel) (gx:=gap38Cap) (gy:=gap44Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel) hx hy)

private def box_1110101 : RayRectangle := box_111010.half false true

private def box_11101010 : RayRectangle := box_1110101.half true false

private def box_111010100 : RayRectangle := box_11101010.half false false

private def pw654 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw655 := cornerPower qLo qHi (4901961/8388608:ℚ) (4267725445758,4267725445786) (by decide +kernel)

private def pw656 := cornerPower qLo qHi (3486647/8388608:ℚ) (2487038191295,2487038191321) (by decide +kernel)

private def pw657 := cornerPower qLo qHi (8729527/8388608:ℚ) (10651754264237,10651754264244) (by decide +kernel)

private def pw658 := cornerPower qLo qHi (6632375/8388608:ℚ) (6891294587682,6891294587702) (by decide +kernel)

private def pt160 : CornerPoint qLo qHi := ⟨pw563,pw654,![pw655,pw656,pw657,pw658]⟩

private def pw659 := cornerPower qLo qHi (17389913/33554432:ℚ) (3528324495286,3528324495314) (by decide +kernel)

private def pw660 := cornerPower qLo qHi (14067367/33554432:ℚ) (2521261518992,2521261519018) (by decide +kernel)

private def pw661 := cornerPower qLo qHi (32941735/33554432:ℚ) (9712138691409,9712138691414) (by decide +kernel)

private def pw662 := cornerPower qLo qHi (30844583/33554432:ℚ) (8750570232190,8750570232201) (by decide +kernel)

private def pt161 : CornerPoint qLo qHi := ⟨pw612,pw7,![pw659,pw660,pw661,pw662]⟩

private def pw663 := cornerPower qLo qHi (4986213/8388608:ℚ) (4384567295539,4384567295567) (by decide +kernel)

private def pw664 := cornerPower qLo qHi (3926683/8388608:ℚ) (3002581677827,3002581677854) (by decide +kernel)

private def pw665 := cornerPower qLo qHi (8645275/8388608:ℚ) (10489274115282,10489274115288) (by decide +kernel)

private def pw666 := cornerPower qLo qHi (7072411/8388608:ℚ) (7629898502873,7629898502890) (by decide +kernel)

private def pt162 : CornerPoint qLo qHi := ⟨pw612,pw654,![pw663,pw664,pw665,pw666]⟩

private def gap46Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw16.cert.values.hi

private theorem gap46 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111010100 : Fin 3 → ℚ := ![(5790295/4194304:ℚ), (-887727/1048576:ℚ), (-84275/65536:ℚ)]

private def mixed_111010100 : ℚ := (319859/131072:ℚ)

private def form_111010100 : CornerBilinear := cornerBilinearOf 0 shift_111010100 mixed_111010100

private theorem check_111010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010100) (cross:=mixed_111010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010100) (ps:=profiles) box_111010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt148 pt160 pt161 pt162 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw237,pw75,pw34,pw40] (by decide +kernel) (gx:=gap42Cap) (gy:=gap46Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel) hx hy)

private def box_111010101 : RayRectangle := box_11101010.half false true

private def pw667 := cornerPower qLo qHi (20825391/33554432:ℚ) (4695310908465,4695310908492) (by decide +kernel)

private def pw668 := cornerPower qLo qHi (16923345/33554432:ℚ) (3379466990796,3379466990823) (by decide +kernel)

private def pw669 := cornerPower qLo qHi (33700561/33554432:ℚ) (10069112724059,10069112724062) (by decide +kernel)

private def pw670 := cornerPower qLo qHi (29506257/33554432:ℚ) (8156472890960,8156472890974) (by decide +kernel)

private def pt163 : CornerPoint qLo qHi := ⟨pw7,pw654,![pw667,pw668,pw669,pw670]⟩

private def shift_111010101 : Fin 3 → ℚ := ![(2214149/2097152:ℚ), (-109443/1048576:ℚ), (-846259/2097152:ℚ)]

private def mixed_111010101 : ℚ := (6937/16384:ℚ)

private def form_111010101 : CornerBilinear := cornerBilinearOf 0 shift_111010101 mixed_111010101

private theorem check_111010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010101) (cross:=mixed_111010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010101) (ps:=profiles) box_111010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt161 pt162 pt151 pt163 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw237,pw621,pw100,pw21] (by decide +kernel) (gx:=gap43Cap) (gy:=gap46Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel) hx hy)

private theorem check_11101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11101010 :=
  adaptiveCornerCheck_split box_11101010 false check_111010100 check_111010101

private def box_11101011 : RayRectangle := box_1110101.half true true

private def pw671 := cornerPower qLo qHi (11888845/16777216:ℚ) (5793232296220,5793232296244) (by decide +kernel)

private def pw672 := cornerPower qLo qHi (9082675/16777216:ℚ) (3780922636286,3780922636314) (by decide +kernel)

private def pw673 := cornerPower qLo qHi (17471283/16777216:ℚ) (10663581937565,10663581937573) (by decide +kernel)

private def pw674 := cornerPower qLo qHi (13276979/16777216:ℚ) (6901366890095,6901366890115) (by decide +kernel)

private def pt164 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw671,pw672,pw673,pw674]⟩

private def gap47Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw237.cert.values.hi

private theorem gap47 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentBlendGap_rational_separated pw237 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11101011 : Fin 3 → ℚ := ![(1593261/2097152:ℚ), (49655/65536:ℚ), (-287663/2097152:ℚ)]

private def mixed_11101011 : ℚ := (-141871/262144:ℚ)

private def form_11101011 : CornerBilinear := cornerBilinearOf 0 shift_11101011 mixed_11101011

private theorem check_11101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101011) (cross:=mixed_11101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101011) (ps:=profiles) box_11101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt160 pt159 pt163 pt164 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw33,pw69,pw22,pw165] (by decide +kernel) (gx:=gap39Cap) (gy:=gap47Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel) hx hy)

private theorem check_1110101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1110101 :=
  adaptiveCornerCheck_split box_1110101 true check_11101010 check_11101011

private theorem check_111010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111010 :=
  adaptiveCornerCheck_split box_111010 false check_1110100 check_1110101

private def box_111011 : RayRectangle := box_11101.half true true

private def pw675 := cornerPower qLo qHi (29033459/33554432:ℚ) (7950296856313,7950296856328) (by decide +kernel)

private def pw676 := cornerPower qLo qHi (21298189/33554432:ℚ) (4865382255831,4865382255857) (by decide +kernel)

private def pw677 := cornerPower qLo qHi (38075405/33554432:ℚ) (12218163875317,12218163875336) (by decide +kernel)

private def pt165 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw675,pw676,pw677,pw676]⟩

private def pw678 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (by decide +kernel)

private def shift_111011 : Fin 3 → ℚ := ![(11689425/16777216:ℚ), (170813/262144:ℚ), (257967/4194304:ℚ)]

private def mixed_111011 : ℚ := (-164929/262144:ℚ)

private def form_111011 : CornerBilinear := cornerBilinearOf 0 shift_111011 mixed_111011

private theorem check_111011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111011) (cross:=mixed_111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111011) (ps:=profiles) box_111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt158 pt157 pt164 pt165 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw50,pw99,pw678,pw19] (by decide +kernel) (gx:=gap26Cap) (gy:=gap45Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel) hx hy)

private theorem check_11101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11101 :=
  adaptiveCornerCheck_split box_11101 true check_111010 check_111011

private theorem check_1110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1110 :=
  adaptiveCornerCheck_split box_1110 false check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def box_111100 : RayRectangle := box_11110.half false false

private def box_1111000 : RayRectangle := box_111100.half true false

private def box_11110000 : RayRectangle := box_1111000.half false false

private def pw679 := cornerPower qLo qHi (5095935/8388608:ℚ) (4538470061343,4538470061370) (by decide +kernel)

private def pw680 := cornerPower qLo qHi (4341249/8388608:ℚ) (3520315025341,3520315025369) (by decide +kernel)

private def pw681 := cornerPower qLo qHi (7486977/8388608:ℚ) (8350820733028,8350820733041) (by decide +kernel)

private def pw682 := cornerPower qLo qHi (8535553/8388608:ℚ) (10279060250778,10279060250783) (by decide +kernel)

private def pt166 : CornerPoint qLo qHi := ⟨pw654,pw7,![pw679,pw680,pw681,pw682]⟩

private def pw683 := cornerPower qLo qHi (11228575/16777216:ℚ) (5291637258045,5291637258071) (by decide +kernel)

private def pw684 := cornerPower qLo qHi (9742945/16777216:ℚ) (4225731157093,4225731157121) (by decide +kernel)

private def pw685 := cornerPower qLo qHi (16034401/16777216:ℚ) (9307398230297,9307398230305) (by decide +kernel)

private def pt167 : CornerPoint qLo qHi := ⟨pw654,pw654,![pw683,pw684,pw685,pw685]⟩

private def shift_11110000 : Fin 3 → ℚ := ![(734273/524288:ℚ), (-416193/524288:ℚ), (-2106423/2097152:ℚ)]

private def mixed_11110000 : ℚ := (426033/262144:ℚ)

private def form_11110000 : CornerBilinear := cornerBilinearOf 0 shift_11110000 mixed_11110000

private theorem check_11110000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11110000) (cross:=mixed_11110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11110000) (ps:=profiles) box_11110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt151 pt163 pt166 pt167 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw39,pw100,pw100] (by decide +kernel) (gx:=gap46Cap) (gy:=gap46Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel) hx hy)

private def box_11110001 : RayRectangle := box_1111000.half false true

private def pw686 := cornerPower qLo qHi (12248913/16777216:ℚ) (6073775073850,6073775073873) (by decide +kernel)

private def pw687 := cornerPower qLo qHi (10819759/16777216:ℚ) (4989545468872,4989545468899) (by decide +kernel)

private def pw688 := cornerPower qLo qHi (15014063/16777216:ℚ) (8386301538843,8386301538856) (by decide +kernel)

private def pw689 := cornerPower qLo qHi (17111215/16777216:ℚ) (10317364841193,10317364841198) (by decide +kernel)

private def pt168 : CornerPoint qLo qHi := ⟨pw3,pw654,![pw686,pw687,pw688,pw689]⟩

private def shift_11110001 : Fin 3 → ℚ := ![(7496173/8388608:ℚ), (18053/1048576:ℚ), (843/524288:ℚ)]

private def mixed_11110001 : ℚ := (2037/131072:ℚ)

private def form_11110001 : CornerBilinear := cornerBilinearOf 0 shift_11110001 mixed_11110001

private theorem check_11110001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11110001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11110001) (cross:=mixed_11110001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11110001) (ps:=profiles) box_11110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt166 pt167 pt154 pt168 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw99,pw21,pw22] (by decide +kernel) (gx:=gap47Cap) (gy:=gap46Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel) hx hy)

private theorem check_1111000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111000 :=
  adaptiveCornerCheck_split box_1111000 false check_11110000 check_11110001

private def box_1111001 : RayRectangle := box_111100.half true true

private def box_11110010 : RayRectangle := box_1111001.half false false

private def box_111100100 : RayRectangle := box_11110010.half true false

private def pw690 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (by decide +kernel)

private def pw691 := cornerPower qLo qHi (5508117/8388608:ℚ) (5133911312762,5133911312788) (by decide +kernel)

private def pw692 := cornerPower qLo qHi (4453355/8388608:ℚ) (3665483061375,3665483061403) (by decide +kernel)

private def pw693 := cornerPower qLo qHi (8647659/8388608:ℚ) (10493858983844,10493858983850) (by decide +kernel)

private def pw694 := cornerPower qLo qHi (7074795/8388608:ℚ) (7633975302117,7633975302133) (by decide +kernel)

private def pt169 : CornerPoint qLo qHi := ⟨pw7,pw690,![pw691,pw692,pw693,pw694]⟩

private def pw695 := cornerPower qLo qHi (23799965/33554432:ℚ) (5801836425961,5801836425985) (by decide +kernel)

private def pw696 := cornerPower qLo qHi (20240227/33554432:ℚ) (4487929538798,4487929538825) (by decide +kernel)

private def pw697 := cornerPower qLo qHi (32823139/33554432:ℚ) (9656778234589,9656778234594) (by decide +kernel)

private def pw698 := cornerPower qLo qHi (30725987/33554432:ℚ) (8697303316364,8697303316376) (by decide +kernel)

private def pt170 : CornerPoint qLo qHi := ⟨pw654,pw690,![pw695,pw696,pw697,pw698]⟩

private def gap48Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (11/16:ℚ) pw237.cert.values.hi

private theorem gap48 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((11/16:ℚ):ℝ) (gap48Cap:ℝ) :=
  momentBlendGap_rational_separated pw237 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111100100 : Fin 3 → ℚ := ![(9120111/16777216:ℚ), (1822773/2097152:ℚ), (384451/1048576:ℚ)]

private def mixed_111100100 : ℚ := (-67869/65536:ℚ)

private def form_111100100 : CornerBilinear := cornerBilinearOf 0 shift_111100100 mixed_111100100

private theorem check_111100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111100100) (cross:=mixed_111100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111100100) (ps:=profiles) box_111100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt163 pt169 pt167 pt170 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw33,pw237,pw100,pw21] (by decide +kernel) (gx:=gap46Cap) (gy:=gap48Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel) hx hy)

private def box_111100101 : RayRectangle := box_11110010.half true true

private def pw699 := cornerPower qLo qHi (12434497/16777216:ℚ) (6220274850948,6220274850971) (by decide +kernel)

private def pw700 := cornerPower qLo qHi (10634175/16777216:ℚ) (4854582858634,4854582858660) (by decide +kernel)

private def pw701 := cornerPower qLo qHi (16925631/16777216:ℚ) (10140571651522,10140571651526) (by decide +kernel)

private def pw702 := cornerPower qLo qHi (14828479/16777216:ℚ) (8222598733924,8222598733938) (by decide +kernel)

private def pt171 : CornerPoint qLo qHi := ⟨pw654,pw3,![pw699,pw700,pw701,pw702]⟩

private def gap49Cap : ℚ := cornerBlendUpper qHi (11/16:ℚ) (3/4:ℚ) pw95.cert.values.hi

private theorem gap49 : MomentBlendGap criticalQ ((11/16:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap49Cap:ℝ) :=
  momentBlendGap_rational_separated pw95 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111100101 : Fin 3 → ℚ := ![(25382335/8388608:ℚ), (-1777117/524288:ℚ), (-1700709/524288:ℚ)]

private def mixed_111100101 : ℚ := (676193/131072:ℚ)

private def form_111100101 : CornerBilinear := cornerBilinearOf 0 shift_111100101 mixed_111100101

private theorem check_111100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111100101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111100101) (cross:=mixed_111100101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111100101) (ps:=profiles) box_111100101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt169 pt164 pt170 pt171 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw99,pw34,pw40] (by decide +kernel) (gx:=gap46Cap) (gy:=gap49Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel) hx hy)

private theorem check_11110010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11110010 :=
  adaptiveCornerCheck_split box_11110010 true check_111100100 check_111100101

private def box_11110011 : RayRectangle := box_1111001.half false true

private def pw703 := cornerPower qLo qHi (13279309/16777216:ℚ) (6903286588705,6903286588726) (by decide +kernel)

private def pw704 := cornerPower qLo qHi (11886515/16777216:ℚ) (5791432881392,5791432881416) (by decide +kernel)

private def pw705 := cornerPower qLo qHi (16080819/16777216:ℚ) (9350139595294,9350139595301) (by decide +kernel)

private def pt172 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw703,pw704,pw705,pw705]⟩

private def shift_11110011 : Fin 3 → ℚ := ![(12679483/8388608:ℚ), (-53087/65536:ℚ), (-32343/32768:ℚ)]

private def mixed_11110011 : ℚ := (87763/65536:ℚ)

private def form_11110011 : CornerBilinear := cornerBilinearOf 0 shift_11110011 mixed_11110011

private theorem check_11110011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11110011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11110011) (cross:=mixed_11110011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11110011) (ps:=profiles) box_11110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt167 pt171 pt168 pt172 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw19,pw33,pw100,pw100] (by decide +kernel) (gx:=gap47Cap) (gy:=gap47Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel) hx hy)

private theorem check_1111001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111001 :=
  adaptiveCornerCheck_split box_1111001 false check_11110010 check_11110011

private theorem check_111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111100 :=
  adaptiveCornerCheck_split box_111100 true check_1111000 check_1111001

private def box_111101 : RayRectangle := box_11110.half false true

private def pw706 := cornerPower qLo qHi (15302889/16777216:ℚ) (8643434523386,8643434523398) (by decide +kernel)

private def pw707 := cornerPower qLo qHi (14057239/16777216:ℚ) (7555155217676,7555155217693) (by decide +kernel)

private def pw708 := cornerPower qLo qHi (18251543/16777216:ℚ) (11428189599950,11428189599964) (by decide +kernel)

private def pt173 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw706,pw707,pw707,pw708]⟩

private def shift_111101 : Fin 3 → ℚ := ![(7407685/8388608:ℚ), (31377/1048576:ℚ), (10635/1048576:ℚ)]

private def mixed_111101 : ℚ := (1803/262144:ℚ)

private def form_111101 : CornerBilinear := cornerBilinearOf 0 shift_111101 mixed_111101

private theorem check_111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111101) (cross:=mixed_111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111101) (ps:=profiles) box_111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt154 pt172 pt155 pt173 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw40,pw35,pw21,pw20] (by decide +kernel) (gx:=gap45Cap) (gy:=gap44Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel) hx hy)

private theorem check_11110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11110 :=
  adaptiveCornerCheck_split box_11110 false check_111100 check_111101

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half false false

private def box_1111100 : RayRectangle := box_111110.half false false

private def pw709 := cornerPower qLo qHi (31050933/33554432:ℚ) (8843537289762,8843537289772) (by decide +kernel)

private def pw710 := cornerPower qLo qHi (23475019/33554432:ℚ) (5676787979736,5676787979760) (by decide +kernel)

private def pw711 := cornerPower qLo qHi (36057931/33554432:ℚ) (11208087769491,11208087769502) (by decide +kernel)

private def pt174 : CornerPoint qLo qHi := ⟨pw654,pw0,![pw709,pw710,pw711,pw710]⟩

private def shift_1111100 : Fin 3 → ℚ := ![(2018009/16777216:ℚ), (1892179/1048576:ℚ), (2643215/4194304:ℚ)]

private def mixed_1111100 : ℚ := (-463085/262144:ℚ)

private def form_1111100 : CornerBilinear := cornerBilinearOf 0 shift_1111100 mixed_1111100

private theorem check_1111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111100) (cross:=mixed_1111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111100) (ps:=profiles) box_1111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt164 pt165 pt171 pt174 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw40,pw33,pw70,pw165] (by decide +kernel) (gx:=gap46Cap) (gy:=gap45Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel) hx hy)

private def box_1111101 : RayRectangle := box_111110.half false true

private def box_11111010 : RayRectangle := box_1111101.half true false

private def box_111110100 : RayRectangle := box_11111010.half true false

private def pw712 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw713 := cornerPower qLo qHi (6552787/8388608:ℚ) (6760686874071,6760686874092) (by decide +kernel)

private def pw714 := cornerPower qLo qHi (5505837/8388608:ℚ) (5130543511476,5130543511502) (by decide +kernel)

private def pw715 := cornerPower qLo qHi (8651565/8388608:ℚ) (10501372535303,10501372535309) (by decide +kernel)

private def pw716 := cornerPower qLo qHi (7078701/8388608:ℚ) (7640656560066,7640656560083) (by decide +kernel)

private def pt175 : CornerPoint qLo qHi := ⟨pw654,pw712,![pw713,pw714,pw715,pw716]⟩

private def pw717 := cornerPower qLo qHi (27812797/33554432:ℚ) (7427065837971,7427065837989) (by decide +kernel)

private def pw718 := cornerPower qLo qHi (24616003/33554432:ℚ) (6120279579107,6120279579131) (by decide +kernel)

private def pw719 := cornerPower qLo qHi (33004611/33554432:ℚ) (9741536477185,9741536477189) (by decide +kernel)

private def pw720 := cornerPower qLo qHi (30907459/33554432:ℚ) (8778859397393,8778859397403) (by decide +kernel)

private def pt176 : CornerPoint qLo qHi := ⟨pw3,pw712,![pw717,pw718,pw719,pw720]⟩

private def gap50Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (13/16:ℚ) pw18.cert.values.hi

private theorem gap50 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((13/16:ℚ):ℝ) (gap50Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111110100 : Fin 3 → ℚ := ![(10870345/8388608:ℚ), (-162043/524288:ℚ), (-733453/1048576:ℚ)]

private def mixed_111110100 : ℚ := (87975/131072:ℚ)

private def form_111110100 : CornerBilinear := cornerBilinearOf 0 shift_111110100 mixed_111110100

private theorem check_111110100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111110100) (cross:=mixed_111110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111110100) (ps:=profiles) box_111110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt171 pt175 pt172 pt176 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw35,pw18,pw34,pw21] (by decide +kernel) (gx:=gap47Cap) (gy:=gap50Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) hp (by decide +kernel) hx hy)

private def box_111110101 : RayRectangle := box_11111010.half true true

private def pw721 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw722 := cornerPower qLo qHi (27953301/33554432:ℚ) (7486621226006,7486621226023) (by decide +kernel)

private def pw723 := cornerPower qLo qHi (22378347/33554432:ℚ) (5262237010017,5262237010043) (by decide +kernel)

private def pw724 := cornerPower qLo qHi (34961259/33554432:ℚ) (10672624973488,10672624973495) (by decide +kernel)

private def pw725 := cornerPower qLo qHi (26572651/33554432:ℚ) (6909068708083,6909068708103) (by decide +kernel)

private def pt177 : CornerPoint qLo qHi := ⟨pw654,pw721,![pw722,pw723,pw724,pw725]⟩

private def pw726 := cornerPower qLo qHi (14439197/16777216:ℚ) (7883101712369,7883101712384) (by decide +kernel)

private def pw727 := cornerPower qLo qHi (12823779/16777216:ℚ) (6531737770372,6531737770394) (by decide +kernel)

private def pw728 := cornerPower qLo qHi (17018083/16777216:ℚ) (10228503383350,10228503383354) (by decide +kernel)

private def pw729 := cornerPower qLo qHi (14920931/16777216:ℚ) (8304001347507,8304001347520) (by decide +kernel)

private def pt178 : CornerPoint qLo qHi := ⟨pw3,pw721,![pw726,pw727,pw728,pw729]⟩

private def gap51Cap : ℚ := cornerBlendUpper qHi (13/16:ℚ) (7/8:ℚ) pw19.cert.values.hi

private theorem gap51 : MomentBlendGap criticalQ ((13/16:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap51Cap:ℝ) :=
  momentBlendGap_rational_separated pw19 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111110101 : Fin 3 → ℚ := ![(32599221/8388608:ℚ), (-8299725/2097152:ℚ), (-4076357/1048576:ℚ)]

private def mixed_111110101 : ℚ := (169139/32768:ℚ)

private def form_111110101 : CornerBilinear := cornerBilinearOf 0 shift_111110101 mixed_111110101

private theorem check_111110101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111110101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111110101) (cross:=mixed_111110101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111110101) (ps:=profiles) box_111110101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt175 pt177 pt176 pt178 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw50,pw60,pw34,pw40] (by decide +kernel) (gx:=gap47Cap) (gy:=gap51Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) hp (by decide +kernel) hx hy)

private theorem check_11111010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11111010 :=
  adaptiveCornerCheck_split box_11111010 true check_111110100 check_111110101

private def box_11111011 : RayRectangle := box_1111101.half true true

private def pw730 := cornerPower qLo qHi (32132619/33554432:ℚ) (9336771586304,9336771586311) (by decide +kernel)

private def pw731 := cornerPower qLo qHi (26587637/33554432:ℚ) (6915245471575,6915245471596) (by decide +kernel)

private def pw732 := cornerPower qLo qHi (34976245/33554432:ℚ) (10679876732214,10679876732222) (by decide +kernel)

private def pt179 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw730,pw731,pw732,pw731]⟩

private def gap52Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw50.cert.values.hi

private theorem gap52 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap52Cap:ℝ) :=
  momentBlendGap_rational_separated pw50 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11111011 : Fin 3 → ℚ := ![(9652049/16777216:ℚ), (1134105/1048576:ℚ), (-217515/2097152:ℚ)]

private def mixed_11111011 : ℚ := (-156593/262144:ℚ)

private def form_11111011 : CornerBilinear := cornerBilinearOf 0 shift_11111011 mixed_11111011

private theorem check_11111011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111011) (cross:=mixed_11111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111011) (ps:=profiles) box_11111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt177 pt174 pt178 pt179 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw21,pw19,pw22,pw165] (by decide +kernel) (gx:=gap47Cap) (gy:=gap52Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) hp (by decide +kernel) hx hy)

private theorem check_1111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111101 :=
  adaptiveCornerCheck_split box_1111101 true check_11111010 check_11111011

private theorem check_111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111110 :=
  adaptiveCornerCheck_split box_111110 false check_1111100 check_1111101

private def box_111111 : RayRectangle := box_11111.half false true

private def box_1111110 : RayRectangle := box_111111.half true false

private def box_11111100 : RayRectangle := box_1111110.half false false

private def box_111111000 : RayRectangle := box_11111100.half true false

private def pw733 := cornerPower qLo qHi (7146695/8388608:ℚ) (7757306221352,7757306221369) (by decide +kernel)

private def pw734 := cornerPower qLo qHi (6484793/8388608:ℚ) (6649837713390,6649837713412) (by decide +kernel)

private def pw735 := cornerPower qLo qHi (7533369/8388608:ℚ) (8432982627543,8432982627555) (by decide +kernel)

private def pw736 := cornerPower qLo qHi (8581945/8388608:ℚ) (10367749945286,10367749945291) (by decide +kernel)

private def pt180 : CornerPoint qLo qHi := ⟨pw721,pw3,![pw733,pw734,pw735,pw736]⟩

private def pw737 := cornerPower qLo qHi (1850841/2097152:ℚ) (8203490334522,8203490334536) (by decide +kernel)

private def pw738 := cornerPower qLo qHi (1688103/2097152:ℚ) (7090019840094,7090019840113) (by decide +kernel)

private def pw739 := cornerPower qLo qHi (1950247/2097152:ℚ) (8912710957175,8912710957185) (by decide +kernel)

private def pw740 := cornerPower qLo qHi (2081319/2097152:ℚ) (9880603599538,9880603599542) (by decide +kernel)

private def pt181 : CornerPoint qLo qHi := ⟨pw721,pw712,![pw737,pw738,pw739,pw740]⟩

private def gap53Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw18.cert.values.hi

private theorem gap53 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap53Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111111000 : Fin 3 → ℚ := ![(16908967/8388608:ℚ), (-1330523/1048576:ℚ), (-1570621/1048576:ℚ)]

private def mixed_111111000 : ℚ := (227503/131072:ℚ)

private def form_111111000 : CornerBilinear := cornerBilinearOf 0 shift_111111000 mixed_111111000

private theorem check_111111000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111111000) (cross:=mixed_111111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111111000) (ps:=profiles) box_111111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt172 pt176 pt180 pt181 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw165,pw19,pw41,pw100] (by decide +kernel) (gx:=gap53Cap) (gy:=gap50Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) hp (by decide +kernel) hx hy)

private def box_111111001 : RayRectangle := box_11111100.half true true

private def pw741 := cornerPower qLo qHi (30638337/33554432:ℚ) (8658012862907,8658012862919) (by decide +kernel)

private def pw742 := cornerPower qLo qHi (28081919/33554432:ℚ) (7541292248299,7541292248316) (by decide +kernel)

private def pw743 := cornerPower qLo qHi (32276223/33554432:ℚ) (9402993708858,9402993708865) (by decide +kernel)

private def pt182 : CornerPoint qLo qHi := ⟨pw721,pw721,![pw741,pw742,pw743,pw743]⟩

private def shift_111111001 : Fin 3 → ℚ := ![(8398491/8388608:ℚ), (-232815/2097152:ℚ), (-261317/1048576:ℚ)]

private def mixed_111111001 : ℚ := (10179/32768:ℚ)

private def form_111111001 : CornerBilinear := cornerBilinearOf 0 shift_111111001 mixed_111111001

private theorem check_111111001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111111001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111111001) (cross:=mixed_111111001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111111001) (ps:=profiles) box_111111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt176 pt178 pt181 pt182 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw40,pw35,pw100,pw41] (by decide +kernel) (gx:=gap53Cap) (gy:=gap51Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) hp (by decide +kernel) hx hy)

private theorem check_11111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11111100 :=
  adaptiveCornerCheck_split box_11111100 true check_111111000 check_111111001

private def box_11111101 : RayRectangle := box_1111110.half false true

private def pw744 := cornerPower qLo qHi (16328435/16777216:ℚ) (9579360930311,9579360930316) (by decide +kernel)

private def pw745 := cornerPower qLo qHi (15128845/16777216:ℚ) (8488145199157,8488145199170) (by decide +kernel)

private def pw746 := cornerPower qLo qHi (17225997/16777216:ℚ) (10427273312474,10427273312480) (by decide +kernel)

private def pt183 : CornerPoint qLo qHi := ⟨pw0,pw721,![pw744,pw745,pw745,pw746]⟩

private def shift_11111101 : Fin 3 → ℚ := ![(7326147/8388608:ℚ), (18841/524288:ℚ), (10585/524288:ℚ)]

private def mixed_11111101 : ℚ := (465/262144:ℚ)

private def form_11111101 : CornerBilinear := cornerBilinearOf 0 shift_11111101 mixed_11111101

private theorem check_11111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111101) (cross:=mixed_11111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111101) (ps:=profiles) box_11111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt180 pt182 pt173 pt183 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw41,pw165,pw21,pw22] (by decide +kernel) (gx:=gap52Cap) (gy:=gap53Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) hp (by decide +kernel) hx hy)

private theorem check_1111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111110 :=
  adaptiveCornerCheck_split box_1111110 false check_11111100 check_11111101

private def box_1111111 : RayRectangle := box_111111.half true true

private def box_11111110 : RayRectangle := box_1111111.half false false

private def box_111111100 : RayRectangle := box_11111110.half true false

private def pw747 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw748 := cornerPower qLo qHi (30392997/33554432:ℚ) (8548385008714,8548385008726) (by decide +kernel)

private def pw749 := cornerPower qLo qHi (26230107/33554432:ℚ) (6768439182738,6768439182759) (by decide +kernel)

private def pw750 := cornerPower qLo qHi (34618715/33554432:ℚ) (10507363542399,10507363542406) (by decide +kernel)

private def pw751 := cornerPower qLo qHi (28327259/33554432:ℚ) (7645984210360,7645984210377) (by decide +kernel)

private def pt184 : CornerPoint qLo qHi := ⟨pw3,pw747,![pw748,pw749,pw750,pw751]⟩

private def pw752 := cornerPower qLo qHi (31798817/33554432:ℚ) (9183509381132,9183509381140) (by decide +kernel)

private def pw753 := cornerPower qLo qHi (29018591/33554432:ℚ) (7943844905450,7943844905466) (by decide +kernel)

private def pw754 := cornerPower qLo qHi (33212895/33554432:ℚ) (9839154030594,9839154030598) (by decide +kernel)

private def pw755 := cornerPower qLo qHi (31115743/33554432:ℚ) (8872810970854,8872810970865) (by decide +kernel)

private def pt185 : CornerPoint qLo qHi := ⟨pw721,pw747,![pw752,pw753,pw754,pw755]⟩

private def gap54Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw50.cert.values.hi

private theorem gap54 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap54Cap:ℝ) :=
  momentBlendGap_rational_separated pw50 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111111100 : Fin 3 → ℚ := ![(24704627/8388608:ℚ), (-4620513/2097152:ℚ), (-2590765/1048576:ℚ)]

private def mixed_111111100 : ℚ := (354123/131072:ℚ)

private def form_111111100 : CornerBilinear := cornerBilinearOf 0 shift_111111100 mixed_111111100

private theorem check_111111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111111100) (cross:=mixed_111111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111111100) (ps:=profiles) box_111111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt178 pt184 pt182 pt185 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw21,pw50,pw34,pw21] (by decide +kernel) (gx:=gap53Cap) (gy:=gap54Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap54) hp (by decide +kernel) hx hy)

private def box_111111101 : RayRectangle := box_11111110.half true true

private def pw756 := cornerPower qLo qHi (32862343/33554432:ℚ) (9675065685909,9675065685915) (by decide +kernel)

private def pw757 := cornerPower qLo qHi (30052217/33554432:ℚ) (8396967940865,8396967940878) (by decide +kernel)

private def pw758 := cornerPower qLo qHi (34246521/33554432:ℚ) (10328878707012,10328878707017) (by decide +kernel)

private def pt186 : CornerPoint qLo qHi := ⟨pw721,pw0,![pw756,pw757,pw758,pw757]⟩

private def gap55Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (1:ℚ) pw40.cert.values.hi

private theorem gap55 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap55Cap:ℝ) :=
  momentBlendGap_rational_separated pw40 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111111101 : Fin 3 → ℚ := ![(81762109/16777216:ℚ), (-2362527/524288:ℚ), (-2373811/524288:ℚ)]

private def mixed_111111101 : ℚ := (2641/512:ℚ)

private def form_111111101 : CornerBilinear := cornerBilinearOf 0 shift_111111101 mixed_111111101

private theorem check_111111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111111101) (cross:=mixed_111111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111111101) (ps:=profiles) box_111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt184 pt179 pt185 pt186 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw41,pw165,pw34,pw40] (by decide +kernel) (gx:=gap53Cap) (gy:=gap55Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap55) hp (by decide +kernel) hx hy)

private theorem check_11111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11111110 :=
  adaptiveCornerCheck_split box_11111110 true check_111111100 check_111111101

private def box_11111111 : RayRectangle := box_1111111.half false true

private def box_111111110 : RayRectangle := box_11111111.half true false

private def pw759 := cornerPower qLo qHi (33679935/33554432:ℚ) (10059346867953,10059346867956) (by decide +kernel)

private def pw760 := cornerPower qLo qHi (31331777/33554432:ℚ) (8970647789973,8970647789983) (by decide +kernel)

private def pw761 := cornerPower qLo qHi (33428929/33554432:ℚ) (9940782836754,9940782836757) (by decide +kernel)

private def pt187 : CornerPoint qLo qHi := ⟨pw0,pw747,![pw759,pw760,pw760,pw761]⟩

private def shift_111111110 : Fin 3 → ℚ := ![(1873875/1048576:ℚ), (-1845191/2097152:ℚ), (-1073809/1048576:ℚ)]

private def mixed_111111110 : ℚ := (137415/131072:ℚ)

private def form_111111110 : CornerBilinear := cornerBilinearOf 0 shift_111111110 mixed_111111110

private theorem check_111111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111111110) (cross:=mixed_111111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111111110) (ps:=profiles) box_111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt182 pt185 pt183 pt187 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw100,pw40,pw41,pw100] (by decide +kernel) (gx:=gap52Cap) (gy:=gap54Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap54) hp (by decide +kernel) hx hy)

private def box_111111111 : RayRectangle := box_11111111.half true true

private def pw762 := cornerPower qLo qHi (8675343/8388608:ℚ) (10547154512249,10547154512256) (by decide +kernel)

private def pw763 := cornerPower qLo qHi (8101873/8388608:ℚ) (9463678605749,9463678605756) (by decide +kernel)

private def pt188 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw762,pw763,pw763,pw763]⟩

private def shift_111111111 : Fin 3 → ℚ := ![(4629615/4194304:ℚ), (-415301/2097152:ℚ), (-309573/1048576:ℚ)]

private def mixed_111111111 : ℚ := (42089/131072:ℚ)

private def form_111111111 : CornerBilinear := cornerBilinearOf 0 shift_111111111 mixed_111111111

private theorem check_111111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111111111) (cross:=mixed_111111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111111111) (ps:=profiles) box_111111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt185 pt186 pt187 pt188 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw21,pw100,pw41] (by decide +kernel) (gx:=gap52Cap) (gy:=gap55Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap55) hp (by decide +kernel) hx hy)

private theorem check_11111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11111111 :=
  adaptiveCornerCheck_split box_11111111 true check_111111110 check_111111111

private theorem check_1111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111111 :=
  adaptiveCornerCheck_split box_1111111 false check_11111110 check_11111111

private theorem check_111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111111 :=
  adaptiveCornerCheck_split box_111111 true check_1111110 check_1111111

private theorem check_11111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11111 :=
  adaptiveCornerCheck_split box_11111 false check_111110 check_111111

private theorem check_1111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111 :=
  adaptiveCornerCheck_split box_1111 true check_11110 check_11111

private theorem check_111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111 :=
  adaptiveCornerCheck_split box_111 false check_1110 check_1111

private theorem check_11 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11 :=
  adaptiveCornerCheck_split box_11 true check_110 check_111

private theorem check_1 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_split box_1 false check_10 check_11

private theorem check_root : AdaptiveCornerCheck 0 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root true check_0 check_1

def weights : Fin 10 → Fin 4 → ℚ := ![![(47/100:ℚ), (673/1600:ℚ), (127/1600:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (673/1600:ℚ), (33/400:ℚ), (43/1600:ℚ)], ![(47/100:ℚ), (7/16:ℚ), (33/400:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (71/160:ℚ), (9/160:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (71/160:ℚ), (61/800:ℚ), (1/100:ℚ)], ![(779/1600:ℚ), (673/1600:ℚ), (33/400:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (673/1600:ℚ), (19/320:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (673/1600:ℚ), (127/1600:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (71/160:ℚ), (29/800:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (71/160:ℚ), (9/160:ℚ), (1/100:ℚ)]]

def coeffs : Fin 10 → Fin 3 → ℚ := ![![(108578199/1000000000:ℚ), (10873693/25000000:ℚ), (456474081/1000000000:ℚ)], ![(108610077/1000000000:ℚ), (216689373/500000000:ℚ), (458011177/1000000000:ℚ)], ![(92093857/1000000000:ℚ), (438365861/1000000000:ℚ), (234770141/500000000:ℚ)], ![(3432321/40000000:ℚ), (11291529/25000000:ℚ), (92506163/200000000:ℚ)], ![(3435389/40000000:ℚ), (444228641/1000000000:ℚ), (234943317/500000000:ℚ)], ![(18420753/200000000:ℚ), (26655923/62500000:ℚ), (481401467/1000000000:ℚ)], ![(88675871/1000000000:ℚ), (110526461/250000000:ℚ), (93843657/200000000:ℚ)], ![(44496653/500000000:ℚ), (26772019/62500000:ℚ), (48265439/100000000:ℚ)], ![(16478811/250000000:ℚ), (230753173/500000000:ℚ), (47257841/100000000:ℚ)], ![(66030079/1000000000:ℚ), (449114259/1000000000:ℚ), (242427831/500000000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 10, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 0 x y) h := by
  have hX : box_root.horizontal.Contains x := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hx
  have hY : box_root.vertical.Contains y := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hy
  obtain ⟨h,H⟩ := check_root x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaSeamThinStrip111001Chart0
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 10 → Fin 4 → ℚ := ![![(47/100:ℚ), (673/1600:ℚ), (127/1600:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (673/1600:ℚ), (33/400:ℚ), (43/1600:ℚ)], ![(47/100:ℚ), (7/16:ℚ), (33/400:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (71/160:ℚ), (9/160:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (71/160:ℚ), (61/800:ℚ), (1/100:ℚ)], ![(779/1600:ℚ), (673/1600:ℚ), (33/400:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (673/1600:ℚ), (19/320:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (673/1600:ℚ), (127/1600:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (71/160:ℚ), (29/800:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (71/160:ℚ), (9/160:ℚ), (1/100:ℚ)]]
      let A : Fin 10 → Fin 3 → ℚ := ![![(108578199/1000000000:ℚ), (10873693/25000000:ℚ), (456474081/1000000000:ℚ)], ![(108610077/1000000000:ℚ), (216689373/500000000:ℚ), (458011177/1000000000:ℚ)], ![(92093857/1000000000:ℚ), (438365861/1000000000:ℚ), (234770141/500000000:ℚ)], ![(3432321/40000000:ℚ), (11291529/25000000:ℚ), (92506163/200000000:ℚ)], ![(3435389/40000000:ℚ), (444228641/1000000000:ℚ), (234943317/500000000:ℚ)], ![(18420753/200000000:ℚ), (26655923/62500000:ℚ), (481401467/1000000000:ℚ)], ![(88675871/1000000000:ℚ), (110526461/250000000:ℚ), (93843657/200000000:ℚ)], ![(44496653/500000000:ℚ), (26772019/62500000:ℚ), (48265439/100000000:ℚ)], ![(16478811/250000000:ℚ), (230753173/500000000:ℚ), (47257841/100000000:ℚ)], ![(66030079/1000000000:ℚ), (449114259/1000000000:ℚ), (242427831/500000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 10,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  obtain ⟨h,H⟩ := HlawkaSeamThinStrip111001Chart0.verified x y hx hy
  refine ⟨h,?_⟩
  intro j
  have Hj := H j
  fin_cases j <;> exact Hj


#print axioms solution

