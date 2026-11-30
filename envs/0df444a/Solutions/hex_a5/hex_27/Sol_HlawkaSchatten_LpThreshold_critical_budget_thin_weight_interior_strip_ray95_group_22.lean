-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_budget_thin_weight_interior_strip_ray95_group_22
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T02:45:34.737045+00:00
-- url     : https://prove2.me/submissions/169f268e-bb18-47ba-af6c-a772103c1d77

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

namespace HlawkaSeamThinStrip101Chart1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(11/25:ℚ), (53/200:ℚ), (53/200:ℚ), (3/100:ℚ)],![(288852007/1000000000:ℚ), (57178829/200000000:ℚ), (53156731/125000000:ℚ)]⟩,
  ⟨![(11/25:ℚ), (11/40:ℚ), (11/40:ℚ), (1/100:ℚ)],![(282670777/1000000000:ℚ), (140456561/500000000:ℚ), (436416101/1000000000:ℚ)]⟩,
  ⟨![(11/25:ℚ), (151/400:ℚ), (61/400:ℚ), (3/100:ℚ)],![(2232653/12500000:ℚ), (390624873/1000000000:ℚ), (430762887/1000000000:ℚ)]⟩,
  ⟨![(11/25:ℚ), (159/400:ℚ), (61/400:ℚ), (1/100:ℚ)],![(161179587/1000000000:ℚ), (402453559/1000000000:ℚ), (218183427/500000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (1/4:ℚ), (1/4:ℚ), (3/100:ℚ)],![(138354603/500000000:ℚ), (274545119/1000000000:ℚ), (17949827/40000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (13/50:ℚ), (13/50:ℚ), (1/100:ℚ)],![(267683731/1000000000:ℚ), (66653157/250000000:ℚ), (465703641/1000000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (139/400:ℚ), (61/400:ℚ), (3/100:ℚ)],![(5634237/31250000:ℚ), (91896553/250000000:ℚ), (113029551/250000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (147/400:ℚ), (61/400:ℚ), (1/100:ℚ)],![(161179587/1000000000:ℚ), (1490411/4000000:ℚ), (466217663/1000000000:ℚ)]⟩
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

private def box_00 : RayRectangle := box_0.half false false

private def box_000 : RayRectangle := box_00.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (10746683/33554432:ℚ) (1645413094848,1645413094871) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (56362181/33554432:ℚ) (22750640252980,22750640253108) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw2,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (1908885/16777216:ℚ) (319073172141,319073172151) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (10297493/16777216:ℚ) (4613243201725,4613243201752) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (23256939/16777216:ℚ) (16780289302224,16780289302286) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (4312491/33554432:ℚ) (387047292878,387047292889) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (29241941/33554432:ℚ) (8040970774556,8040970774571) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (37866923/33554432:ℚ) (12112298883237,12112298883255) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (137387/16777216:ℚ) (4926529155,4926529158) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (8251221/16777216:ℚ) (3247221396768,3247221396795) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (8525995/16777216:ℚ) (3420274247779,3420274247806) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (16639829/16777216:ℚ) (9870520168796,9870520168800) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw11,pw12,pw13,pw14]⟩

private def gap0Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap1Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw17 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def pw18 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def pw19 := cornerPower (2-qHi) (2-qLo) (16/27:ℚ) (8047950734647,8047950734695) (by decide +kernel)

private def pw20 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private def shift_000 : Fin 3 → ℚ := ![(939145/1048576:ℚ), (11915177/16777216:ℚ), (3801343/8388608:ℚ)]

private def mixed_000 : ℚ := (146353/524288:ℚ)

private def form_000 : CornerBilinear := cornerBilinearOf 1 shift_000 mixed_000

private theorem check_000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000) (cross:=mixed_000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000) (ps:=profiles) box_000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw18,pw19,pw20] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half false false

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw7,pw0,pw0,pw7]⟩

private def pw21 := cornerPower qLo qHi (706177/16777216:ℚ) (65977911328,65977911334) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (9094785/16777216:ℚ) (3788915758400,3788915758428) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (16071039/16777216:ℚ) (9341128231734,9341128231742) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw21,pw22,pw23,pw22]⟩

private def pw24 := cornerPower qLo qHi (439477/8388608:ℚ) (93336891951,93336891957) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (7949131/8388608:ℚ) (9182459810676,9182459810685) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (4633781/8388608:ℚ) (3903632708291,3903632708319) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (3754827/8388608:ℚ) (2796981806653,2796981806680) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw24,pw25,pw26,pw27]⟩

private def gap2Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw28 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def pw29 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw30 := cornerPower (2-qHi) (2-qLo) (32/45:ℚ) (8680575036273,8680575036307) (by decide +kernel)

private def pw31 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def shift_0010 : Fin 3 → ℚ := ![(1657675/2097152:ℚ), (1657675/2097152:ℚ), (2932927/4194304:ℚ)]

private def mixed_0010 : ℚ := (161877/1048576:ℚ)

private def form_0010 : CornerBilinear := cornerBilinearOf 1 shift_0010 mixed_0010

private theorem check_0010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010) (cross:=mixed_0010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010) (ps:=profiles) box_0010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw28,pw29,pw30,pw31] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_0011 : RayRectangle := box_001.half false true

private def box_00110 : RayRectangle := box_0011.half true false

private def pw32 := cornerPower qLo qHi (24255/33554432:ℚ) (105126989,105126992) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (25141569/33554432:ℚ) (6328678592968,6328678592991) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (25190079/33554432:ℚ) (6348043520783,6348043520805) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (16752961/33554432:ℚ) (3325698573045,3325698573073) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw32,pw33,pw34,pw35]⟩

private def pw36 := cornerPower qLo qHi (665877/8388608:ℚ) (180331784739,180331784747) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (5625579/8388608:ℚ) (5308515273145,5308515273170) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (2763029/8388608:ℚ) (1720146838495,1720146838518) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (7722731/8388608:ℚ) (8771416705912,8771416705922) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw36,pw37,pw38,pw39]⟩

private def pw40 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw41 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw41.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw41 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw42 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def pw43 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def pw44 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def shift_00110 : Fin 3 → ℚ := ![(2398615/4194304:ℚ), (5862487/8388608:ℚ), (902785/2097152:ℚ)]

private def mixed_00110 : ℚ := (-952125/2097152:ℚ)

private def form_00110 : CornerBilinear := cornerBilinearOf 1 shift_00110 mixed_00110

private theorem check_00110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110) (cross:=mixed_00110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110) (ps:=profiles) box_00110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt7 pt3 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw42,pw43,pw44,pw29] (by decide +kernel) (gx:=gap2Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_00111 : RayRectangle := box_0011.half true true

private def box_001110 : RayRectangle := box_00111.half false false

private def pw45 := cornerPower qLo qHi (768823/33554432:ℚ) (25164175748,25164175752) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (24397001/33554432:ℚ) (6034202437586,6034202437609) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (17546039/33554432:ℚ) (3578663293142,3578663293169) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw45,pw46,pw47,pw46]⟩

private def pw48 := cornerPower qLo qHi (3038803/33554432:ℚ) (222233267375,222233267383) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (30515629/33554432:ℚ) (8603117508515,8603117508526) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (11427411/33554432:ℚ) (1813640905416,1813640905440) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (22127021/33554432:ℚ) (5168875543434,5168875543460) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw48,pw49,pw50,pw51]⟩

private def gap4Cap : ℚ := 4*(pw40.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw40 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw52 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def shift_001110 : Fin 3 → ℚ := ![(2913409/4194304:ℚ), (6228759/8388608:ℚ), (1387997/4194304:ℚ)]

private def mixed_001110 : ℚ := (-536327/1048576:ℚ)

private def form_001110 : CornerBilinear := cornerBilinearOf 1 shift_001110 mixed_001110

private theorem check_001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001110) (cross:=mixed_001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001110) (ps:=profiles) box_001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt6 pt9 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw42,pw44,pw52,pw43] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_001111 : RayRectangle := box_00111.half false true

private def pw53 := cornerPower qLo qHi (2590799/16777216:ℚ) (517775903276,517775903290) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (14186417/16777216:ℚ) (7665490684792,7665490684809) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw53,pw54,pw53,pw54]⟩

private def pw55 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def pw56 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw57 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def shift_001111 : Fin 3 → ℚ := ![(2051509/4194304:ℚ), (5797809/8388608:ℚ), (838107/2097152:ℚ)]

private def mixed_001111 : ℚ := (-124055/524288:ℚ)

private def form_001111 : CornerBilinear := cornerBilinearOf 1 shift_001111 mixed_001111

private theorem check_001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111) (cross:=mixed_001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111) (ps:=profiles) box_001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt10 pt8 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw55,pw56,pw57,pw56] (by decide +kernel) (gx:=gap4Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private theorem check_00111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00111 :=
  adaptiveCornerCheck_split box_00111 false check_001110 check_001111

private theorem check_0011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0011 :=
  adaptiveCornerCheck_split box_0011 true check_00110 check_00111

private theorem check_001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_split box_001 false check_0010 check_0011

private theorem check_00 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 true check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half true false

private def pw58 := cornerPower qLo qHi (87871/16777216:ℚ) (2426049861,2426049864) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (33466561/16777216:ℚ) (29875576322498,29875576322721) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw58,pw58,pw58,pw59]⟩

private def pw60 := cornerPower qLo qHi (5090497/16777216:ℚ) (1510265433856,1510265433879) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (3298111/16777216:ℚ) (759094607505,759094607521) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (28463935/16777216:ℚ) (23113612834780,23113612834913) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw60,pw61,pw61,pw62]⟩

private def gap5Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap5 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw63 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def pw64 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw65 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def shift_010 : Fin 3 → ℚ := ![(1453009/16777216:ℚ), (11915177/16777216:ℚ), (3801343/8388608:ℚ)]

private def mixed_010 : ℚ := (-5417987/8388608:ℚ)

private def form_010 : CornerBilinear := cornerBilinearOf 1 shift_010 mixed_010

private theorem check_010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010) (cross:=mixed_010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010) (ps:=profiles) box_010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt3 pt12 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw16,pw64,pw65] (by decide +kernel) (gx:=gap5Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_011 : RayRectangle := box_01.half true true

private def pw66 := cornerPower qLo qHi (19293089/33554432:ℚ) (4159654278058,4159654278085) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (14261343/33554432:ℚ) (2576585925537,2576585925564) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (47815775/33554432:ℚ) (17530770503661,17530770503731) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw66,pw67,pw67,pw68]⟩

private def pw69 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def pw70 := cornerPower (2-qHi) (2-qLo) (32/55:ℚ) (7986893704408,7986893704457) (by decide +kernel)

private def shift_011 : Fin 3 → ℚ := ![(2665725/16777216:ℚ), (5797809/8388608:ℚ), (435223/1048576:ℚ)]

private def mixed_011 : ℚ := (-4205271/8388608:ℚ)

private def form_011 : CornerBilinear := cornerBilinearOf 1 shift_011 mixed_011

private theorem check_011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011) (cross:=mixed_011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011) (ps:=profiles) box_011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt11 pt13 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw69,pw64,pw57,pw70] (by decide +kernel) (gx:=gap5Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private theorem check_01 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 true check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half true true

private def box_10 : RayRectangle := box_1.half false false

private def box_100 : RayRectangle := box_10.half true false

private def box_1000 : RayRectangle := box_100.half false false

private def box_10000 : RayRectangle := box_1000.half true false

private def box_100000 : RayRectangle := box_10000.half true false

private def pw71 := cornerPower qLo qHi (2095103/16777216:ℚ) (369796989582,369796989593) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (16779265/16777216:ℚ) (10001935782531,10001935782534) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (16775167/16777216:ℚ) (9998064355756,9998064355759) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw0,pw40,![pw71,pw72,pw73,pw71]⟩

private def pw74 := cornerPower qLo qHi (1064779/8388608:ℚ) (379482187132,379482187143) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (8372405/8388608:ℚ) (9969402986560,9969402986563) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (4210507/8388608:ℚ) (3353765923664,3353765923692) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (3129525/8388608:ℚ) (2095563713658,2095563713683) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw3,pw40,![pw74,pw75,pw76,pw77]⟩

private def pw78 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def gap6Cap : ℚ := 4*(pw78.cert.values.hi)

private theorem gap6 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_uniform pw78 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw79 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def pw80 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def shift_100000 : Fin 3 → ℚ := ![(1657675/2097152:ℚ), (1657675/2097152:ℚ), (642471/1048576:ℚ)]

private def mixed_100000 : ℚ := (844499/524288:ℚ)

private def form_100000 : CornerBilinear := cornerBilinearOf 1 shift_100000 mixed_100000

private theorem check_100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100000) (cross:=mixed_100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100000) (ps:=profiles) box_100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt15 pt6 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw55,pw79,pw29,pw80] (by decide +kernel) (gx:=gap1Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_100001 : RayRectangle := box_10000.half true true

private def pw81 := cornerPower qLo qHi (8384825/33554432:ℚ) (1110317028596,1110317028615) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (33558215/33554432:ℚ) (10001786980285,10001786980288) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (33550649/33554432:ℚ) (9998213137559,9998213137562) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw81,pw82,pw83,pw81]⟩

private def pw84 := cornerPower qLo qHi (1056739/4194304:ℚ) (1124851943295,1124851943314) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (4186141/4194304:ℚ) (9969170851274,9969170851277) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (2105315/4194304:ℚ) (3353921207471,3353921207498) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (1040413/4194304:ℚ) (1097432710681,1097432710700) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw84,pw85,pw86,pw87]⟩

private def gap7Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw28.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw28 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw88 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def pw89 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def shift_100001 : Fin 3 → ℚ := ![(8319875/8388608:ℚ), (16644163/16777216:ℚ), (-2097821/2097152:ℚ)]

private def mixed_100001 : ℚ := (-177/1048576:ℚ)

private def form_100001 : CornerBilinear := cornerBilinearOf 1 shift_100001 mixed_100001

private theorem check_100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100001) (cross:=mixed_100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100001) (ps:=profiles) box_100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt17 pt16 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw79,pw29,pw89] (by decide +kernel) (gx:=gap1Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private theorem check_10000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10000 :=
  adaptiveCornerCheck_split box_10000 true check_100000 check_100001

private def box_10001 : RayRectangle := box_1000.half true true

private def pw90 := cornerPower qLo qHi (7038037/16777216:ℚ) (2523735356789,2523735356815) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (18127787/16777216:ℚ) (11305615094294,11305615094306) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (15426645/16777216:ℚ) (8754485674609,8754485674620) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw90,pw91,pw92,pw90]⟩

private def pw93 := cornerPower qLo qHi (8409663/16777216:ℚ) (3346603661911,3346603661939) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (16756161/16777216:ℚ) (9980116406601,9980116406604) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (21055/16777216:ℚ) (252026278,252026281) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw93,pw94,pw93,pw95]⟩

private def gap8Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw41.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw41 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw96 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def pw97 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def shift_10001 : Fin 3 → ℚ := ![(5496843/4194304:ℚ), (4823449/4194304:ℚ), (-6845275/4194304:ℚ)]

private def mixed_10001 : ℚ := (-2674165/2097152:ℚ)

private def form_10001 : CornerBilinear := cornerBilinearOf 1 shift_10001 mixed_10001

private theorem check_10001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10001) (cross:=mixed_10001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10001) (ps:=profiles) box_10001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt19 pt18 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw57,pw96,pw29,pw97] (by decide +kernel) (gx:=gap1Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_1000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1000 :=
  adaptiveCornerCheck_split box_1000 true check_10000 check_10001

private def box_1001 : RayRectangle := box_100.half false true

private def box_10010 : RayRectangle := box_1001.half true false

private def box_100100 : RayRectangle := box_10010.half false false

private def box_1001000 : RayRectangle := box_100100.half true false

private def box_10010000 : RayRectangle := box_1001000.half true false

private def pw98 := cornerPower qLo qHi (602369/8388608:ℚ) (153842611360,153842611367) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (8310527/8388608:ℚ) (9852874149480,9852874149484) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (4272385/8388608:ℚ) (3432219472788,3432219472816) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (3591935/8388608:ℚ) (2607119540908,2607119540934) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw3,pw78,![pw98,pw99,pw100,pw101]⟩

private def pw102 := cornerPower qLo qHi (3790309/33554432:ℚ) (315443224809,315443224820) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (31861275/33554432:ℚ) (9212115183228,9212115183236) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (10081765/33554432:ℚ) (1487001710188,1487001710210) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (21375515/33554432:ℚ) (4893409443759,4893409443785) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw15,pw78,![pw102,pw103,pw104,pw105]⟩

private def pw106 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def gap9Cap : ℚ := 4*(pw106.cert.values.hi)

private theorem gap9 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_uniform pw106 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw107 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def shift_10010000 : Fin 3 → ℚ := ![(2913409/4194304:ℚ), (6228759/8388608:ℚ), (49283/262144:ℚ)]

private def mixed_10010000 : ℚ := (-49969/131072:ℚ)

private def form_10010000 : CornerBilinear := cornerBilinearOf 1 shift_10010000 mixed_10010000

private theorem check_10010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010000) (cross:=mixed_10010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010000) (ps:=profiles) box_10010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt21 pt10 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw28,pw29,pw31,pw107] (by decide +kernel) (gx:=gap3Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_10010001 : RayRectangle := box_1001000.half true true

private def pw108 := cornerPower qLo qHi (5014005/33554432:ℚ) (491484955847,491484955860) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (32734731/33554432:ℚ) (9615585529850,9615585529855) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (9208309/33554432:ℚ) (1288049629268,1288049629288) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (20151819/33554432:ℚ) (4456899259174,4456899259201) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw15,pw40,![pw108,pw109,pw110,pw111]⟩

private def pw112 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap10Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw112.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw112 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw113 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def shift_10010001 : Fin 3 → ℚ := ![(2187527/4194304:ℚ), (6101913/8388608:ℚ), (56353/131072:ℚ)]

private def mixed_10010001 : ℚ := (78243/32768:ℚ)

private def form_10010001 : CornerBilinear := cornerBilinearOf 1 shift_10010001 mixed_10010001

private theorem check_10010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010001) (cross:=mixed_10010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010001) (ps:=profiles) box_10010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt16 pt22 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw55,pw29,pw57,pw113] (by decide +kernel) (gx:=gap3Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_1001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1001000 :=
  adaptiveCornerCheck_split box_1001000 true check_10010000 check_10010001

private def box_1001001 : RayRectangle := box_100100.half true true

private def pw114 := cornerPower qLo qHi (8502683/33554432:ℚ) (1135154615760,1135154615780) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (33440357/33554432:ℚ) (9946169635702,9946169635705) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (16663141/33554432:ℚ) (3297482193971,3297482193998) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw114,pw115,pw114,pw116]⟩

private def shift_1001001 : Fin 3 → ℚ := ![(2733297/4194304:ℚ), (6895441/8388608:ℚ), (-21419/65536:ℚ)]

private def mixed_1001001 : ℚ := (353059/262144:ℚ)

private def form_1001001 : CornerBilinear := cornerBilinearOf 1 shift_1001001 mixed_1001001

private theorem check_1001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001001) (cross:=mixed_1001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001001) (ps:=profiles) box_1001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt18 pt23 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw29,pw57,pw18] (by decide +kernel) (gx:=gap3Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private theorem check_100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100100 :=
  adaptiveCornerCheck_split box_100100 true check_1001000 check_1001001

private def box_100101 : RayRectangle := box_10010.half false true

private def box_1001010 : RayRectangle := box_100101.half true false

private def box_10010100 : RayRectangle := box_1001010.half false false

private def pw117 := cornerPower qLo qHi (1003437/8388608:ℚ) (345420346571,345420346582) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (7385171/8388608:ℚ) (8171561687578,8171561687592) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (2052013/8388608:ℚ) (1073445278525,1073445278544) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (6336595/8388608:ℚ) (6410586402272,6410586402294) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw40,pw7,![pw117,pw118,pw119,pw120]⟩

private def pw121 := cornerPower qLo qHi (5778431/33554432:ℚ) (615437295335,615437295349) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (31970305/33554432:ℚ) (9262129629492,9262129629500) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (23581697/33554432:ℚ) (5717729792353,5717729792377) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw40,pw40,![pw121,pw122,pw121,pw123]⟩

private def gap11Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw28.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw28 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw124 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def shift_10010100 : Fin 3 → ℚ := ![(1122207/2097152:ℚ), (11788523/16777216:ℚ), (135747/524288:ℚ)]

private def mixed_10010100 : ℚ := (210519/262144:ℚ)

private def form_10010100 : CornerBilinear := cornerBilinearOf 1 shift_10010100 mixed_10010100

private theorem check_10010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010100) (cross:=mixed_10010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010100) (ps:=profiles) box_10010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt23 pt25 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw124,pw29,pw17,pw52] (by decide +kernel) (gx:=gap11Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_10010101 : RayRectangle := box_1001010.half false true

private def pw125 := cornerPower qLo qHi (7211345/33554432:ℚ) (874313641366,874313641384) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (30537391/33554432:ℚ) (8612843679346,8612843679358) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (3017041/33554432:ℚ) (219716095885,219716095894) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (26343087/33554432:ℚ) (6814704493409,6814704493430) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw7,pw40,![pw125,pw126,pw127,pw128]⟩

private def gap12Cap : ℚ := 4*(pw78.cert.values.hi)

private theorem gap12 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_uniform pw78 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw129 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def shift_10010101 : Fin 3 → ℚ := ![(464651/1048576:ℚ), (5797809/8388608:ℚ), (67405/2097152:ℚ)]

private def mixed_10010101 : ℚ := (-33133/32768:ℚ)

private def form_10010101 : CornerBilinear := cornerBilinearOf 1 shift_10010101 mixed_10010101

private theorem check_10010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101) (cross:=mixed_10010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101) (ps:=profiles) box_10010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt26 pt11 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw129,pw44,pw41,pw64] (by decide +kernel) (gx:=gap12Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_1001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1001010 :=
  adaptiveCornerCheck_split box_1001010 false check_10010100 check_10010101

private def box_1001011 : RayRectangle := box_100101.half true true

private def box_10010110 : RayRectangle := box_1001011.half false false

private def pw130 := cornerPower qLo qHi (8694155/33554432:ℚ) (1175936338390,1175936338410) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (33248885/33554432:ℚ) (9856058029921,9856058029925) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (4499851/33554432:ℚ) (414036075656,414036075668) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (20665973/33554432:ℚ) (4638471041197,4638471041224) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw40,pw15,![pw130,pw131,pw132,pw133]⟩

private def pw134 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def shift_10010110 : Fin 3 → ℚ := ![(189943/524288:ℚ), (12577129/16777216:ℚ), (-122809/1048576:ℚ)]

private def mixed_10010110 : ℚ := (286477/131072:ℚ)

private def form_10010110 : CornerBilinear := cornerBilinearOf 1 shift_10010110 mixed_10010110

private theorem check_10010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010110) (cross:=mixed_10010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010110) (ps:=profiles) box_10010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt24 pt26 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw29,pw88,pw134] (by decide +kernel) (gx:=gap11Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_10010111 : RayRectangle := box_1001011.half false true

private def box_100101110 : RayRectangle := box_10010111.half false false

private def pw135 := cornerPower qLo qHi (6456223/33554432:ℚ) (733718080317,733718080333) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (31292513/33554432:ℚ) (8952836594366,8952836594375) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (4359071/33554432:ℚ) (393694238228,393694238239) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (25001057/33554432:ℚ) (6272710304236,6272710304259) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw78,pw40,![pw135,pw136,pw137,pw138]⟩

private def pw139 := cornerPower qLo qHi (2248777/8388608:ℚ) (1241103434339,1241103434359) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (8236983/8388608:ℚ) (9715034652939,9715034652944) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (675913/8388608:ℚ) (184658558845,184658558853) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (5615543/8388608:ℚ) (5293512941422,5293512941447) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw78,pw15,![pw139,pw140,pw141,pw142]⟩

private def gap13Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw112.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw112 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101110 : Fin 3 → ℚ := ![(-6055/1048576:ℚ), (11805247/16777216:ℚ), (-32447/1048576:ℚ)]

private def mixed_100101110 : ℚ := (376839/131072:ℚ)

private def form_100101110 : CornerBilinear := cornerBilinearOf 1 shift_100101110 mixed_100101110

private theorem check_100101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101110) (cross:=mixed_100101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101110) (ps:=profiles) box_100101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt28 pt29 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw29,pw124,pw43] (by decide +kernel) (gx:=gap13Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_100101111 : RayRectangle := box_10010111.half false true

private def box_1001011110 : RayRectangle := box_100101111.half true false

private def pw143 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (1875193/8388608:ℚ) (930580127973,930580127991) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (8086279/8388608:ℚ) (9434824577487,9434824577494) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (826617/8388608:ℚ) (254048487719,254048487728) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (5989127/8388608:ℚ) (5862436859787,5862436859812) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw78,pw143,![pw144,pw145,pw146,pw147]⟩

private def pw148 := cornerPower qLo qHi (32603/131072:ℚ) (1102256490431,1102256490450) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (123045/131072:ℚ) (9046887492593,9046887492602) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (8027/131072:ℚ) (119538877573,119538877579) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (98469/131072:ℚ) (6355228581989,6355228582012) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw7,pw143,![pw148,pw149,pw150,pw151]⟩

private def gap14Cap : ℚ := 4*(pw106.cert.values.hi)

private theorem gap14 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_uniform pw106 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap15Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (3/16:ℚ) pw28.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw28 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw152 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def shift_1001011110 : Fin 3 → ℚ := ![(237201/524288:ℚ), (11835917/16777216:ℚ), (-86447/1048576:ℚ)]

private def mixed_1001011110 : ℚ := (-45237/32768:ℚ)

private def form_1001011110 : CornerBilinear := cornerBilinearOf 1 shift_1001011110 mixed_1001011110

private theorem check_1001011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1001011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001011110) (cross:=mixed_1001011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001011110) (ps:=profiles) box_1001011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt31 pt27 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw41,pw44,pw55,pw152] (by decide +kernel) (gx:=gap14Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_1001011111 : RayRectangle := box_100101111.half true true

private def box_10010111110 : RayRectangle := box_1001011111.half false false

private def pw153 := cornerPower qLo qHi (7909431/33554432:ℚ) (1012208930473,1012208930492) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (31936457/33554432:ℚ) (9246592114691,9246592114698) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (2666551/33554432:ℚ) (180658435966,180658435974) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (24596425/33554432:ℚ) (6112566283208,6112566283232) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw106,pw143,![pw153,pw154,pw155,pw156]⟩

private def pw157 := cornerPower qLo qHi (2285101/8388608:ℚ) (1273027386439,1273027386460) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (8200659/8388608:ℚ) (9647219306593,9647219306598) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (450093/8388608:ℚ) (96935583020,96935583026) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (5841363/8388608:ℚ) (5634850548112,5634850548137) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw106,pw15,![pw157,pw158,pw159,pw160]⟩

private def pw161 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def pw162 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap16Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw162.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw162 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap17Cap : ℚ := cornerBlendUpper qHi (3/16:ℚ) (1/4:ℚ) pw124.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((3/16:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw124 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010111110 : Fin 3 → ℚ := ![(-168615/131072:ℚ), (2840489/4194304:ℚ), (40483/524288:ℚ)]

private def mixed_10010111110 : ℚ := (263363/32768:ℚ)

private def form_10010111110 : CornerBilinear := cornerBilinearOf 1 shift_10010111110 mixed_10010111110

private theorem check_10010111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10010111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010111110) (cross:=mixed_10010111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010111110) (ps:=profiles) box_10010111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt30 pt33 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw29,pw28,pw43] (by decide +kernel) (gx:=gap16Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_10010111111 : RayRectangle := box_1001011111.half false true

private def pw163 := cornerPower qLo qHi (9583183/33554432:ℚ) (1372144452395,1372144452416) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (32359857/33554432:ℚ) (9441640567361,9441640567367) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (1194575/33554432:ℚ) (50596912243,50596912247) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (23971249/33554432:ℚ) (5868155315326,5868155315350) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw163,pw164,pw165,pw166]⟩

private def gap18Cap : ℚ := 4*(pw161.cert.values.hi)

private theorem gap18 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_uniform pw161 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_10010111111 : Fin 3 → ℚ := ![(104877/524288:ℚ), (12141293/16777216:ℚ), (-188239/1048576:ℚ)]

private def mixed_10010111111 : ℚ := (-2921/16384:ℚ)

private def form_10010111111 : CornerBilinear := cornerBilinearOf 1 shift_10010111111 mixed_10010111111

private theorem check_10010111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10010111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010111111) (cross:=mixed_10010111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010111111) (ps:=profiles) box_10010111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt34 pt32 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw29,pw42,pw52] (by decide +kernel) (gx:=gap18Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private theorem check_1001011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1001011111 :=
  adaptiveCornerCheck_split box_1001011111 false check_10010111110 check_10010111111

private theorem check_100101111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100101111 :=
  adaptiveCornerCheck_split box_100101111 true check_1001011110 check_1001011111

private theorem check_10010111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10010111 :=
  adaptiveCornerCheck_split box_10010111 false check_100101110 check_100101111

private theorem check_1001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1001011 :=
  adaptiveCornerCheck_split box_1001011 false check_10010110 check_10010111

private theorem check_100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100101 :=
  adaptiveCornerCheck_split box_100101 true check_1001010 check_1001011

private theorem check_10010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10010 :=
  adaptiveCornerCheck_split box_10010 false check_100100 check_100101

private def box_10011 : RayRectangle := box_1001.half true true

private def box_100110 : RayRectangle := box_10011.half false false

private def pw167 := cornerPower qLo qHi (4215359/16777216:ℚ) (1119964479940,1119964479960) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (4173249/16777216:ℚ) (1102283701742,1102283701761) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw93,pw94,pw167,pw168]⟩

private def shift_100110 : Fin 3 → ℚ := ![(2048381/2097152:ℚ), (8246817/8388608:ℚ), (-127299/131072:ℚ)]

private def mixed_100110 : ℚ := (48771/1048576:ℚ)

private def form_100110 : CornerBilinear := cornerBilinearOf 1 shift_100110 mixed_100110

private theorem check_100110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100110) (cross:=mixed_100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100110) (ps:=profiles) box_100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt20 pt24 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw57,pw29,pw57,pw16] (by decide +kernel) (gx:=gap3Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_100111 : RayRectangle := box_10011.half false true

private def box_1001110 : RayRectangle := box_100111.half false false

private def pw169 := cornerPower qLo qHi (16940173/33554432:ℚ) (3384794690860,3384794690888) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (33391475/33554432:ℚ) (9923135752530,9923135752533) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (4357261/33554432:ℚ) (393435172518,393435172530) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (12419955/33554432:ℚ) (2069582974480,2069582974505) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw40,pw3,![pw169,pw170,pw171,pw172]⟩

private def shift_1001110 : Fin 3 → ℚ := ![(1835055/2097152:ℚ), (8033491/8388608:ℚ), (-3981089/4194304:ℚ)]

private def mixed_1001110 : ℚ := (70625/524288:ℚ)

private def form_1001110 : CornerBilinear := cornerBilinearOf 1 shift_1001110 mixed_1001110

private theorem check_1001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001110) (cross:=mixed_1001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001110) (ps:=profiles) box_1001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt36 pt28 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw57,pw29,pw88,pw18] (by decide +kernel) (gx:=gap11Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_1001111 : RayRectangle := box_100111.half false true

private def box_10011110 : RayRectangle := box_1001111.half false false

private def box_100111100 : RayRectangle := box_10011110.half true false

private def pw173 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (12736819/33554432:ℚ) (2153891618088,2153891618114) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (33400525/33554432:ℚ) (9927398752444,9927398752448) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (4348211/33554432:ℚ) (392140788338,392140788349) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (16623309/33554432:ℚ) (3284997645241,3284997645268) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw40,pw173,![pw174,pw175,pw176,pw177]⟩

private def pw178 := cornerPower qLo qHi (6425289/16777216:ℚ) (2184461887075,2184461887100) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (16643383/16777216:ℚ) (9873861770816,9873861770820) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (1182409/16777216:ℚ) (149347861783,149347861790) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (9303351/16777216:ℚ) (3927552753496,3927552753524) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw78,pw173,![pw178,pw179,pw180,pw181]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw41.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw41 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw182 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def shift_100111100 : Fin 3 → ℚ := ![(373235/1048576:ℚ), (14817707/16777216:ℚ), (-392781/524288:ℚ)]

private def mixed_100111100 : ℚ := (93597/65536:ℚ)

private def form_100111100 : CornerBilinear := cornerBilinearOf 1 shift_100111100 mixed_100111100

private theorem check_100111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100111100) (cross:=mixed_100111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100111100) (ps:=profiles) box_100111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt38 pt30 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw182,pw29,pw55,pw107] (by decide +kernel) (gx:=gap13Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_100111101 : RayRectangle := box_10011110.half true true

private def pw183 := cornerPower qLo qHi (8482795/16777216:ℚ) (3392847516097,3392847516124) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (16683029/16777216:ℚ) (9911166696472,9911166696476) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (1142763/16777216:ℚ) (141489185972,141489185979) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (7245845/16777216:ℚ) (2642857615359,2642857615386) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw78,pw3,![pw183,pw184,pw185,pw186]⟩

private def gap20Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw89.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw89 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100111101 : Fin 3 → ℚ := ![(669791/1048576:ℚ), (15892889/16777216:ℚ), (-964759/1048576:ℚ)]

private def mixed_100111101 : ℚ := (44171/65536:ℚ)

private def form_100111101 : CornerBilinear := cornerBilinearOf 1 shift_100111101 mixed_100111101

private theorem check_100111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100111101) (cross:=mixed_100111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100111101) (ps:=profiles) box_100111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt37 pt39 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw57,pw29,pw55,pw31] (by decide +kernel) (gx:=gap13Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_10011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10011110 :=
  adaptiveCornerCheck_split box_10011110 true check_100111100 check_100111101

private def box_10011111 : RayRectangle := box_1001111.half false true

private def box_100111110 : RayRectangle := box_10011111.half true false

private def box_1001111100 : RayRectangle := box_100111110.half false false

private def pw187 := cornerPower qLo qHi (1624497/4194304:ℚ) (2223765441791,2223765441816) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (4142671/4194304:ℚ) (9805590603048,9805590603052) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (182705/4194304:ℚ) (69664178484,69664178489) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (2438735/4194304:ℚ) (4233979888943,4233979888970) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw106,pw173,![pw187,pw188,pw189,pw190]⟩

private def shift_1001111100 : Fin 3 → ℚ := ![(94799/131072:ℚ), (950179/1048576:ℚ), (-879261/1048576:ℚ)]

private def mixed_1001111100 : ℚ := (-51/32768:ℚ)

private def form_1001111100 : CornerBilinear := cornerBilinearOf 1 shift_1001111100 mixed_1001111100

private theorem check_1001111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1001111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001111100) (cross:=mixed_1001111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001111100) (ps:=profiles) box_1001111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt39 pt34 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw182,pw29,pw42,pw134] (by decide +kernel) (gx:=gap16Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_1001111101 : RayRectangle := box_100111110.half false true

private def box_10011111010 : RayRectangle := box_1001111101.half true false

private def pw191 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (5530025/16777216:ℚ) (1722104431670,1722104431694) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (16490071/16777216:ℚ) (9730092055204,9730092055209) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (811433/16777216:ℚ) (82230658777,82230658783) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (10722903/16777216:ℚ) (4918938278549,4918938278576) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw106,pw191,![pw192,pw193,pw194,pw195]⟩

private def pw196 := cornerPower qLo qHi (175153/524288:ℚ) (1759204797304,1759204797327) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (512975/524288:ℚ) (9660164302563,9660164302569) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (11313/524288:ℚ) (22880470282,22880470286) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (349135/524288:ℚ) (5249679888839,5249679888865) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw7,pw191,![pw196,pw197,pw198,pw199]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (5/16:ℚ) pw41.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((5/16:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw41 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10011111010 : Fin 3 → ℚ := ![(-1090639/524288:ℚ), (13700469/16777216:ℚ), (-578033/1048576:ℚ)]

private def mixed_10011111010 : ℚ := (293037/32768:ℚ)

private def form_10011111010 : CornerBilinear := cornerBilinearOf 1 shift_10011111010 mixed_10011111010

private theorem check_10011111010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10011111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011111010) (cross:=mixed_10011111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011111010) (ps:=profiles) box_10011111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt42 pt35 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw29,pw112,pw134] (by decide +kernel) (gx:=gap18Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_10011111011 : RayRectangle := box_1001111101.half true true

private def pw200 := cornerPower qLo qHi (820753/2097152:ℚ) (2260781814655,2260781814680) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (2062831/2097152:ℚ) (9741856930701,9741856930706) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (34321/2097152:ℚ) (14762029363,14762029366) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (1276399/2097152:ℚ) (4552114866932,4552114866959) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw7,pw173,![pw200,pw201,pw202,pw203]⟩

private def gap22Cap : ℚ := cornerBlendUpper qHi (5/16:ℚ) (3/8:ℚ) pw63.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((5/16:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw63 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10011111011 : Fin 3 → ℚ := ![(76549/131072:ℚ), (948669/1048576:ℚ), (-54605/65536:ℚ)]

private def mixed_10011111011 : ℚ := (6835/16384:ℚ)

private def form_10011111011 : CornerBilinear := cornerBilinearOf 1 shift_10011111011 mixed_10011111011

private theorem check_10011111011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10011111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011111011) (cross:=mixed_10011111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011111011) (ps:=profiles) box_10011111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt41 pt43 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw182,pw29,pw112,pw107] (by decide +kernel) (gx:=gap18Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private theorem check_1001111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1001111101 :=
  adaptiveCornerCheck_split box_1001111101 true check_10011111010 check_10011111011

private theorem check_100111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100111110 :=
  adaptiveCornerCheck_split box_100111110 false check_1001111100 check_1001111101

private def box_100111111 : RayRectangle := box_10011111.half true true

private def box_1001111110 : RayRectangle := box_100111111.half false false

private def pw204 := cornerPower qLo qHi (8492015/16777216:ℚ) (3398694249640,3398694249667) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (16673809/16777216:ℚ) (9902486499563,9902486499566) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (627695/16777216:ℚ) (54739914665,54739914670) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (7760913/16777216:ℚ) (2946750268407,2946750268435) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw106,pw3,![pw204,pw205,pw206,pw207]⟩

private def shift_1001111110 : Fin 3 → ℚ := ![(-31/8192:ℚ), (7609565/8388608:ℚ), (-220493/262144:ℚ)]

private def mixed_1001111110 : ℚ := (63479/32768:ℚ)

private def form_1001111110 : CornerBilinear := cornerBilinearOf 1 shift_1001111110 mixed_1001111110

private theorem check_1001111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1001111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001111110) (cross:=mixed_1001111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001111110) (ps:=profiles) box_1001111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt40 pt41 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw57,pw29,pw42,pw69] (by decide +kernel) (gx:=gap16Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_1001111111 : RayRectangle := box_100111111.half false true

private def pw208 := cornerPower qLo qHi (17019651/33554432:ℚ) (3409999044781,3409999044809) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (33311997/33554432:ℚ) (9885726700162,9885726700165) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (242435/33554432:ℚ) (4039710966,4039710969) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (16534781/33554432:ℚ) (3257312950679,3257312950707) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw208,pw209,pw210,pw211]⟩

private def shift_1001111111 : Fin 3 → ℚ := ![(86863/524288:ℚ), (15307977/16777216:ℚ), (-1790451/2097152:ℚ)]

private def mixed_1001111111 : ℚ := (100451/65536:ℚ)

private def form_1001111111 : CornerBilinear := cornerBilinearOf 1 shift_1001111111 mixed_1001111111

private theorem check_1001111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1001111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001111111) (cross:=mixed_1001111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001111111) (ps:=profiles) box_1001111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt45 pt44 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw57,pw29,pw112,pw18] (by decide +kernel) (gx:=gap18Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_100111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100111111 :=
  adaptiveCornerCheck_split box_100111111 false check_1001111110 check_1001111111

private theorem check_10011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10011111 :=
  adaptiveCornerCheck_split box_10011111 true check_100111110 check_100111111

private theorem check_1001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1001111 :=
  adaptiveCornerCheck_split box_1001111 false check_10011110 check_10011111

private theorem check_100111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100111 :=
  adaptiveCornerCheck_split box_100111 false check_1001110 check_1001111

private theorem check_10011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10011 :=
  adaptiveCornerCheck_split box_10011 false check_100110 check_100111

private theorem check_1001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1001 :=
  adaptiveCornerCheck_split box_1001 true check_10010 check_10011

private theorem check_100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100 :=
  adaptiveCornerCheck_split box_100 false check_1000 check_1001

private def box_101 : RayRectangle := box_10.half true true

private def box_1010 : RayRectangle := box_101.half false false

private def pw212 := cornerPower qLo qHi (22104573/33554432:ℚ) (5160566694372,5160566694398) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (45004291/33554432:ℚ) (15925354565836,15925354565889) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw212,pw213,pw212,pw212]⟩

private def pw214 := cornerPower qLo qHi (25610089/33554432:ℚ) (6516619985301,6516619985322) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (41498775/33554432:ℚ) (14004540866104,14004540866139) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (8832873/33554432:ℚ) (1205812568279,1205812568299) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw214,pw215,pw216,pw216]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw16.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw217 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def shift_1010 : Fin 3 → ℚ := ![(1601905/2097152:ℚ), (6767665/16777216:ℚ), (-1164419/8388608:ℚ)]

private def mixed_1010 : ℚ := (-95283/524288:ℚ)

private def form_1010 : CornerBilinear := cornerBilinearOf 1 shift_1010 mixed_1010

private theorem check_1010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010) (cross:=mixed_1010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010) (ps:=profiles) box_1010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt47 pt20 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw52,pw217,pw56,pw107] (by decide +kernel) (gx:=gap1Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private def box_1011 : RayRectangle := box_101.half false true

private def box_10110 : RayRectangle := box_1011.half false false

private def box_101100 : RayRectangle := box_10110.half true false

private def pw218 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (10553119/16777216:ℚ) (4796065869684,4796065869711) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (18807009/16777216:ℚ) (11984333355112,11984333355129) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (6358815/16777216:ℚ) (2148750675530,2148750675555) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (2164511/16777216:ℚ) (389401476503,389401476515) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw3,pw218,![pw219,pw220,pw221,pw222]⟩

private def pw223 := cornerPower qLo qHi (1450911/2097152:ℚ) (5577289904581,5577289904606) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (2219105/2097152:ℚ) (10937235644183,10937235644193) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (402335/2097152:ℚ) (730323320713,730323320729) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (121953/2097152:ℚ) (110122995484,110122995490) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw15,pw218,![pw223,pw224,pw225,pw226]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw16.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw227 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def shift_101100 : Fin 3 → ℚ := ![(2102745/1048576:ℚ), (8482533/8388608:ℚ), (-1077321/1048576:ℚ)]

private def mixed_101100 : ℚ := (-1054169/524288:ℚ)

private def form_101100 : CornerBilinear := cornerBilinearOf 1 shift_101100 mixed_101100

private theorem check_101100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101100) (cross:=mixed_101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101100) (ps:=profiles) box_101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt49 pt36 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw134,pw227,pw57,pw41] (by decide +kernel) (gx:=gap3Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_101101 : RayRectangle := box_10110.half true true

private def pw228 := cornerPower qLo qHi (28029867/33554432:ℚ) (7519149076453,7519149076470) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (39078997/33554432:ℚ) (12732516341533,12732516341556) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (2864043/33554432:ℚ) (202320114179,202320114187) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw228,pw229,pw230,pw230]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw43.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw231 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw232 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (by decide +kernel)

private def shift_101101 : Fin 3 → ℚ := ![(1510143/2097152:ℚ), (6834495/16777216:ℚ), (-932427/4194304:ℚ)]

private def mixed_101101 : ℚ := (-19465/65536:ℚ)

private def form_101101 : CornerBilinear := cornerBilinearOf 1 shift_101101 mixed_101101

private theorem check_101101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_101101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101101) (cross:=mixed_101101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101101) (ps:=profiles) box_101101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt48 pt50 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw231,pw232,pw182,pw88] (by decide +kernel) (gx:=gap3Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private theorem check_10110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10110 :=
  adaptiveCornerCheck_split box_10110 true check_101100 check_101101

private def box_10111 : RayRectangle := box_1011.half false true

private def box_101110 : RayRectangle := box_10111.half true false

private def box_1011100 : RayRectangle := box_101110.half false false

private def pw233 := cornerPower qLo qHi (24430787/33554432:ℚ) (6047452411972,6047452411996) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (34289469/33554432:ℚ) (10349416694960,10349416694965) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (3459267/33554432:ℚ) (272906071498,272906071508) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (4929341/33554432:ℚ) (478396512004,478396512017) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw40,pw218,![pw233,pw234,pw235,pw236]⟩

private def pw237 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def shift_1011100 : Fin 3 → ℚ := ![(4167033/2097152:ℚ), (2111019/2097152:ℚ), (-2195837/2097152:ℚ)]

private def mixed_1011100 : ℚ := (-273841/131072:ℚ)

private def form_1011100 : CornerBilinear := cornerBilinearOf 1 shift_1011100 mixed_1011100

private theorem check_1011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1011100) (cross:=mixed_1011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1011100) (ps:=profiles) box_1011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt50 pt37 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw43,pw237,pw88,pw89] (by decide +kernel) (gx:=gap11Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_1011101 : RayRectangle := box_101110.half false true

private def box_10111010 : RayRectangle := box_1011101.half false false

private def pw238 := cornerPower qLo qHi (6284087/8388608:ℚ) (6326595699931,6326595699953) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (8395977/8388608:ℚ) (10013926731529,10013926731532) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (516919/8388608:ℚ) (120717865449,120717865456) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (1580233/8388608:ℚ) (709498824169,709498824185) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw78,pw218,![pw238,pw239,pw240,pw241]⟩

private def shift_10111010 : Fin 3 → ℚ := ![(2383447/1048576:ℚ), (17488013/16777216:ℚ), (-2328299/2097152:ℚ)]

private def mixed_10111010 : ℚ := (-42509/16384:ℚ)

private def form_10111010 : CornerBilinear := cornerBilinearOf 1 shift_10111010 mixed_10111010

private theorem check_10111010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10111010) (cross:=mixed_10111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10111010) (ps:=profiles) box_10111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt52 pt40 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw43,pw79,pw55,pw97] (by decide +kernel) (gx:=gap13Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_10111011 : RayRectangle := box_1011101.half false true

private def pw242 := cornerPower qLo qHi (25186717/33554432:ℚ) (6346700724554,6346700724576) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (33533539/33554432:ℚ) (9990132871181,9990132871184) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (20893/33554432:ℚ) (82986587,82986590) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (8367715/33554432:ℚ) (1106728117947,1106728117966) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw7,pw218,![pw242,pw243,pw244,pw245]⟩

private def shift_10111011 : Fin 3 → ℚ := ![(987131/1048576:ℚ), (16091697/16777216:ℚ), (-1986381/2097152:ℚ)]

private def mixed_10111011 : ℚ := (923/65536:ℚ)

private def form_10111011 : CornerBilinear := cornerBilinearOf 1 shift_10111011 mixed_10111011

private theorem check_10111011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10111011) (cross:=mixed_10111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10111011) (ps:=profiles) box_10111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt53 pt46 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw52,pw79,pw42,pw16] (by decide +kernel) (gx:=gap14Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_1011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1011101 :=
  adaptiveCornerCheck_split box_1011101 false check_10111010 check_10111011

private theorem check_101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_101110 :=
  adaptiveCornerCheck_split box_101110 false check_1011100 check_1011101

private def box_101111 : RayRectangle := box_10111.half true true

private def box_1011110 : RayRectangle := box_101111.half false false

private def pw246 := cornerPower qLo qHi (29786671/33554432:ℚ) (8279672938887,8279672938901) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (37322193/33554432:ℚ) (11837299291870,11837299291886) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (426543/33554432:ℚ) (9891190830,9891190833) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw40,pw0,![pw246,pw247,pw248,pw248]⟩

private def pw249 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw250 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private def shift_1011110 : Fin 3 → ℚ := ![(39105/32768:ℚ), (8819649/16777216:ℚ), (-1702173/4194304:ℚ)]

private def mixed_1011110 : ℚ := (-540593/524288:ℚ)

private def form_1011110 : CornerBilinear := cornerBilinearOf 1 shift_1011110 mixed_1011110

private theorem check_1011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1011110) (cross:=mixed_1011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1011110) (ps:=profiles) box_1011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt51 pt52 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw249,pw250,pw129,pw55] (by decide +kernel) (gx:=gap11Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private def box_1011111 : RayRectangle := box_101111.half false true

private def box_10111110 : RayRectangle := box_1011111.half true false

private def pw251 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (27016959/33554432:ℚ) (7093061836395,7093061836414) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (35897601/33554432:ℚ) (11129201941948,11129201941959) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (1851135/33554432:ℚ) (101303157913,101303157919) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (2343169/33554432:ℚ) (147186675358,147186675365) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw40,pw251,![pw252,pw253,pw254,pw255]⟩

private def pw256 := cornerPower qLo qHi (29263391/33554432:ℚ) (8050321423053,8050321423067) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (33651169/33554432:ℚ) (10045732781938,10045732781941) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (96737/33554432:ℚ) (941772424,941772427) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (4291041/33554432:ℚ) (384000454469,384000454480) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw7,pw251,![pw256,pw257,pw258,pw259]⟩

private def gap26Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw43.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10111110 : Fin 3 → ℚ := ![(5142117/1048576:ℚ), (16050543/16777216:ℚ), (-989761/1048576:ℚ)]

private def mixed_10111110 : ℚ := (-745251/131072:ℚ)

private def form_10111110 : CornerBilinear := cornerBilinearOf 1 shift_10111110 mixed_10111110

private theorem check_10111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10111110) (cross:=mixed_10111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10111110) (ps:=profiles) box_10111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt52 pt56 pt54 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw64,pw96,pw28,pw41] (by decide +kernel) (gx:=gap12Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private def box_10111111 : RayRectangle := box_1011111.half true true

private def pw260 := cornerPower qLo qHi (2017751/2097152:ℚ) (9406592343639,9406592343646) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (2176553/2097152:ℚ) (10606699022549,10606699022556) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (79401/2097152:ℚ) (55781999405,55781999410) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw260,pw261,pw262,pw262]⟩

private def gap27Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw64.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw64 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10111111 : Fin 3 → ℚ := ![(1607111/2097152:ℚ), (1082275/2097152:ℚ), (-923473/2097152:ℚ)]

private def mixed_10111111 : ℚ := (-250913/262144:ℚ)

private def form_10111111 : CornerBilinear := cornerBilinearOf 1 shift_10111111 mixed_10111111

private theorem check_10111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10111111) (cross:=mixed_10111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10111111) (ps:=profiles) box_10111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt56 pt55 pt57 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw227,pw112,pw55] (by decide +kernel) (gx:=gap12Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private theorem check_1011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1011111 :=
  adaptiveCornerCheck_split box_1011111 true check_10111110 check_10111111

private theorem check_101111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_101111 :=
  adaptiveCornerCheck_split box_101111 false check_1011110 check_1011111

private theorem check_10111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10111 :=
  adaptiveCornerCheck_split box_10111 true check_101110 check_101111

private theorem check_1011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1011 :=
  adaptiveCornerCheck_split box_1011 false check_10110 check_10111

private theorem check_101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_101 :=
  adaptiveCornerCheck_split box_101 false check_1010 check_1011

private theorem check_10 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10 :=
  adaptiveCornerCheck_split box_10 true check_100 check_101

private def box_11 : RayRectangle := box_1.half false true

private def box_110 : RayRectangle := box_11.half true false

private def box_1100 : RayRectangle := box_110.half false false

private def box_11000 : RayRectangle := box_1100.half true false

private def box_110000 : RayRectangle := box_11000.half false false

private def box_1100000 : RayRectangle := box_110000.half true false

private def pw263 := cornerPower qLo qHi (1114225/4194304:ℚ) (1223369596921,1223369596941) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (3080079/4194304:ℚ) (6129987954247,6129987954270) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (65649/4194304:ℚ) (13754927826,13754927830) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (4128655/4194304:ℚ) (9753060746025,9753060746030) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw263,pw264,pw265,pw266]⟩

private def pw267 := cornerPower qLo qHi (12184953/33554432:ℚ) (2007861416090,2007861416115) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (25563783/33554432:ℚ) (6497954564869,6497954564891) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (397959/33554432:ℚ) (8861401135,8861401138) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (29758087/33554432:ℚ) (8267083357774,8267083357787) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw15,pw40,![pw267,pw268,pw269,pw270]⟩

private def gap28Cap : ℚ := 4*(pw40.cert.values.hi)

private theorem gap28 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_uniform pw40 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000 : Fin 3 → ℚ := ![(231051/2097152:ℚ), (5797809/8388608:ℚ), (67405/2097152:ℚ)]

private def mixed_1100000 : ℚ := (-620703/262144:ℚ)

private def form_1100000 : CornerBilinear := cornerBilinearOf 1 shift_1100000 mixed_1100000

private theorem check_1100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000) (cross:=mixed_1100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000) (ps:=profiles) box_1100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt27 pt59 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw89,pw56,pw55,pw29] (by decide +kernel) (gx:=gap28Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_1100001 : RayRectangle := box_110000.half true true

private def pw271 := cornerPower qLo qHi (14745013/33554432:ℚ) (2716454225712,2716454225739) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (27198027/33554432:ℚ) (7168555007586,7168555007605) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (2032203/33554432:ℚ) (117451866416,117451866423) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw271,pw272,pw273,pw272]⟩

private def shift_1100001 : Fin 3 → ℚ := ![(-295541/2097152:ℚ), (11937709/16777216:ℚ), (-137343/1048576:ℚ)]

private def mixed_1100001 : ℚ := (-94111/262144:ℚ)

private def form_1100001 : CornerBilinear := cornerBilinearOf 1 shift_1100001 mixed_1100001

private theorem check_1100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100001) (cross:=mixed_1100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100001) (ps:=profiles) box_1100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt35 pt60 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw44,pw42,pw249] (by decide +kernel) (gx:=gap28Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private theorem check_110000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110000 :=
  adaptiveCornerCheck_split box_110000 true check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half false true

private def pw274 := cornerPower qLo qHi (13665799/33554432:ℚ) (2408144656833,2408144656859) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (19888633/33554432:ℚ) (4364995093066,4364995093093) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (3111417/33554432:ℚ) (230708677601,230708677610) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (36665849/33554432:ℚ) (11509059740189,11509059740203) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw274,pw275,pw276,pw277]⟩

private def pw278 := cornerPower qLo qHi (18383747/33554432:ℚ) (3853223193461,3853223193489) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (23559293/33554432:ℚ) (5709122383819,5709122383843) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (6782077/33554432:ℚ) (793272439653,793272439669) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (31947901/33554432:ℚ) (9251844267088,9251844267096) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw278,pw279,pw280,pw281]⟩

private def shift_110001 : Fin 3 → ℚ := ![(-557695/4194304:ℚ), (12615415/16777216:ℚ), (-1375087/2097152:ℚ)]

private def mixed_110001 : ℚ := (1113265/1048576:ℚ)

private def form_110001 : CornerBilinear := cornerBilinearOf 1 shift_110001 mixed_110001

private theorem check_110001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110001) (cross:=mixed_110001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110001) (ps:=profiles) box_110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt59 pt61 pt62 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw31,pw152,pw129,pw96] (by decide +kernel) (gx:=gap8Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private theorem check_11000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11000 :=
  adaptiveCornerCheck_split box_11000 false check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half true true

private def box_110010 : RayRectangle := box_11001.half false false

private def box_1100100 : RayRectangle := box_110010.half false false

private def box_11001000 : RayRectangle := box_1100100.half true false

private def box_110010000 : RayRectangle := box_11001000.half false false

private def pw282 := cornerPower qLo qHi (336387/1048576:ℚ) (1649710699169,1649710699192) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (974333/1048576:ℚ) (8901261943654,8901261943664) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (8707/1048576:ℚ) (5036383660,5036383663) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (777725/1048576:ℚ) (6227493864523,6227493864546) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw78,pw15,![pw282,pw283,pw284,pw285]⟩

private def pw286 := cornerPower qLo qHi (7073621/16777216:ℚ) (2543989194416,2543989194442) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (15995051/16777216:ℚ) (9271221664363,9271221664371) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (266411/16777216:ℚ) (14072996979,14072996982) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (10752171/16777216:ℚ) (4940235231528,4940235231555) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw78,pw173,![pw286,pw287,pw288,pw289]⟩

private def shift_110010000 : Fin 3 → ℚ := ![(-464639/1048576:ℚ), (14291763/16777216:ℚ), (-1451713/2097152:ℚ)]

private def mixed_110010000 : ℚ := (166007/131072:ℚ)

private def form_110010000 : CornerBilinear := cornerBilinearOf 1 shift_110010000 mixed_110010000

private theorem check_110010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110010000) (cross:=mixed_110010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110010000) (ps:=profiles) box_110010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt44 pt64 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw97,pw29,pw112,pw43] (by decide +kernel) (gx:=gap9Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_110010001 : RayRectangle := box_11001000.half false true

private def pw290 := cornerPower qLo qHi (3098277/8388608:ℚ) (2062496946991,2062496947016) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (7387483/8388608:ℚ) (8175616689752,8175616689767) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (47451/8388608:ℚ) (2740846387,2740846390) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (6338907/8388608:ℚ) (6414294020173,6414294020195) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw40,pw15,![pw290,pw291,pw292,pw293]⟩

private def pw294 := cornerPower qLo qHi (15309931/33554432:ℚ) (2883246514011,2883246514038) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (30827413/33554432:ℚ) (8742850965984,8742850965995) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (1467285/33554432:ℚ) (70091094134,70091094139) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (22438805/33554432:ℚ) (5284787608598,5284787608624) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw40,pw173,![pw294,pw295,pw296,pw297]⟩

private def shift_110010001 : Fin 3 → ℚ := ![(-756109/524288:ℚ), (7669671/8388608:ℚ), (-1751741/2097152:ℚ)]

private def mixed_110010001 : ℚ := (466035/131072:ℚ)

private def form_110010001 : CornerBilinear := cornerBilinearOf 1 shift_110010001 mixed_110010001

private theorem check_110010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110010001) (cross:=mixed_110010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110010001) (ps:=profiles) box_110010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt64 pt65 pt66 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw44,pw112,pw52] (by decide +kernel) (gx:=gap10Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private theorem check_11001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11001000 :=
  adaptiveCornerCheck_split box_11001000 false check_110010000 check_110010001

private def box_11001001 : RayRectangle := box_1100100.half true true

private def box_110010010 : RayRectangle := box_11001001.half false false

private def box_1100100100 : RayRectangle := box_110010010.half false false

private def pw298 := cornerPower qLo qHi (6730511/16777216:ℚ) (2351202206760,2351202206786) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (16338161/16777216:ℚ) (9588406186670,9588406186675) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (85233/16777216:ℚ) (2311629964,2311629967) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (10570993/16777216:ℚ) (4808947181292,4808947181319) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw106,pw173,![pw298,pw299,pw300,pw301]⟩

private def pw302 := cornerPower qLo qHi (17144127/33554432:ℚ) (3449611822607,3449611822634) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (33187521/33554432:ℚ) (9827242655806,9827242655810) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (681665/33554432:ℚ) (20795046967,20795046971) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (17458881/33554432:ℚ) (3550528992145,3550528992173) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw106,pw3,![pw302,pw303,pw304,pw305]⟩

private def gap29Cap : ℚ := 4*(pw161.cert.values.hi)

private theorem gap29 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_uniform pw161 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1100100100 : Fin 3 → ℚ := ![(-104545/131072:ℚ), (15307977/16777216:ℚ), (-1790451/2097152:ℚ)]

private def mixed_1100100100 : ℚ := (102249/32768:ℚ)

private def form_1100100100 : CornerBilinear := cornerBilinearOf 1 shift_1100100100 mixed_1100100100

private theorem check_1100100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1100100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100100100) (cross:=mixed_1100100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100100100) (ps:=profiles) box_1100100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt46 pt68 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw57,pw29,pw162,pw113] (by decide +kernel) (gx:=gap29Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_1100100101 : RayRectangle := box_110010010.half false true

private def pw306 := cornerPower qLo qHi (4312653/8388608:ℚ) (3483633039909,3483633039937) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (8270259/8388608:ℚ) (9777313254725,9777313254730) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (405939/8388608:ℚ) (82302146219,82302146225) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (4600243/8388608:ℚ) (3858947031522,3858947031550) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw78,pw3,![pw306,pw307,pw308,pw309]⟩

private def gap30Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw162.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw162 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100100101 : Fin 3 → ℚ := ![(-1901137/524288:ℚ), (8395467/8388608:ℚ), (-270711/262144:ℚ)]

private def mixed_1100100101 : ℚ := (579735/65536:ℚ)

private def form_1100100101 : CornerBilinear := cornerBilinearOf 1 shift_1100100101 mixed_1100100101

private theorem check_1100100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1100100101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100100101) (cross:=mixed_1100100101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100100101) (ps:=profiles) box_1100100101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt68 pt69 pt65 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw57,pw29,pw112,pw113] (by decide +kernel) (gx:=gap30Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_110010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110010010 :=
  adaptiveCornerCheck_split box_110010010 false check_1100100100 check_1100100101

private def box_110010011 : RayRectangle := box_11001001.half false true

private def pw310 := cornerPower qLo qHi (2242005/4194304:ℚ) (3705554679203,3705554679231) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (4049451/4194304:ℚ) (9458178771386,9458178771393) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (379435/4194304:ℚ) (221848217566,221848217574) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (2476587/4194304:ℚ) (4338609568209,4338609568237) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw40,pw3,![pw310,pw311,pw312,pw313]⟩

private def shift_110010011 : Fin 3 → ℚ := ![(-193237/131072:ℚ), (3633639/4194304:ℚ), (-1483479/2097152:ℚ)]

private def mixed_110010011 : ℚ := (477261/131072:ℚ)

private def form_110010011 : CornerBilinear := cornerBilinearOf 1 shift_110010011 mixed_110010011

private theorem check_110010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110010011) (cross:=mixed_110010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110010011) (ps:=profiles) box_110010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt65 pt70 pt67 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw31,pw29,pw42,pw107] (by decide +kernel) (gx:=gap10Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_11001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11001001 :=
  adaptiveCornerCheck_split box_11001001 false check_110010010 check_110010011

private theorem check_1100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1100100 :=
  adaptiveCornerCheck_split box_1100100 true check_11001000 check_11001001

private def box_1100101 : RayRectangle := box_110010.half false true

private def pw314 := cornerPower qLo qHi (19704515/33554432:ℚ) (4301122426525,4301122426553) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (30627133/33554432:ℚ) (8652995232434,8652995232445) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (5461309/33554432:ℚ) (562770515926,562770515940) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (22238525/33554432:ℚ) (5210220425064,5210220425090) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw314,pw315,pw316,pw317]⟩

private def shift_1100101 : Fin 3 → ℚ := ![(-838183/2097152:ℚ), (12862375/16777216:ℚ), (-966029/2097152:ℚ)]

private def mixed_1100101 : ℚ := (291715/262144:ℚ)

private def form_1100101 : CornerBilinear := cornerBilinearOf 1 shift_1100101 mixed_1100101

private theorem check_1100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1100101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100101) (cross:=mixed_1100101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100101) (ps:=profiles) box_1100101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt66 pt71 pt61 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw69,pw44,pw124,pw152] (by decide +kernel) (gx:=gap7Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_110010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110010 :=
  adaptiveCornerCheck_split box_110010 false check_1100100 check_1100101

private def box_110011 : RayRectangle := box_11001.half false true

private def pw318 := cornerPower qLo qHi (2866985/4194304:ℚ) (5471539505245,5471539505271) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (3424471/4194304:ℚ) (7251336174533,7251336174552) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (1327319/4194304:ℚ) (1614427910909,1614427910932) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw318,pw319,pw320,pw319]⟩

private def shift_110011 : Fin 3 → ℚ := ![(148201/4194304:ℚ), (689863/1048576:ℚ), (-1172567/4194304:ℚ)]

private def mixed_110011 : ℚ := (407369/1048576:ℚ)

private def form_110011 : CornerBilinear := cornerBilinearOf 1 shift_110011 mixed_110011

private theorem check_110011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110011) (cross:=mixed_110011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110011) (ps:=profiles) box_110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt61 pt72 pt63 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw107,pw56,pw17,pw44] (by decide +kernel) (gx:=gap8Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_11001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11001 :=
  adaptiveCornerCheck_split box_11001 false check_110010 check_110011

private theorem check_1100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1100 :=
  adaptiveCornerCheck_split box_1100 true check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half false true

private def pw321 := cornerPower qLo qHi (7051579/8388608:ℚ) (7594308603166,7594308603183) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (5531333/8388608:ℚ) (5168250209391,5168250209417) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (9725637/8388608:ℚ) (12641517732154,12641517732177) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw321,pw322,pw322,pw323]⟩

private def gap31Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap31 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw324 := cornerPower (2-qHi) (2-qLo) (16/23:ℚ) (8601750288023,8601750288059) (by decide +kernel)

private def shift_1101 : Fin 3 → ℚ := ![(1380659/4194304:ℚ), (8738707/16777216:ℚ), (-1238327/8388608:ℚ)]

private def mixed_1101 : ℚ := (178427/2097152:ℚ)

private def form_1101 : CornerBilinear := cornerBilinearOf 1 shift_1101 mixed_1101

private theorem check_1101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1101) (cross:=mixed_1101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1101) (ps:=profiles) box_1101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt62 pt73 pt14 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw231,pw231,pw107,pw324] (by decide +kernel) (gx:=gap23Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private theorem check_110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110 :=
  adaptiveCornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half true true

private def box_1110 : RayRectangle := box_111.half false false

private def box_11100 : RayRectangle := box_1110.half false false

private def box_111000 : RayRectangle := box_11100.half true false

private def box_1110000 : RayRectangle := box_111000.half false false

private def box_11100000 : RayRectangle := box_1110000.half false false

private def box_111000000 : RayRectangle := box_11100000.half true false

private def pw325 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (21212827/33554432:ℚ) (4834511434750,4834511434777) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (33313125/33554432:ℚ) (9886257267270,9886257267274) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (241307/33554432:ℚ) (4009960671,4009960675) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (12341605/33554432:ℚ) (2048928314058,2048928314083) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw7,pw325,![pw326,pw327,pw328,pw329]⟩

private def pw330 := cornerPower qLo qHi (10638449/16777216:ℚ) (4857675664573,4857675664599) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (16624527/16777216:ℚ) (9856137432116,9856137432120) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (895887/16777216:ℚ) (96202876659,96202876665) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (7187343/16777216:ℚ) (2609117504891,2609117504917) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw78,pw325,![pw330,pw331,pw332,pw333]⟩

private def gap32Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw16.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111000000 : Fin 3 → ℚ := ![(150055/1048576:ℚ), (16530269/16777216:ℚ), (-262003/262144:ℚ)]

private def mixed_111000000 : ℚ := (83445/65536:ℚ)

private def form_111000000 : CornerBilinear := cornerBilinearOf 1 shift_111000000 mixed_111000000

private theorem check_111000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111000000) (cross:=mixed_111000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111000000) (ps:=profiles) box_111000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt75 pt70 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw113,pw29,pw112,pw31] (by decide +kernel) (gx:=gap9Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private def box_111000001 : RayRectangle := box_11100000.half true true

private def pw334 := cornerPower qLo qHi (25389529/33554432:ℚ) (6427892042823,6427892042845) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (33330727/33554432:ℚ) (9894537921452,9894537921456) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (1873447/33554432:ℚ) (103245242695,103245242702) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (10262055/33554432:ℚ) (1529368501863,1529368501885) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw78,pw218,![pw334,pw335,pw336,pw337]⟩

private def gap33Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw18.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111000001 : Fin 3 → ℚ := ![(839105/524288:ℚ), (15433839/16777216:ℚ), (-938369/1048576:ℚ)]

private def mixed_111000001 : ℚ := (-138741/131072:ℚ)

private def form_111000001 : CornerBilinear := cornerBilinearOf 1 shift_111000001 mixed_111000001

private theorem check_111000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111000001) (cross:=mixed_111000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111000001) (ps:=profiles) box_111000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt75 pt54 pt76 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw52,pw29,pw112,pw97] (by decide +kernel) (gx:=gap9Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private theorem check_11100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100000 :=
  adaptiveCornerCheck_split box_11100000 true check_111000000 check_111000001

private def box_11100001 : RayRectangle := box_1110000.half false true

private def box_111000010 : RayRectangle := box_11100001.half true false

private def pw338 := cornerPower qLo qHi (21313427/33554432:ℚ) (4870900642303,4870900642330) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (33212525/33554432:ℚ) (9838980302391,9838980302395) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (3852397/33554432:ℚ) (323672173285,323672173296) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (16435309/33554432:ℚ) (3226309116313,3226309116340) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw40,pw325,![pw338,pw339,pw340,pw341]⟩

private def shift_111000010 : Fin 3 → ℚ := ![(-17441/8192:ℚ), (4728193/4194304:ℚ), (-2578033/2097152:ℚ)]

private def mixed_111000010 : ℚ := (648899/131072:ℚ)

private def form_111000010 : CornerBilinear := cornerBilinearOf 1 shift_111000010 mixed_111000010

private theorem check_111000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111000010) (cross:=mixed_111000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111000010) (ps:=profiles) box_111000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt70 pt76 pt71 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw113,pw29,pw28,pw69] (by decide +kernel) (gx:=gap10Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private def box_111000011 : RayRectangle := box_11100001.half true true

private def pw342 := cornerPower qLo qHi (25485109/33554432:ℚ) (6466287303423,6466287303445) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (33235147/33554432:ℚ) (9849604219868,9849604219872) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (3875019/33554432:ℚ) (326689824049,326689824059) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (12263627/33554432:ℚ) (2028447737029,2028447737053) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw40,pw218,![pw342,pw343,pw344,pw345]⟩

private def shift_111000011 : Fin 3 → ℚ := ![(653651/524288:ℚ), (15804747/16777216:ℚ), (-489107/524288:ℚ)]

private def mixed_111000011 : ℚ := (-59051/131072:ℚ)

private def form_111000011 : CornerBilinear := cornerBilinearOf 1 shift_111000011 mixed_111000011

private theorem check_111000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111000011) (cross:=mixed_111000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111000011) (ps:=profiles) box_111000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt76 pt77 pt78 pt79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw52,pw29,pw28,pw16] (by decide +kernel) (gx:=gap10Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private theorem check_11100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100001 :=
  adaptiveCornerCheck_split box_11100001 true check_111000010 check_111000011

private theorem check_1110000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110000 :=
  adaptiveCornerCheck_split box_1110000 false check_11100000 check_11100001

private def box_1110001 : RayRectangle := box_111000.half false true

private def box_11100010 : RayRectangle := box_1110001.half true false

private def pw346 := cornerPower qLo qHi (11055539/16777216:ℚ) (5162973931844,5162973931870) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (16207437/16777216:ℚ) (9467095539237,9467095539243) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (3624525/16777216:ℚ) (881570222912,881570222929) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (9915981/16777216:ℚ) (4345298257546,4345298257573) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw15,pw325,![pw346,pw347,pw348,pw349]⟩

private def shift_11100010 : Fin 3 → ℚ := ![(-3554619/2097152:ℚ), (18002495/16777216:ℚ), (-2251059/2097152:ℚ)]

private def mixed_11100010 : ℚ := (121353/32768:ℚ)

private def form_11100010 : CornerBilinear := cornerBilinearOf 1 shift_11100010 mixed_11100010

private theorem check_11100010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11100010) (cross:=mixed_11100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11100010) (ps:=profiles) box_11100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt71 pt78 pt72 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw107,pw29,pw129,pw107] (by decide +kernel) (gx:=gap7Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private def box_11100011 : RayRectangle := box_1110001.half true true

private def pw350 := cornerPower qLo qHi (25544561/33554432:ℚ) (6490212200957,6490212200979) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (33175695/33554432:ℚ) (9821692969123,9821692969127) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (8009871/33554432:ℚ) (1032657260917,1032657260935) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (16398479/33554432:ℚ) (3214857573961,3214857573989) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw15,pw218,![pw350,pw351,pw352,pw353]⟩

private def shift_11100011 : Fin 3 → ℚ := ![(-1195747/1048576:ℚ), (20810845/16777216:ℚ), (-2812729/2097152:ℚ)]

private def mixed_11100011 : ℚ := (738199/262144:ℚ)

private def form_11100011 : CornerBilinear := cornerBilinearOf 1 shift_11100011 mixed_11100011

private theorem check_11100011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11100011) (cross:=mixed_11100011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11100011) (ps:=profiles) box_11100011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt78 pt79 pt80 pt81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw52,pw29,pw41,pw69] (by decide +kernel) (gx:=gap7Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private theorem check_1110001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110001 :=
  adaptiveCornerCheck_split box_1110001 true check_11100010 check_11100011

private theorem check_111000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111000 :=
  adaptiveCornerCheck_split box_111000 false check_1110000 check_1110001

private def box_111001 : RayRectangle := box_11100.half true true

private def box_1110010 : RayRectangle := box_111001.half false false

private def box_11100100 : RayRectangle := box_1110010.half false false

private def pw354 := cornerPower qLo qHi (4138249/4194304:ℚ) (9789006369179,9789006369183) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (4250359/4194304:ℚ) (10212649628478,10212649628482) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (318199/4194304:ℚ) (167843166212,167843166220) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw78,pw0,![pw354,pw355,pw356,pw356]⟩

private def shift_11100100 : Fin 3 → ℚ := ![(337907/131072:ℚ), (3220599/4194304:ℚ), (-2902995/4194304:ℚ)]

private def mixed_11100100 : ℚ := (-154791/65536:ℚ)

private def form_11100100 : CornerBilinear := cornerBilinearOf 1 shift_11100100 mixed_11100100

private theorem check_11100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11100100) (cross:=mixed_11100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11100100) (ps:=profiles) box_11100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt54 pt58 pt77 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw237,pw42,pw63] (by decide +kernel) (gx:=gap9Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private def box_11100101 : RayRectangle := box_1110010.half false true

private def pt83 : CornerPoint qLo qHi := ⟨pw40,pw0,![pw0,pw0,pw40,pw40]⟩

private def shift_11100101 : Fin 3 → ℚ := ![(251447/131072:ℚ), (3393519/4194304:ℚ), (-3169299/4194304:ℚ)]

private def mixed_11100101 : ℚ := (-88215/65536:ℚ)

private def form_11100101 : CornerBilinear := cornerBilinearOf 1 shift_11100101 mixed_11100101

private theorem check_11100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11100101) (cross:=mixed_11100101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11100101) (ps:=profiles) box_11100101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt77 pt82 pt79 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw79,pw28,pw89] (by decide +kernel) (gx:=gap10Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private theorem check_1110010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110010 :=
  adaptiveCornerCheck_split box_1110010 false check_11100100 check_11100101

private def box_1110011 : RayRectangle := box_111001.half false true

private def pt84 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw0,pw0,pw15,pw15]⟩

private def shift_1110011 : Fin 3 → ℚ := ![(116209/131072:ℚ), (3934471/4194304:ℚ), (-3934471/4194304:ℚ)]

private def mixed_1110011 : ℚ := (14863/131072:ℚ)

private def form_1110011 : CornerBilinear := cornerBilinearOf 1 shift_1110011 mixed_1110011

private theorem check_1110011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110011) (cross:=mixed_1110011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110011) (ps:=profiles) box_1110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt79 pt83 pt81 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw29,pw41,pw16] (by decide +kernel) (gx:=gap7Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private theorem check_111001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111001 :=
  adaptiveCornerCheck_split box_111001 false check_1110010 check_1110011

private theorem check_11100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100 :=
  adaptiveCornerCheck_split box_11100 true check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half false true

private def box_111010 : RayRectangle := box_11101.half true false

private def box_1110100 : RayRectangle := box_111010.half true false

private def pw357 := cornerPower qLo qHi (12540055/16777216:ℚ) (6304175866146,6304175866169) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (14722921/16777216:ℚ) (8130018862750,8130018862764) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (6334313/16777216:ℚ) (2135642556500,2135642556525) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (12625769/16777216:ℚ) (6372608960598,6372608960620) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw3,pw325,![pw357,pw358,pw359,pw360]⟩

private def shift_1110100 : Fin 3 → ℚ := ![(-86393/4194304:ℚ), (5489825/8388608:ℚ), (-17867/65536:ℚ)]

private def mixed_1110100 : ℚ := (262333/524288:ℚ)

private def form_1110100 : CornerBilinear := cornerBilinearOf 1 shift_1110100 mixed_1110100

private theorem check_1110100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110100) (cross:=mixed_1110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110100) (ps:=profiles) box_1110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt72 pt80 pt73 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw43,pw44,pw182,pw231] (by decide +kernel) (gx:=gap8Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private def box_1110101 : RayRectangle := box_111010.half true true

private def box_11101010 : RayRectangle := box_1110101.half false false

private def pw361 := cornerPower qLo qHi (23644605/33554432:ℚ) (5741924035446,5741924035471) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (30881347/33554432:ℚ) (8767106996982,8767106996993) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (9909827/33554432:ℚ) (1447008259617,1447008259639) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (22492739/33554432:ℚ) (5304934801297,5304934801323) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw173,pw325,![pw361,pw362,pw363,pw364]⟩

private def pw365 := cornerPower qLo qHi (3246945/4194304:ℚ) (6664629145845,6664629145866) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (4093087/4194304:ℚ) (9620225358240,9620225358246) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (1471647/4194304:ℚ) (1901384250934,1901384250958) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (2520223/4194304:ℚ) (4460392895238,4460392895265) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw173,pw218,![pw365,pw366,pw367,pw368]⟩

private def shift_11101010 : Fin 3 → ℚ := ![(-4949015/2097152:ℚ), (25925887/16777216:ℚ), (-3541387/2097152:ℚ)]

private def mixed_11101010 : ℚ := (17227/4096:ℚ)

private def form_11101010 : CornerBilinear := cornerBilinearOf 1 shift_11101010 mixed_11101010

private theorem check_11101010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101010) (cross:=mixed_11101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101010) (ps:=profiles) box_11101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt80 pt81 pt86 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw52,pw29,pw89,pw107] (by decide +kernel) (gx:=gap19Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private def box_11101011 : RayRectangle := box_1110101.half false true

private def pw369 := cornerPower qLo qHi (1711567/2097152:ℚ) (7246849491936,7246849491955) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (1958449/2097152:ℚ) (8972193911816,8972193911826) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (909873/2097152:ℚ) (2662040914725,2662040914751) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (1434161/2097152:ℚ) (5475584274451,5475584274476) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw3,pw218,![pw369,pw370,pw371,pw372]⟩

private def shift_11101011 : Fin 3 → ℚ := ![(265841/1048576:ℚ), (2370949/4194304:ℚ), (-155891/1048576:ℚ)]

private def mixed_11101011 : ℚ := (25993/262144:ℚ)

private def form_11101011 : CornerBilinear := cornerBilinearOf 1 shift_11101011 mixed_11101011

private theorem check_11101011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101011) (cross:=mixed_11101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101011) (ps:=profiles) box_11101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt86 pt87 pt85 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw231,pw29,pw97,pw52] (by decide +kernel) (gx:=gap20Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private theorem check_1110101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110101 :=
  adaptiveCornerCheck_split box_1110101 false check_11101010 check_11101011

private theorem check_111010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111010 :=
  adaptiveCornerCheck_split box_111010 true check_1110100 check_1110101

private def box_111011 : RayRectangle := box_11101.half true true

private def box_1110110 : RayRectangle := box_111011.half false false

private def pt89 : CornerPoint qLo qHi := ⟨pw173,pw0,![pw0,pw0,pw173,pw173]⟩

private def shift_1110110 : Fin 3 → ℚ := ![(93289/524288:ℚ), (4677565/4194304:ℚ), (-4677565/4194304:ℚ)]

private def mixed_1110110 : ℚ := (430999/524288:ℚ)

private def form_1110110 : CornerBilinear := cornerBilinearOf 1 shift_1110110 mixed_1110110

private theorem check_1110110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110110) (cross:=mixed_1110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110110) (ps:=profiles) box_1110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt81 pt84 pt87 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw29,pw89,pw18] (by decide +kernel) (gx:=gap19Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private def box_1110111 : RayRectangle := box_111011.half false true

private def box_11101110 : RayRectangle := box_1110111.half true false

private def pw373 := cornerPower qLo qHi (232477/262144:ℚ) (8266629394663,8266629394676) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (259043/262144:ℚ) (9813158584158,9813158584162) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (95203/262144:ℚ) (2008130692482,2008130692507) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (127971/262144:ℚ) (3209206997157,3209206997185) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw173,pw251,![pw373,pw374,pw375,pw376]⟩

private def pw377 := cornerPower qLo qHi (29808523/33554432:ℚ) (8289302235472,8289302235486) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (33106037/33554432:ℚ) (9789027458552,9789027458557) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (16328821/33554432:ℚ) (3193239951097,3193239951125) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (20523125/33554432:ℚ) (4587756511410,4587756511437) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw3,pw251,![pw377,pw378,pw379,pw380]⟩

private def shift_11101110 : Fin 3 → ℚ := ![(-3730315/1048576:ℚ), (21081989/8388608:ℚ), (-5758479/2097152:ℚ)]

private def mixed_11101110 : ℚ := (1358045/262144:ℚ)

private def form_11101110 : CornerBilinear := cornerBilinearOf 1 shift_11101110 mixed_11101110

private theorem check_11101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101110) (cross:=mixed_11101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101110) (ps:=profiles) box_11101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt87 pt90 pt88 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw249,pw29,pw16,pw107] (by decide +kernel) (gx:=gap20Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private def box_11101111 : RayRectangle := box_1110111.half true true

private def pw381 := cornerPower qLo qHi (33871649/33554432:ℚ) (10150253011645,10150253011649) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (33237215/33554432:ℚ) (9850575621001,9850575621005) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (16459999/33554432:ℚ) (3233994382641,3233994382668) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw381,pw382,pw383,pw383]⟩

private def shift_11101111 : Fin 3 → ℚ := ![(3905935/2097152:ℚ), (8175443/16777216:ℚ), (-451487/1048576:ℚ)]

private def mixed_11101111 : ℚ := (-132875/131072:ℚ)

private def form_11101111 : CornerBilinear := cornerBilinearOf 1 shift_11101111 mixed_11101111

private theorem check_11101111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101111) (cross:=mixed_11101111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101111) (ps:=profiles) box_11101111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt90 pt89 pt91 pt92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw29,pw16,pw18] (by decide +kernel) (gx:=gap20Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private theorem check_1110111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110111 :=
  adaptiveCornerCheck_split box_1110111 true check_11101110 check_11101111

private theorem check_111011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111011 :=
  adaptiveCornerCheck_split box_111011 false check_1110110 check_1110111

private theorem check_11101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101 :=
  adaptiveCornerCheck_split box_11101 true check_111010 check_111011

private theorem check_1110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110 :=
  adaptiveCornerCheck_split box_1110 false check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def pw384 := cornerPower qLo qHi (4076505/4194304:ℚ) (9558526805105,9558526805111) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (3263527/4194304:ℚ) (6718655382674,6718655382695) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (4312103/4194304:ℚ) (10448786727211,10448786727217) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw0,pw218,![pw384,pw385,pw385,pw386]⟩

private def shift_11110 : Fin 3 → ℚ := ![(757809/2097152:ℚ), (2024273/4194304:ℚ), (-74589/1048576:ℚ)]

private def mixed_11110 : ℚ := (10867/524288:ℚ)

private def form_11110 : CornerBilinear := cornerBilinearOf 1 shift_11110 mixed_11110

private theorem check_11110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11110) (cross:=mixed_11110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11110) (ps:=profiles) box_11110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt73 pt88 pt74 pt93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw56,pw52,pw250] (by decide +kernel) (gx:=gap23Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half false false

private def box_1111100 : RayRectangle := box_111110.half true false

private def pw387 := cornerPower qLo qHi (30101109/33554432:ℚ) (8418630478581,8418630478594) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (28619147/33554432:ℚ) (7771231724935,7771231724951) (by decide +kernel)

private def pw389 := cornerPower qLo qHi (20230539/33554432:ℚ) (4484525276895,4484525276922) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw218,pw218,![pw387,pw388,pw389,pw388]⟩

private def pw390 := cornerPower qLo qHi (4036191/4194304:ℚ) (9409137969979,9409137969985) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (3828129/4194304:ℚ) (8652054434294,8652054434306) (by decide +kernel)

private def pw392 := cornerPower qLo qHi (2779553/4194304:ℚ) (5209440265995,5209440266021) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (3303841/4194304:ℚ) (6850673535496,6850673535516) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw218,pw251,![pw390,pw391,pw392,pw393]⟩

private def shift_1111100 : Fin 3 → ℚ := ![(68075/4194304:ℚ), (3046327/4194304:ℚ), (-796363/2097152:ℚ)]

private def mixed_1111100 : ℚ := (29379/65536:ℚ)

private def form_1111100 : CornerBilinear := cornerBilinearOf 1 shift_1111100 mixed_1111100

private theorem check_1111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111100) (cross:=mixed_1111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111100) (ps:=profiles) box_1111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt88 pt91 pt94 pt95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw29,pw107,pw64] (by decide +kernel) (gx:=gap24Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private def box_1111101 : RayRectangle := box_111110.half true true

private def box_11111010 : RayRectangle := box_1111101.half false false

private def pw394 := cornerPower qLo qHi (31010685/33554432:ℚ) (8825375863738,8825375863749) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (31903875/33554432:ℚ) (9231644838171,9231644838179) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (19320963/33554432:ℚ) (4169183494669,4169183494697) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (23515267/33554432:ℚ) (5692221951194,5692221951219) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw325,pw251,![pw394,pw395,pw396,pw397]⟩

private def pw398 := cornerPower qLo qHi (8495381/8388608:ℚ) (10202489030815,10202489030819) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (8281835/8388608:ℚ) (9799013050868,9799013050872) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (5136107/8388608:ℚ) (4595306537281,4595306537308) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw325,pw0,![pw398,pw399,pw400,pw400]⟩

private def shift_11111010 : Fin 3 → ℚ := ![(-6751019/2097152:ℚ), (50803259/16777216:ℚ), (-3167561/1048576:ℚ)]

private def mixed_11111010 : ℚ := (1092287/262144:ℚ)

private def form_11111010 : CornerBilinear := cornerBilinearOf 1 shift_11111010 mixed_11111010

private theorem check_11111010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111010) (cross:=mixed_11111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111010) (ps:=profiles) box_11111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt91 pt92 pt96 pt97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw29,pw18,pw134] (by decide +kernel) (gx:=gap32Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private def box_11111011 : RayRectangle := box_1111101.half false true

private def pw401 := cornerPower qLo qHi (34561495/33554432:ℚ) (10479850437138,10479850437144) (by decide +kernel)

private def pw402 := cornerPower qLo qHi (32547369/33554432:ℚ) (9528501354761,9528501354767) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (24158761/33554432:ℚ) (5941075945070,5941075945094) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw218,pw0,![pw401,pw402,pw403,pw403]⟩

private def shift_11111011 : Fin 3 → ℚ := ![(-4073795/2097152:ℚ), (37417139/16777216:ℚ), (-4368047/2097152:ℚ)]

private def mixed_11111011 : ℚ := (87359/32768:ℚ)

private def form_11111011 : CornerBilinear := cornerBilinearOf 1 shift_11111011 mixed_11111011

private theorem check_11111011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111011) (cross:=mixed_11111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111011) (ps:=profiles) box_11111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt96 pt97 pt95 pt98 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw29,pw43,pw152] (by decide +kernel) (gx:=gap33Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private theorem check_1111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1111101 :=
  adaptiveCornerCheck_split box_1111101 false check_11111010 check_11111011

private theorem check_111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111110 :=
  adaptiveCornerCheck_split box_111110 true check_1111100 check_1111101

private def box_111111 : RayRectangle := box_11111.half false true

private def pw404 := cornerPower qLo qHi (36988209/33554432:ℚ) (11669847216345,11669847216360) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (30120655/33554432:ℚ) (8427296470972,8427296470985) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw404,pw405,pw405,pw405]⟩

private def shift_111111 : Fin 3 → ℚ := ![(715361/2097152:ℚ), (8348011/16777216:ℚ), (-518733/4194304:ℚ)]

private def mixed_111111 : ℚ := (84217/1048576:ℚ)

private def form_111111 : CornerBilinear := cornerBilinearOf 1 shift_111111 mixed_111111

private theorem check_111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111111) (cross:=mixed_111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111111) (ps:=profiles) box_111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt94 pt98 pt93 pt99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw227,pw29,pw249,pw79] (by decide +kernel) (gx:=gap25Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private theorem check_11111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11111 :=
  adaptiveCornerCheck_split box_11111 false check_111110 check_111111

private theorem check_1111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1111 :=
  adaptiveCornerCheck_split box_1111 true check_11110 check_11111

private theorem check_111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111 :=
  adaptiveCornerCheck_split box_111 false check_1110 check_1111

private theorem check_11 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11 :=
  adaptiveCornerCheck_split box_11 true check_110 check_111

private theorem check_1 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_split box_1 false check_10 check_11

private theorem check_root : AdaptiveCornerCheck 1 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root true check_0 check_1

def weights : Fin 8 → Fin 4 → ℚ := ![![(11/25:ℚ), (53/200:ℚ), (53/200:ℚ), (3/100:ℚ)], ![(11/25:ℚ), (11/40:ℚ), (11/40:ℚ), (1/100:ℚ)], ![(11/25:ℚ), (151/400:ℚ), (61/400:ℚ), (3/100:ℚ)], ![(11/25:ℚ), (159/400:ℚ), (61/400:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (1/4:ℚ), (1/4:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (13/50:ℚ), (13/50:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (139/400:ℚ), (61/400:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (147/400:ℚ), (61/400:ℚ), (1/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(288852007/1000000000:ℚ), (57178829/200000000:ℚ), (53156731/125000000:ℚ)], ![(282670777/1000000000:ℚ), (140456561/500000000:ℚ), (436416101/1000000000:ℚ)], ![(2232653/12500000:ℚ), (390624873/1000000000:ℚ), (430762887/1000000000:ℚ)], ![(161179587/1000000000:ℚ), (402453559/1000000000:ℚ), (218183427/500000000:ℚ)], ![(138354603/500000000:ℚ), (274545119/1000000000:ℚ), (17949827/40000000:ℚ)], ![(267683731/1000000000:ℚ), (66653157/250000000:ℚ), (465703641/1000000000:ℚ)], ![(5634237/31250000:ℚ), (91896553/250000000:ℚ), (113029551/250000000:ℚ)], ![(161179587/1000000000:ℚ), (1490411/4000000:ℚ), (466217663/1000000000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 8, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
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


end HlawkaSeamThinStrip101Chart1
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaSeamThinStrip100100Chart2

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(283/640:ℚ), (283/640:ℚ), (137/1600:ℚ), (3/100:ℚ)],![(28598917/250000000:ℚ), (111201299/250000000:ℚ), (13774973/31250000:ℚ)]⟩,
  ⟨![(1479/3200:ℚ), (283/640:ℚ), (137/1600:ℚ), (1/100:ℚ)],![(2974217/31250000:ℚ), (2219657/5000000:ℚ), (57611707/125000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (663/1600:ℚ), (137/1600:ℚ), (3/100:ℚ)],![(57330811/500000000:ℚ), (213102817/500000000:ℚ), (57391593/125000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (139/320:ℚ), (137/1600:ℚ), (1/100:ℚ)],![(595177/6250000:ℚ), (438460697/1000000000:ℚ), (466310983/1000000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (283/640:ℚ), (37/640:ℚ), (3/100:ℚ)],![(87418789/1000000000:ℚ), (90151639/200000000:ℚ), (57727877/125000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (283/640:ℚ), (249/3200:ℚ), (1/100:ℚ)],![(87445589/1000000000:ℚ), (444817309/1000000000:ℚ), (233868551/500000000:ℚ)]⟩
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

private def pw4 := cornerPower qLo qHi (12683501/33554432:ℚ) (2139618352685,2139618352710) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (20870931/33554432:ℚ) (4711594897607,4711594897634) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (46237933/33554432:ℚ) (16622780955782,16622780955842) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw4,pw6]⟩

private def pw7 := cornerPower qLo qHi (1150787/33554432:ℚ) (47689013685,47689013689) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (65958077/33554432:ℚ) (29188728158981,29188728159195) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw7,pw7,pw8,pw7]⟩

private def pw9 := cornerPower qLo qHi (21269083/33554432:ℚ) (4854848041502,4854848041528) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (12285349/33554432:ℚ) (2034145292566,2034145292591) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (45839781/33554432:ℚ) (16396485055182,16396485055240) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw9,pw10,pw11,pw10]⟩

private def gap0Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw12 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def gap1Cap : ℚ := 4*(pw12.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw12 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw13 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def pw14 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def pw15 := cornerPower (2-qHi) (2-qLo) (32/63:ℚ) (7549181744902,7549181744960) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def shift_0 : Fin 3 → ℚ := ![(12484425/16777216:ℚ), (576893/33554432:ℚ), (-49769/4194304:ℚ)]

private def mixed_0 : ℚ := (-7259053/33554432:ℚ)

private def form_0 : CornerBilinear := cornerBilinearOf 2 shift_0 mixed_0

private theorem check_0 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0) (cross:=mixed_0)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0) (ps:=profiles) box_0 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw13,pw14,pw15,pw16] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_1 : RayRectangle := box_root.half true true

private def box_10 : RayRectangle := box_1.half true false

private def box_100 : RayRectangle := box_10.half false false

private def pw17 := cornerPower qLo qHi (19759833/33554432:ℚ) (4320276353751,4320276353778) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (30571815/33554432:ℚ) (8628237205132,8628237205144) (by decide +kernel)

private def pw19 := cornerPower qLo qHi (36537049/33554432:ℚ) (11445047017521,11445047017534) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw17,pw18,pw17,pw19]⟩

private def pw20 := cornerPower qLo qHi (9184715/16777216:ℚ) (3848468065569,3848468065597) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (7592501/16777216:ℚ) (2846045748662,2846045748689) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw20,pw21,pw21,pw20]⟩

private def pw22 := cornerPower qLo qHi (26342099/33554432:ℚ) (6814299403398,6814299403419) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (23989549/33554432:ℚ) (5875257271178,5875257271202) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (7212333/33554432:ℚ) (874503506107,874503506124) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (9564883/33554432:ℚ) (1367993789722,1367993789743) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw12,![pw22,pw23,pw24,pw25]⟩

private def pw26 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def gap2Cap : ℚ := 4*(pw26.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw26 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw27 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw28 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw29 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def pw30 := cornerPower (2-qHi) (2-qLo) (32/45:ℚ) (8680575036273,8680575036307) (by decide +kernel)

private def shift_100 : Fin 3 → ℚ := ![(11091287/16777216:ℚ), (415939/8388608:ℚ), (-796107/8388608:ℚ)]

private def mixed_100 : ℚ := (-896337/8388608:ℚ)

private def form_100 : CornerBilinear := cornerBilinearOf 2 shift_100 mixed_100

private theorem check_100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100) (cross:=mixed_100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100) (ps:=profiles) box_100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw28,pw29,pw30] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_101 : RayRectangle := box_10.half false true

private def box_1010 : RayRectangle := box_101.half true false

private def pw31 := cornerPower qLo qHi (5602049/8388608:ℚ) (5273366122754,5273366122779) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (4883711/8388608:ℚ) (4242569823043,4242569823071) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (2786559/8388608:ℚ) (1743422397201,1743422397224) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (3504897/8388608:ℚ) (2507702468402,2507702468429) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw3,pw26,![pw31,pw32,pw33,pw34]⟩

private def pw35 := cornerPower qLo qHi (3195909/4194304:ℚ) (6499360252569,6499360252591) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (2046971/4194304:ℚ) (3207803541906,3207803541933) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (5192699/4194304:ℚ) (14027449534409,14027449534444) (by decide +kernel)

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

private def pw41 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def shift_1010 : Fin 3 → ℚ := ![(13877563/16777216:ℚ), (77769/2097152:ℚ), (-796107/8388608:ℚ)]

private def mixed_1010 : ℚ := (-259423/4194304:ℚ)

private def form_1010 : CornerBilinear := cornerBilinearOf 2 shift_1010 mixed_1010

private theorem check_1010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010) (cross:=mixed_1010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010) (ps:=profiles) box_1010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt7 pt3 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw39,pw29,pw40,pw41] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_1011 : RayRectangle := box_101.half true true

private def box_10110 : RayRectangle := box_1011.half false false

private def pw42 := cornerPower qLo qHi (24928835/33554432:ℚ) (6244014518412,6244014518435) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (17014205/33554432:ℚ) (3408269787605,3408269787633) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (25402813/33554432:ℚ) (6433223282871,6433223282893) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (236989/33554432:ℚ) (3896828224,3896828227) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw12,pw26,![pw42,pw43,pw44,pw45]⟩

private def pw46 := cornerPower qLo qHi (28184385/33554432:ℚ) (7584951950337,7584951950354) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (22147263/33554432:ℚ) (5176372098076,5176372098102) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (5370047/33554432:ℚ) (547938138804,547938138818) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw46,pw47,pw47,pw48]⟩

private def pw49 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap5Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw49.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw49 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw50 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw51 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def pw52 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def shift_10110 : Fin 3 → ℚ := ![(324351/524288:ℚ), (260401/4194304:ℚ), (-1697077/16777216:ℚ)]

private def mixed_10110 : ℚ := (678353/2097152:ℚ)

private def form_10110 : CornerBilinear := cornerBilinearOf 2 shift_10110 mixed_10110

private theorem check_10110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10110) (cross:=mixed_10110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10110) (ps:=profiles) box_10110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt6 pt9 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw50,pw51,pw39,pw52] (by decide +kernel) (gx:=gap2Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_10111 : RayRectangle := box_1011.half false true

private def pw53 := cornerPower qLo qHi (29757555/33554432:ℚ) (8266849109898,8266849109912) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (20574093/33554432:ℚ) (4605827781846,4605827781873) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (37351309/33554432:ℚ) (11851939095390,11851939095407) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw53,pw54,pw55,pw54]⟩

private def pw56 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap6Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw56.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw56 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw57 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw58 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def pw59 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (by decide +kernel)

private def shift_10111 : Fin 3 → ℚ := ![(1085613/1048576:ℚ), (1873487/4194304:ℚ), (-5192365/16777216:ℚ)]

private def mixed_10111 : ℚ := (-934733/2097152:ℚ)

private def form_10111 : CornerBilinear := cornerBilinearOf 2 shift_10111 mixed_10111

private theorem check_10111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10111) (cross:=mixed_10111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10111) (ps:=profiles) box_10111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt10 pt8 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw57,pw58,pw59,pw14] (by decide +kernel) (gx:=gap6Cap) (gy:=gap5Cap)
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

private def pw60 := cornerPower qLo qHi (6744595/8388608:ℚ) (7077015134557,7077015134576) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (10032621/8388608:ℚ) (13279766152196,13279766152224) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw60,pw61,pw60,pw60]⟩

private def pw62 := cornerPower qLo qHi (2766477/4194304:ℚ) (5170650992652,5170650992677) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (3524979/4194304:ℚ) (7591541822895,7591541822912) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (669325/4194304:ℚ) (545442102493,545442102506) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw62,pw63,pw64,pw62]⟩

private def pw65 := cornerPower qLo qHi (29339667/33554432:ℚ) (8083604718218,8083604718233) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (37769197/33554432:ℚ) (12062791768295,12062791768313) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (12562451/33554432:ℚ) (2107343419461,2107343419486) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw65,pw66,pw67,pw67]⟩

private def gap7Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw56.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw56 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw68 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw69 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (by decide +kernel)

private def pw70 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def shift_1100 : Fin 3 → ℚ := ![(6005929/8388608:ℚ), (1191453/8388608:ℚ), (-132357/4194304:ℚ)]

private def mixed_1100 : ℚ := (1337/524288:ℚ)

private def form_1100 : CornerBilinear := cornerBilinearOf 2 shift_1100 mixed_1100

private theorem check_1100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100) (cross:=mixed_1100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100) (ps:=profiles) box_1100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt12 pt13 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw69,pw27,pw70] (by decide +kernel) (gx:=gap7Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_1101 : RayRectangle := box_110.half false true

private def box_11010 : RayRectangle := box_1101.half true false

private def pw71 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (12847763/16777216:ℚ) (6551110497643,6551110497665) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (16512365/16777216:ℚ) (9750950075056,9750950075061) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (4459155/16777216:ℚ) (1224350790257,1224350790277) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (8653459/16777216:ℚ) (3501672177858,3501672177886) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw12,pw71,![pw72,pw73,pw74,pw75]⟩

private def pw76 := cornerPower qLo qHi (30138257/33554432:ℚ) (8435103379427,8435103379440) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (28581999/33554432:ℚ) (7755250036353,7755250036369) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (3416175/33554432:ℚ) (267537524050,267537524060) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (4972433/33554432:ℚ) (485041932388,485041932401) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw3,pw71,![pw76,pw77,pw78,pw79]⟩

private def gap8Cap : ℚ := 4*(pw26.cert.values.hi)

private theorem gap8 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_uniform pw26 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap9Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw56.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw56 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw80 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw81 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def shift_11010 : Fin 3 → ℚ := ![(4643221/8388608:ℚ), (199073/2097152:ℚ), (-1972567/16777216:ℚ)]

private def mixed_11010 : ℚ := (-227/2048:ℚ)

private def form_11010 : CornerBilinear := cornerBilinearOf 2 shift_11010 mixed_11010

private theorem check_11010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11010) (cross:=mixed_11010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11010) (ps:=profiles) box_11010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt15 pt6 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw57,pw80,pw81,pw58] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_11011 : RayRectangle := box_1101.half true true

private def box_110110 : RayRectangle := box_11011.half false false

private def pw82 := cornerPower qLo qHi (1709907/2097152:ℚ) (7235712723572,7235712723591) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (1960109/2097152:ℚ) (8984250407754,8984250407764) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (137043/2097152:ℚ) (132488792230,132488792237) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (661331/2097152:ℚ) (1605459356235,1605459356258) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw26,pw71,![pw82,pw83,pw84,pw85]⟩

private def pw86 := cornerPower qLo qHi (30890525/33554432:ℚ) (8771237137851,8771237137862) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (36218339/33554432:ℚ) (11287217574985,11287217574998) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (5724701/33554432:ℚ) (606391943449,606391943463) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw26,pw0,![pw86,pw87,pw88,pw88]⟩

private def gap10Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw49.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw49 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw89 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap11Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw89.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw89 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw90 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private def pw91 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def pw92 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def shift_110110 : Fin 3 → ℚ := ![(1097467/2097152:ℚ), (774419/4194304:ℚ), (-1984627/16777216:ℚ)]

private def mixed_110110 : ℚ := (219/2048:ℚ)

private def form_110110 : CornerBilinear := cornerBilinearOf 2 shift_110110 mixed_110110

private theorem check_110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110110) (cross:=mixed_110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110110) (ps:=profiles) box_110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt14 pt17 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw28,pw90,pw91,pw92] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_110111 : RayRectangle := box_11011.half false true

private def box_1101110 : RayRectangle := box_110111.half false false

private def pw93 := cornerPower qLo qHi (3619911/4194304:ℚ) (7918129679036,7918129679052) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (3720121/4194304:ℚ) (8268351949441,8268351949455) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (50105/4194304:ℚ) (8963294053,8963294057) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (998471/4194304:ℚ) (1028144419165,1028144419183) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw38,pw71,![pw93,pw94,pw95,pw96]⟩

private def pw97 := cornerPower qLo qHi (15949203/16777216:ℚ) (9229136761595,9229136761603) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (17605229/16777216:ℚ) (10793448927208,10793448927217) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (1269139/16777216:ℚ) (167079464873,167079464881) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw38,pw0,![pw97,pw98,pw99,pw99]⟩

private def pw100 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw101 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap12Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw101.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw101 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw102 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw103 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def pw104 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def shift_1101110 : Fin 3 → ℚ := ![(-1282309/2097152:ℚ), (1848081/4194304:ℚ), (-6744179/16777216:ℚ)]

private def mixed_1101110 : ℚ := (592895/524288:ℚ)

private def form_1101110 : CornerBilinear := cornerBilinearOf 2 shift_1101110 mixed_1101110

private theorem check_1101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1101110) (cross:=mixed_1101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1101110) (ps:=profiles) box_1101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt18 pt19 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw70,pw103,pw104] (by decide +kernel) (gx:=gap12Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_1101111 : RayRectangle := box_110111.half false true

private def box_11011110 : RayRectangle := box_1101111.half true false

private def pw105 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (30205031/33554432:ℚ) (8464743496554,8464743496566) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (32709529/33554432:ℚ) (9603854851063,9603854851069) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (844903/33554432:ℚ) (29223702743,29223702747) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (5039207/33554432:ℚ) (495406137951,495406137964) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw38,pw105,![pw106,pw107,pw108,pw109]⟩

private def pw110 := cornerPower qLo qHi (7986987/8388608:ℚ) (9251865839715,9251865839723) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (7741653/8388608:ℚ) (8805504262877,8805504262888) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (401621/8388608:ℚ) (80918908725,80918908731) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (646955/8388608:ℚ) (172277533215,172277533222) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw3,pw105,![pw110,pw111,pw112,pw113]⟩

private def gap13Cap : ℚ := 4*(pw100.cert.values.hi)

private theorem gap13 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_uniform pw100 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap14Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw89.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw89 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11011110 : Fin 3 → ℚ := ![(4301871/2097152:ℚ), (287461/2097152:ℚ), (-2502895/16777216:ℚ)]

private def mixed_11011110 : ℚ := (-140987/65536:ℚ)

private def form_11011110 : CornerBilinear := cornerBilinearOf 2 shift_11011110 mixed_11011110

private theorem check_11011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11011110) (cross:=mixed_11011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11011110) (ps:=profiles) box_11011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt21 pt16 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw80,pw101,pw49] (by decide +kernel) (gx:=gap13Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_11011111 : RayRectangle := box_1101111.half true true

private def pw114 := cornerPower qLo qHi (16447467/16777216:ℚ) (9690278095646,9690278095651) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (17106965/16777216:ℚ) (10313303548310,10313303548315) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (329749/16777216:ℚ) (19733484821,19733484825) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw114,pw115,pw116,pw116]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw68.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw68 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw117 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def pw118 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def pw119 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def shift_11011111 : Fin 3 → ℚ := ![(-608811/262144:ℚ), (575083/1048576:ℚ), (-4270915/8388608:ℚ)]

private def mixed_11011111 : ℚ := (746389/262144:ℚ)

private def form_11011111 : CornerBilinear := cornerBilinearOf 2 shift_11011111 mixed_11011111

private theorem check_11011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11011111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11011111) (cross:=mixed_11011111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11011111) (ps:=profiles) box_11011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt20 pt22 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw117,pw118,pw119] (by decide +kernel) (gx:=gap13Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_1101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1101111 :=
  adaptiveCornerCheck_split box_1101111 true check_11011110 check_11011111

private theorem check_110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110111 :=
  adaptiveCornerCheck_split box_110111 false check_1101110 check_1101111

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

private def pw120 := cornerPower qLo qHi (433687/524288:ℚ) (7403027639299,7403027639317) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (352745/524288:ℚ) (5335972811148,5335972811174) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (221673/524288:ℚ) (2555350548908,2555350548935) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (40471/524288:ℚ) (172522814119,172522814127) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw26,pw12,![pw120,pw121,pw122,pw123]⟩

private def pw124 := cornerPower qLo qHi (7772853/8388608:ℚ) (8861816846225,8861816846235) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (6907211/8388608:ℚ) (7349359442802,7349359442820) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (2712907/8388608:ℚ) (1670952939036,1670952939059) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (615755/8388608:ℚ) (159296281805,159296281813) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw26,pw71,![pw124,pw125,pw126,pw127]⟩

private def pw128 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def shift_111000 : Fin 3 → ℚ := ![(1859007/4194304:ℚ), (199073/2097152:ℚ), (-1972567/16777216:ℚ)]

private def mixed_111000 : ℚ := (230357/524288:ℚ)

private def form_111000 : CornerBilinear := cornerBilinearOf 2 shift_111000 mixed_111000

private theorem check_111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111000) (cross:=mixed_111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111000) (ps:=profiles) box_111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt16 pt24 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw28,pw68,pw52,pw128] (by decide +kernel) (gx:=gap4Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_111001 : RayRectangle := box_11100.half false true

private def pw129 := cornerPower qLo qHi (32133457/33554432:ℚ) (9337157523762,9337157523770) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (26586799/33554432:ℚ) (6914900020247,6914900020267) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (18198191/33554432:ℚ) (3791762377430,3791762377458) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (9809583/33554432:ℚ) (1423877298091,1423877298112) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw12,pw71,![pw129,pw130,pw131,pw132]⟩

private def shift_111001 : Fin 3 → ℚ := ![(4993143/4194304:ℚ), (184061/524288:ℚ), (-5106703/16777216:ℚ)]

private def mixed_111001 : ℚ := (-153407/262144:ℚ)

private def form_111001 : CornerBilinear := cornerBilinearOf 2 shift_111001 mixed_111001

private theorem check_111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111001) (cross:=mixed_111001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111001) (ps:=profiles) box_111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt25 pt10 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw50,pw58,pw128] (by decide +kernel) (gx:=gap5Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_11100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11100 :=
  adaptiveCornerCheck_split box_11100 false check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half true true

private def box_111010 : RayRectangle := box_11101.half false false

private def box_1110100 : RayRectangle := box_111010.half false false

private def box_11101000 : RayRectangle := box_1110100.half true false

private def pw133 := cornerPower qLo qHi (31078211/33554432:ℚ) (8855853991784,8855853991794) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (27642045/33554432:ℚ) (7354925828297,7354925828316) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (6670525/33554432:ℚ) (772691894529,772691894545) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (1718083/33554432:ℚ) (90007725091,90007725097) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw38,pw71,![pw133,pw134,pw135,pw136]⟩

private def pw137 := cornerPower qLo qHi (16129735/16777216:ℚ) (9395259265255,9395259265262) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (15327545/16777216:ℚ) (8665517575472,8665517575483) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (2744633/16777216:ℚ) (567343434234,567343434248) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (647481/16777216:ℚ) (57499863078,57499863083) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw38,pw105,![pw137,pw138,pw139,pw140]⟩

private def gap16Cap : ℚ := 4*(pw100.cert.values.hi)

private theorem gap16 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_uniform pw100 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw141 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def shift_11101000 : Fin 3 → ℚ := ![(-1306697/1048576:ℚ), (287461/2097152:ℚ), (-2502895/16777216:ℚ)]

private def mixed_11101000 : ℚ := (39277/16384:ℚ)

private def form_11101000 : CornerBilinear := cornerBilinearOf 2 shift_11101000 mixed_11101000

private theorem check_11101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101000) (cross:=mixed_11101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101000) (ps:=profiles) box_11101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt22 pt27 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw28,pw141,pw119] (by decide +kernel) (gx:=gap16Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_11101001 : RayRectangle := box_1110100.half true true

private def box_111010010 : RayRectangle := box_11101001.half false false

private def pw142 := cornerPower qLo qHi (32329291/33554432:ℚ) (9427509386460,9427509386467) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (30585269/33554432:ℚ) (8634256244186,8634256244198) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (3322293/33554432:ℚ) (255978331325,255978331334) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (872011/33554432:ℚ) (30723676148,30723676153) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw100,pw105,![pw142,pw143,pw144,pw145]⟩

private def pw146 := cornerPower qLo qHi (33369141/33554432:ℚ) (9912618220178,9912618220182) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (33739723/33554432:ℚ) (10087664499819,10087664499823) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (2282443/33554432:ℚ) (141186802403,141186802410) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw100,pw0,![pw146,pw147,pw148,pw148]⟩

private def pw149 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def gap17Cap : ℚ := 4*(pw149.cert.values.hi)

private theorem gap17 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_uniform pw149 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw150 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def shift_111010010 : Fin 3 → ℚ := ![(1317281/1048576:ℚ), (575083/1048576:ℚ), (-4270915/8388608:ℚ)]

private def mixed_111010010 : ℚ := (-1451/2048:ℚ)

private def form_111010010 : CornerBilinear := cornerBilinearOf 2 shift_111010010 mixed_111010010

private theorem check_111010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010010) (cross:=mixed_111010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010010) (ps:=profiles) box_111010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt23 pt29 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw150,pw101,pw118] (by decide +kernel) (gx:=gap17Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_111010011 : RayRectangle := box_11101001.half false true

private def pw151 := cornerPower qLo qHi (4182813/4194304:ℚ) (9956612099141,9956612099144) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (4205795/4194304:ℚ) (10043457490244,10043457490247) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (535779/4194304:ℚ) (383318586261,383318586272) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw38,pw0,![pw151,pw152,pw153,pw153]⟩

private def pw154 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap18Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw154.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw154 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111010011 : Fin 3 → ℚ := ![(2260685/1048576:ℚ), (610243/1048576:ℚ), (-4742617/8388608:ℚ)]

private def mixed_111010011 : ℚ := (-10199/8192:ℚ)

private def form_111010011 : CornerBilinear := cornerBilinearOf 2 shift_111010011 mixed_111010011

private theorem check_111010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010011) (cross:=mixed_111010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010011) (ps:=profiles) box_111010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt30 pt28 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw150,pw103,pw119] (by decide +kernel) (gx:=gap18Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_11101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11101001 :=
  adaptiveCornerCheck_split box_11101001 false check_111010010 check_111010011

private theorem check_1110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110100 :=
  adaptiveCornerCheck_split box_1110100 true check_11101000 check_11101001

private def box_1110101 : RayRectangle := box_111010.half false true

private def box_11101010 : RayRectangle := box_1110101.half true false

private def pw155 := cornerPower qLo qHi (32858901/33554432:ℚ) (9673459588245,9673459588250) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (30055659/33554432:ℚ) (8398492310834,8398492310847) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (9084139/33554432:ℚ) (1260629536109,1260629536130) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (4889835/33554432:ℚ) (472333885097,472333885110) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw26,pw105,![pw155,pw156,pw157,pw158]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw101.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw101 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11101010 : Fin 3 → ℚ := ![(5601331/2097152:ℚ), (1502123/2097152:ℚ), (-2679405/4194304:ℚ)]

private def mixed_11101010 : ℚ := (-293115/131072:ℚ)

private def form_11101010 : CornerBilinear := cornerBilinearOf 2 shift_11101010 mixed_11101010

private theorem check_11101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101010) (cross:=mixed_11101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101010) (ps:=profiles) box_11101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt28 pt25 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw28,pw104,pw119] (by decide +kernel) (gx:=gap19Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_11101011 : RayRectangle := box_1110101.half true true

private def pw159 := cornerPower qLo qHi (8480245/8388608:ℚ) (10173693376067,10173693376071) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (8296971/8388608:ℚ) (9827413022177,9827413022181) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (2005515/8388608:ℚ) (1035149048188,1035149048207) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw26,pw0,![pw159,pw160,pw161,pw161]⟩

private def shift_11101011 : Fin 3 → ℚ := ![(127759/524288:ℚ), (753163/2097152:ℚ), (-1368725/4194304:ℚ)]

private def mixed_11101011 : ℚ := (140955/262144:ℚ)

private def form_11101011 : CornerBilinear := cornerBilinearOf 2 shift_11101011 mixed_11101011

private theorem check_11101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101011) (cross:=mixed_11101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101011) (ps:=profiles) box_11101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt31 pt32 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw150,pw150,pw81,pw49] (by decide +kernel) (gx:=gap19Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_1110101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110101 :=
  adaptiveCornerCheck_split box_1110101 true check_11101010 check_11101011

private theorem check_111010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111010 :=
  adaptiveCornerCheck_split box_111010 false check_1110100 check_1110101

private def box_111011 : RayRectangle := box_11101.half false true

private def box_1110110 : RayRectangle := box_111011.half true false

private def pw162 := cornerPower qLo qHi (8313421/8388608:ℚ) (9858312862186,9858312862190) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (7415219/8388608:ℚ) (8224320533905,8224320533919) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (4269491/8388608:ℚ) (3428535332756,3428535332784) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (3220915/8388608:ℚ) (2193381773448,2193381773474) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw12,pw105,![pw162,pw163,pw164,pw165]⟩

private def pw166 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def shift_1110110 : Fin 3 → ℚ := ![(-731313/4194304:ℚ), (-317599/2097152:ℚ), (1216355/16777216:ℚ)]

private def mixed_1110110 : ℚ := (323631/262144:ℚ)

private def form_1110110 : CornerBilinear := cornerBilinearOf 2 shift_1110110 mixed_1110110

private theorem check_1110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110110) (cross:=mixed_1110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110110) (ps:=profiles) box_1110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt32 pt26 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw57,pw41,pw166] (by decide +kernel) (gx:=gap5Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_1110111 : RayRectangle := box_111011.half true true

private def box_11101110 : RayRectangle := box_1110111.half false false

private def pw167 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (16433213/16777216:ℚ) (9676971013037,9676971013042) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (15024067/16777216:ℚ) (8395159821523,8395159821536) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (6635459/16777216:ℚ) (2298791375015,2298791375041) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (4538307/16777216:ℚ) (1258974818240,1258974818261) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw167,pw105,![pw168,pw169,pw170,pw171]⟩

private def pw172 := cornerPower qLo qHi (34551151/33554432:ℚ) (10474879571234,10474879571240) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (32557713/33554432:ℚ) (9533301524356,9533301524362) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (11586193/33554432:ℚ) (1853744355716,1853744355740) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw167,pw0,![pw172,pw173,pw174,pw174]⟩

private def gap20Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw49.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw49 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11101110 : Fin 3 → ℚ := ![(6448149/2097152:ℚ), (2280365/2097152:ℚ), (-8674563/8388608:ℚ)]

private def mixed_11101110 : ℚ := (-311323/131072:ℚ)

private def form_11101110 : CornerBilinear := cornerBilinearOf 2 shift_11101110 mixed_11101110

private theorem check_11101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101110) (cross:=mixed_11101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101110) (ps:=profiles) box_11101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt33 pt35 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw150,pw80,pw166,pw91] (by decide +kernel) (gx:=gap20Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_11101111 : RayRectangle := box_1110111.half false true

private def pw175 := cornerPower qLo qHi (8685391/8388608:ℚ) (10566522938948,10566522938955) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (8091825/8388608:ℚ) (9445082775240,9445082775246) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (3897521/8388608:ℚ) (2967315374948,2967315374975) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw175,pw176,pw177,pw177]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw91.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw91 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw178 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def shift_11101111 : Fin 3 → ℚ := ![(331979/2097152:ℚ), (-44527/524288:ℚ), (124923/2097152:ℚ)]

private def mixed_11101111 : ℚ := (196845/262144:ℚ)

private def form_11101111 : CornerBilinear := cornerBilinearOf 2 shift_11101111 mixed_11101111

private theorem check_11101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11101111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101111) (cross:=mixed_11101111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101111) (ps:=profiles) box_11101111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt36 pt34 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw117,pw80,pw92,pw178] (by decide +kernel) (gx:=gap21Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_1110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110111 :=
  adaptiveCornerCheck_split box_1110111 false check_11101110 check_11101111

private theorem check_111011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111011 :=
  adaptiveCornerCheck_split box_111011 true check_1110110 check_1110111

private theorem check_11101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11101 :=
  adaptiveCornerCheck_split box_11101 false check_111010 check_111011

private theorem check_1110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110 :=
  adaptiveCornerCheck_split box_1110 true check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def pw179 := cornerPower qLo qHi (33074729/33554432:ℚ) (9774358931343,9774358931348) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (25645527/33554432:ℚ) (6530917982336,6530917982357) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (34034135/33554432:ℚ) (10227536012948,10227536012953) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw0,pw71,![pw179,pw180,pw181,pw180]⟩

private def pw182 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def shift_11110 : Fin 3 → ℚ := ![(2775821/4194304:ℚ), (-193333/2097152:ℚ), (-672059/16777216:ℚ)]

private def mixed_11110 : ℚ := (315949/1048576:ℚ)

private def form_11110 : CornerBilinear := cornerBilinearOf 2 shift_11110 mixed_11110

private theorem check_11110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11110) (cross:=mixed_11110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11110) (ps:=profiles) box_11110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt26 pt11 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw27,pw182,pw39] (by decide +kernel) (gx:=gap6Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half true false

private def box_1111100 : RayRectangle := box_111110.half false false

private def pw183 := cornerPower qLo qHi (32270761/33554432:ℚ) (9400471781176,9400471781182) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (26449495/33554432:ℚ) (6858384845558,6858384845578) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (18060887/33554432:ℚ) (3746519040187,3746519040215) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw71,pw71,![pw183,pw184,pw184,pw185]⟩

private def pw186 := cornerPower qLo qHi (8550097/8388608:ℚ) (10306834411182,10306834411187) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (7178543/8388608:ℚ) (7812168290468,7812168290484) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (6129967/8388608:ℚ) (6082439013310,6082439013333) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (5081391/8388608:ℚ) (4517957229065,4517957229092) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw71,pw105,![pw186,pw187,pw188,pw189]⟩

private def shift_1111100 : Fin 3 → ℚ := ![(1114175/524288:ℚ), (2595725/2097152:ℚ), (-18073071/16777216:ℚ)]

private def mixed_1111100 : ℚ := (-101175/65536:ℚ)

private def form_1111100 : CornerBilinear := cornerBilinearOf 2 shift_1111100 mixed_1111100

private theorem check_1111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111100) (cross:=mixed_1111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111100) (ps:=profiles) box_1111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt34 pt39 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw150,pw57,pw27,pw14] (by decide +kernel) (gx:=gap9Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_1111101 : RayRectangle := box_111110.half false true

private def pw190 := cornerPower qLo qHi (35040797/33554432:ℚ) (10711134363336,10711134363344) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (27873763/33554432:ℚ) (7452885916781,7452885916799) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (32068067/33554432:ℚ) (9307060127332,9307060127340) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw0,pw105,![pw190,pw191,pw192,pw191]⟩

private def shift_1111101 : Fin 3 → ℚ := ![(1804491/2097152:ℚ), (17303/131072:ℚ), (-2159817/16777216:ℚ)]

private def mixed_1111101 : ℚ := (-36441/524288:ℚ)

private def form_1111101 : CornerBilinear := cornerBilinearOf 2 shift_1111101 mixed_1111101

private theorem check_1111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111101) (cross:=mixed_1111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111101) (ps:=profiles) box_1111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt40 pt38 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw117,pw68,pw150,pw50] (by decide +kernel) (gx:=gap11Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111110 :=
  adaptiveCornerCheck_split box_111110 false check_1111100 check_1111101

private def box_111111 : RayRectangle := box_11111.half true true

private def box_1111110 : RayRectangle := box_111111.half false false

private def pw193 := cornerPower qLo qHi (17964309/16777216:ℚ) (11144446930565,11144446930576) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (15590123/16777216:ℚ) (8901981420437,8901981420447) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (11395819/16777216:ℚ) (5417101201162,5417101201187) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw71,pw0,![pw193,pw194,pw195,pw195]⟩

private def shift_1111110 : Fin 3 → ℚ := ![(2465025/2097152:ℚ), (272493/524288:ℚ), (-29425/65536:ℚ)]

private def mixed_1111110 : ℚ := (-120175/262144:ℚ)

private def form_1111110 : CornerBilinear := cornerBilinearOf 2 shift_1111110 mixed_1111110

private theorem check_1111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111110) (cross:=mixed_1111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111110) (ps:=profiles) box_1111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt37 pt40 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw102,pw89,pw58] (by decide +kernel) (gx:=gap9Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_1111111 : RayRectangle := box_111111.half false true

private def pw196 := cornerPower qLo qHi (36988209/33554432:ℚ) (11669847216345,11669847216360) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (30120655/33554432:ℚ) (8427296470972,8427296470985) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw196,pw197,pw197,pw197]⟩

private def shift_1111111 : Fin 3 → ℚ := ![(4888169/4194304:ℚ), (256617/524288:ℚ), (-7407157/16777216:ℚ)]

private def mixed_1111111 : ℚ := (-109591/262144:ℚ)

private def form_1111111 : CornerBilinear := cornerBilinearOf 2 shift_1111111 mixed_1111111

private theorem check_1111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111111) (cross:=mixed_1111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111111) (ps:=profiles) box_1111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt42 pt41 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw182,pw28,pw102,pw57] (by decide +kernel) (gx:=gap11Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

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

def weights : Fin 6 → Fin 4 → ℚ := ![![(283/640:ℚ), (283/640:ℚ), (137/1600:ℚ), (3/100:ℚ)], ![(1479/3200:ℚ), (283/640:ℚ), (137/1600:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (663/1600:ℚ), (137/1600:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (139/320:ℚ), (137/1600:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (283/640:ℚ), (37/640:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (283/640:ℚ), (249/3200:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(28598917/250000000:ℚ), (111201299/250000000:ℚ), (13774973/31250000:ℚ)], ![(2974217/31250000:ℚ), (2219657/5000000:ℚ), (57611707/125000000:ℚ)], ![(57330811/500000000:ℚ), (213102817/500000000:ℚ), (57391593/125000000:ℚ)], ![(595177/6250000:ℚ), (438460697/1000000000:ℚ), (466310983/1000000000:ℚ)], ![(87418789/1000000000:ℚ), (90151639/200000000:ℚ), (57727877/125000000:ℚ)], ![(87445589/1000000000:ℚ), (444817309/1000000000:ℚ), (233868551/500000000:ℚ)]]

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


end HlawkaSeamThinStrip100100Chart2
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    (let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(11/25:ℚ), (53/200:ℚ), (53/200:ℚ), (3/100:ℚ)], ![(11/25:ℚ), (11/40:ℚ), (11/40:ℚ), (1/100:ℚ)], ![(11/25:ℚ), (151/400:ℚ), (61/400:ℚ), (3/100:ℚ)], ![(11/25:ℚ), (159/400:ℚ), (61/400:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (1/4:ℚ), (1/4:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (13/50:ℚ), (13/50:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (139/400:ℚ), (61/400:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (147/400:ℚ), (61/400:ℚ), (1/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(288852007/1000000000:ℚ), (57178829/200000000:ℚ), (53156731/125000000:ℚ)], ![(282670777/1000000000:ℚ), (140456561/500000000:ℚ), (436416101/1000000000:ℚ)], ![(2232653/12500000:ℚ), (390624873/1000000000:ℚ), (430762887/1000000000:ℚ)], ![(161179587/1000000000:ℚ), (402453559/1000000000:ℚ), (218183427/500000000:ℚ)], ![(138354603/500000000:ℚ), (274545119/1000000000:ℚ), (17949827/40000000:ℚ)], ![(267683731/1000000000:ℚ), (66653157/250000000:ℚ), (465703641/1000000000:ℚ)], ![(5634237/31250000:ℚ), (91896553/250000000:ℚ), (113029551/250000000:ℚ)], ![(161179587/1000000000:ℚ), (1490411/4000000:ℚ), (466217663/1000000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![x, y, 1]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 6 → Fin 4 → ℚ := ![![(283/640:ℚ), (283/640:ℚ), (137/1600:ℚ), (3/100:ℚ)], ![(1479/3200:ℚ), (283/640:ℚ), (137/1600:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (663/1600:ℚ), (137/1600:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (139/320:ℚ), (137/1600:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (283/640:ℚ), (37/640:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (283/640:ℚ), (249/3200:ℚ), (1/100:ℚ)]]
      let A : Fin 6 → Fin 3 → ℚ := ![![(28598917/250000000:ℚ), (111201299/250000000:ℚ), (13774973/31250000:ℚ)], ![(2974217/31250000:ℚ), (2219657/5000000:ℚ), (57611707/125000000:ℚ)], ![(57330811/500000000:ℚ), (213102817/500000000:ℚ), (57391593/125000000:ℚ)], ![(595177/6250000:ℚ), (438460697/1000000000:ℚ), (466310983/1000000000:ℚ)], ![(87418789/1000000000:ℚ), (90151639/200000000:ℚ), (57727877/125000000:ℚ)], ![(87445589/1000000000:ℚ), (444817309/1000000000:ℚ), (233868551/500000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) := by
  intro x y hx hy
  constructor
  · obtain ⟨h,H⟩ := HlawkaSeamThinStrip101Chart1.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaSeamThinStrip100100Chart2.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj


#print axioms solution

