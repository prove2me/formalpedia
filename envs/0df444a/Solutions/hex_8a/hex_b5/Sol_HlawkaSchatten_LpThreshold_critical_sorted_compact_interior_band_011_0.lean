-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_sorted_compact_interior_band_011_0
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T14:18:31.849948+00:00
-- url     : https://prove2.me/submissions/fff8936c-f900-461a-9293-3f1f2217d7f1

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

namespace HlawkaCompactBox011Chart0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

def center : Fin 3 → ℚ := ![(68797/131072:ℚ), (1468029/4194304:ℚ), (237985/4194304:ℚ)]

private def form : CornerChart := cornerChartOf 0 center

private def profiles : List CornerProfile := [
  cornerProfileOf 0 ![(39/100:ℚ), (61/300:ℚ), (61/300:ℚ), (61/300:ℚ)] ![(336134501/1000000000:ℚ), (8331529/25000000:ℚ), (330604339/1000000000:ℚ)],
  cornerProfileOf 0 ![(39/100:ℚ), (6/25:ℚ), (37/200:ℚ), (37/200:ℚ)] ![(66436929/200000000:ℚ), (83647757/250000000:ℚ), (333224327/1000000000:ℚ)],
  cornerProfileOf 0 ![(39/100:ℚ), (13/50:ℚ), (13/50:ℚ), (9/100:ℚ)] ![(303527387/1000000000:ℚ), (152535893/500000000:ℚ), (391400827/1000000000:ℚ)],
  cornerProfileOf 0 ![(39/100:ℚ), (29/100:ℚ), (37/200:ℚ), (27/200:ℚ)] ![(8819931/31250000:ℚ), (359474803/1000000000:ℚ), (71657481/200000000:ℚ)],
  cornerProfileOf 0 ![(39/100:ℚ), (29/100:ℚ), (23/100:ℚ), (9/100:ℚ)] ![(56564403/200000000:ℚ), (8133297/25000000:ℚ), (78369221/200000000:ℚ)],
  cornerProfileOf 0 ![(87/200:ℚ), (29/100:ℚ), (37/200:ℚ), (9/100:ℚ)] ![(51205157/200000000:ℚ), (170100191/500000000:ℚ), (403773833/1000000000:ℚ)],
  cornerProfileOf 0 ![(89/200:ℚ), (37/200:ℚ), (37/200:ℚ), (37/200:ℚ)] ![(333333333/1000000000:ℚ), (333333333/1000000000:ℚ), (166666667/500000000:ℚ)],
  cornerProfileOf 0 ![(49/100:ℚ), (37/200:ℚ), (37/200:ℚ), (7/50:ℚ)] ![(318197563/1000000000:ℚ), (79636201/250000000:ℚ), (363257633/1000000000:ℚ)],
  cornerProfileOf 0 ![(49/100:ℚ), (21/100:ℚ), (21/100:ℚ), (9/100:ℚ)] ![(293731539/1000000000:ℚ), (294038577/1000000000:ℚ), (103057471/250000000:ℚ)],
  cornerProfileOf 0 ![(49/100:ℚ), (47/200:ℚ), (37/200:ℚ), (9/100:ℚ)] ![(269265289/1000000000:ℚ), (318043921/1000000000:ℚ), (41269079/100000000:ℚ)]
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

private def pw1 := cornerPower qLo qHi (2344897/4194304:ℚ) (3978686297036,3978686297064) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (6043711/4194304:ℚ) (17842037553848,17842037553920) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw1,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (5423269/16777216:ℚ) (1669710867794,1669710867817) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (19742555/16777216:ℚ) (12942871354390,12942871354415) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (13811877/16777216:ℚ) (7347213588923,7347213588941) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (6653313/16777216:ℚ) (2308602631512,2308602631538) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (18512511/16777216:ℚ) (11688261229758,11688261229773) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (15041921/16777216:ℚ) (8410977650538,8410977650551) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw8,pw7,pw9]⟩

private def pw10 := cornerPower qLo qHi (1348497/8388608:ℚ) (551815000467,551815000480) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (7040111/8388608:ℚ) (7574742611339,7574742611356) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (5542801/8388608:ℚ) (5185243739321,5185243739347) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw12,pw12]⟩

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

private def pw16 := cornerPower qLo qHi (1963519/8388608:ℚ) (1001003978232,1001003978250) (by decide +kernel)

private def pw17 := cornerPower qLo qHi (6425089/8388608:ℚ) (6553062352007,6553062352029) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (10352127/8388608:ℚ) (13956289998078,13956289998112) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw16,pw17,pw16,pw18]⟩

private def pw19 := cornerPower qLo qHi (29281/16777216:ℚ) (425070583,425070586) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (8417889/16777216:ℚ) (3351793545305,3351793545332) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (8359327/16777216:ℚ) (3314910775956,3314910775984) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (16747935/16777216:ℚ) (9972352033227,9972352033230) (by decide +kernel)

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

private def box_00100 : RayRectangle := box_0010.half true false

private def pw23 := cornerPower qLo qHi (6890219/33554432:ℚ) (813413824276,813413824293) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (35052821/33554432:ℚ) (10716960397588,10716960397596) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (32056043/33554432:ℚ) (9301529682509,9301529682517) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw23,pw24,pw25,pw23]⟩

private def pw26 := cornerPower qLo qHi (1437669/33554432:ℚ) (67862068601,67862068606) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (23728155/33554432:ℚ) (5774115387655,5774115387679) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (26603493/33554432:ℚ) (6921783039714,6921783039734) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (18214885/33554432:ℚ) (3797276911043,3797276911071) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw26,pw27,pw28,pw29]⟩

private def pw30 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw31 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap2Cap : ℚ := cornerSeparatedError qHi (-1/2:ℚ) (-1/4:ℚ) pw31.cert.values.hi

private theorem gap2 : MomentGapBound criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentGapBound_rational_separated pw31 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_00100 : CornerCheck form profiles criticalQ box_00100 :=
  cornerCheck_leaf box_00100 qloPos qBounds.1 qBounds.2 qOne.le
    pt1 pt6 pt3 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_00101 : RayRectangle := box_0010.half true true

private def pw32 := cornerPower qLo qHi (733475/8388608:ℚ) (210197196464,210197196472) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (7655133/8388608:ℚ) (8650039524853,8650039524864) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (9122083/8388608:ℚ) (11420869360636,11420869360649) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw32,pw33,pw34,pw32]⟩

private def pw35 := cornerPower qLo qHi (1259325/16777216:ℚ) (165036341845,165036341853) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (9647933/16777216:ℚ) (4160603283325,4160603283352) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (15517891/16777216:ℚ) (8836698965999,8836698966010) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (7129283/16777216:ℚ) (2575790765875,2575790765901) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw35,pw36,pw37,pw38]⟩

private def gap3Cap : ℚ := pw30.cert.values.hi

private theorem gap3 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentGapBound_rational_uniform pw30 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_00101 : CornerCheck form profiles criticalQ box_00101 :=
  cornerCheck_leaf box_00101 qloPos qBounds.1 qBounds.2 qOne.le
    pt6 pt8 pt7 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private theorem check_0010 : CornerCheck form profiles criticalQ box_0010 :=
  cornerCheck_split box_0010 true check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half false true

private def box_00110 : RayRectangle := box_0011.half true false

private def pw39 := cornerPower qLo qHi (4014881/33554432:ℚ) (345574901397,345574901407) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (12403489/33554432:ℚ) (2065235856206,2065235856230) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (21150943/33554432:ℚ) (4812176713350,4812176713377) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (29539551/33554432:ℚ) (8171064948249,8171064948263) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw15,pw13,![pw39,pw40,pw41,pw42]⟩

private theorem check_00110 : CornerCheck form profiles criticalQ box_00110 :=
  cornerCheck_leaf box_00110 qloPos qBounds.1 qBounds.2 qOne.le
    pt3 pt7 pt5 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_00111 : RayRectangle := box_0011.half true true

private def box_001110 : RayRectangle := box_00111.half false false

private def box_0011100 : RayRectangle := box_001110.half true false

private def pw43 := cornerPower qLo qHi (1080981/67108864:ℚ) (14395366935,14395366939) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (43024021/67108864:ℚ) (4943027750779,4943027750806) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (57639275/67108864:ℚ) (7857695471620,7857695471636) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (32473451/67108864:ℚ) (3164741808328,3164741808356) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw3,pw30,![pw43,pw44,pw45,pw46]⟩

private def pw47 := cornerPower qLo qHi (644303/16777216:ℚ) (57053191486,57053191491) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (9032911/16777216:ℚ) (3748141708377,3748141708405) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (11938609/16777216:ℚ) (5831713319141,5831713319165) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw47,pw48,pw49,pw49]⟩

private def pw50 := cornerPower qLo qHi (6533531/67108864:ℚ) (249230577907,249230577916) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (31699355/67108864:ℚ) (3046007846786,3046007846813) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (52186725/67108864:ℚ) (6712598060367,6712598060388) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (43798117/67108864:ℚ) (5084727692543,5084727692569) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw13,pw30,![pw50,pw51,pw52,pw53]⟩

private def pw54 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw55 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap4Cap : ℚ := cornerSeparatedError qHi (-1/4:ℚ) (-1/8:ℚ) pw55.cert.values.hi

private theorem gap4 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentGapBound_rational_separated pw55 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0011100 : CornerCheck form profiles criticalQ box_0011100 :=
  cornerCheck_leaf box_0011100 qloPos qBounds.1 qBounds.2 qOne.le
    pt7 pt11 pt12 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_0011101 : RayRectangle := box_001110.half true true

private def pw56 := cornerPower qLo qHi (5244925/33554432:ℚ) (527841350277,527841350291) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (13633533/33554432:ℚ) (2399139079688,2399139079714) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (28309507/33554432:ℚ) (7638391173506,7638391173523) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (19920899/33554432:ℚ) (4376224295872,4376224295899) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw13,pw15,![pw56,pw57,pw58,pw59]⟩

private def gap5Cap : ℚ := pw54.cert.values.hi

private theorem gap5 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentGapBound_rational_uniform pw54 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0011101 : CornerCheck form profiles criticalQ box_0011101 :=
  cornerCheck_leaf box_0011101 qloPos qBounds.1 qBounds.2 qOne.le
    pt11 pt9 pt13 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private theorem check_001110 : CornerCheck form profiles criticalQ box_001110 :=
  cornerCheck_split box_001110 true check_0011100 check_0011101

private def box_001111 : RayRectangle := box_00111.half false true

private def box_0011110 : RayRectangle := box_001111.half true false

private def pw60 := cornerPower qLo qHi (11986081/67108864:ℚ) (652056617977,652056617992) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (20374689/67108864:ℚ) (1511758810074,1511758810096) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (46734175/67108864:ℚ) (5635475701582,5635475701607) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (55122783/67108864:ℚ) (7320941444156,7320941444175) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw15,pw30,![pw60,pw61,pw62,pw63]⟩

private theorem check_0011110 : CornerCheck form profiles criticalQ box_0011110 :=
  cornerCheck_leaf box_0011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt12 pt13 pt10 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_0011111 : RayRectangle := box_001111.half true true

private def box_00111110 : RayRectangle := box_0011111.half false false

private def box_001111100 : RayRectangle := box_00111110.half true false

private def pw64 := cornerPower qLo qHi (17023381/134217728:ℚ) (379020401197,379020401209) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (58966421/134217728:ℚ) (2715459245163,2715459245190) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (108805739/134217728:ℚ) (7169978636678,7169978636697) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (83639915/134217728:ℚ) (4725573979497,4725573979524) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw13,pw54,![pw64,pw65,pw66,pw67]⟩

private def pw68 := cornerPower qLo qHi (4629903/33554432:ℚ) (433161777490,433161777502) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (13018511/33554432:ℚ) (2229880164665,2229880164691) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (24730225/33554432:ℚ) (6165352022954,6165352022977) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw30,pw30,![pw68,pw69,pw70,pw70]⟩

private def pw71 := cornerPower qLo qHi (22475931/134217728:ℚ) (588739232501,588739232515) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (47641755/134217728:ℚ) (1936639517784,1936639517809) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (103353189/134217728:ℚ) (6608896390273,6608896390294) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (94964581/134217728:ℚ) (5779126423598,5779126423623) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw30,pw54,![pw71,pw72,pw73,pw74]⟩

private def pw75 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw76 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap6Cap : ℚ := cornerSeparatedError qHi (-1/8:ℚ) (-1/16:ℚ) pw76.cert.values.hi

private theorem gap6 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentGapBound_rational_separated pw76 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_001111100 : CornerCheck form profiles criticalQ box_001111100 :=
  cornerCheck_leaf box_001111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt13 pt16 pt17 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_001111101 : RayRectangle := box_00111110.half true true

private def pw77 := cornerPower qLo qHi (13216125/67108864:ℚ) (761255422433,761255422449) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (21604733/67108864:ℚ) (1658946379714,1658946379737) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (53892739/67108864:ℚ) (7063710745408,7063710745427) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (45504131/67108864:ℚ) (5402201305255,5402201305281) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw30,pw15,![pw77,pw78,pw79,pw80]⟩

private def gap7Cap : ℚ := pw75.cert.values.hi

private theorem gap7 : MomentGapBound criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentGapBound_rational_uniform pw75 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_001111101 : CornerCheck form profiles criticalQ box_001111101 :=
  cornerCheck_leaf box_001111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt16 pt14 pt18 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private theorem check_00111110 : CornerCheck form profiles criticalQ box_00111110 :=
  cornerCheck_split box_00111110 true check_001111100 check_001111101

private def box_00111111 : RayRectangle := box_0011111.half false true

private def box_001111110 : RayRectangle := box_00111111.half true false

private def pw81 := cornerPower qLo qHi (27928481/134217728:ℚ) (830676446294,830676446311) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (36317089/134217728:ℚ) (1259559265315,1259559265335) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (97900639/134217728:ℚ) (6064870517876,6064870517899) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (106289247/134217728:ℚ) (6908928903357,6908928903377) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw15,pw54,![pw81,pw82,pw83,pw84]⟩

private theorem check_001111110 : CornerCheck form profiles criticalQ box_001111110 :=
  cornerCheck_leaf box_001111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt17 pt18 pt15 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_001111111 : RayRectangle := box_00111111.half true true

private def box_0011111110 : RayRectangle := box_001111111.half false false

private def pw85 := cornerPower qLo qHi (12601103/67108864:ℚ) (705876440453,705876440468) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (20989711/67108864:ℚ) (1584721845701,1584721845723) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (50313457/67108864:ℚ) (6334727837066,6334727837089) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw54,pw54,![pw85,pw86,pw87,pw87]⟩

private def pw88 := cornerPower qLo qHi (29158525/134217728:ℚ) (889405063997,889405064014) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (37547133/134217728:ℚ) (1327841626828,1327841626849) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (105059203/134217728:ℚ) (6782633896885,6782633896905) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (96670595/134217728:ℚ) (5944540504326,5944540504349) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw54,pw15,![pw88,pw89,pw90,pw91]⟩

private theorem check_0011111110 : CornerCheck form profiles criticalQ box_0011111110 :=
  cornerCheck_leaf box_0011111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt18 pt19 pt21 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private def box_0011111111 : RayRectangle := box_001111111.half false true

private def box_00111111110 : RayRectangle := box_0011111111.half true false

private def pw92 := cornerPower qLo qHi (54360731/268435456:ℚ) (795686485833,795686485850) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (79526555/268435456:ℚ) (1454187453638,1454187453660) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (205686117/268435456:ℚ) (6557269317531,6557269317553) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (197297509/268435456:ℚ) (6138489905957,6138489905980) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw54,pw75,![pw92,pw93,pw94,pw95]⟩

private def pw96 := cornerPower qLo qHi (59813281/268435456:ℚ) (925843283949,925843283967) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (68201889/268435456:ℚ) (1139930583899,1139930583918) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (200233567/268435456:ℚ) (6283903793880,6283903793903) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (208622175/268435456:ℚ) (6706242304542,6706242304563) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw15,pw75,![pw96,pw97,pw98,pw99]⟩

private def pw100 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def pw101 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap8Cap : ℚ := cornerSeparatedError qHi (-1/16:ℚ) (-1/32:ℚ) pw101.cert.values.hi

private theorem gap8 : MomentGapBound criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentGapBound_rational_separated pw101 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_00111111110 : CornerCheck form profiles criticalQ box_00111111110 :=
  cornerCheck_leaf box_00111111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt21 pt23 pt20 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap8Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private def box_00111111111 : RayRectangle := box_0011111111.half true true

private def pw102 := cornerPower qLo qHi (62275/262144:ℚ) (1024766462030,1024766462049) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (199869/262144:ℚ) (6505791828112,6505791828134) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw102,pw102,pw103,pw103]⟩

private def gap9Cap : ℚ := pw100.cert.values.hi

private theorem gap9 : MomentGapBound criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentGapBound_rational_uniform pw100 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_00111111111 : CornerCheck form profiles criticalQ box_00111111111 :=
  cornerCheck_leaf box_00111111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt23 pt22 pt24 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private theorem check_0011111111 : CornerCheck form profiles criticalQ box_0011111111 :=
  cornerCheck_split box_0011111111 true check_00111111110 check_00111111111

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

private def pw104 := cornerPower qLo qHi (1200763/16777216:ℚ) (153038861971,153038861978) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (7187845/16777216:ℚ) (2609406344566,2609406344592) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (26366587/16777216:ℚ) (20473027052660,20473027052761) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw104,pw105,pw104,pw106]⟩

private def pw107 := cornerPower qLo qHi (688889/4194304:ℚ) (570926275998,570926276012) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (1408263/4194304:ℚ) (1773232158352,1773232158376) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (5602567/4194304:ℚ) (15822416951890,15822416951942) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw107,pw107,pw108,pw109]⟩

private def gap10Cap : ℚ := pw13.cert.values.hi

private theorem gap10 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentGapBound_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0100 : CornerCheck form profiles criticalQ box_0100 :=
  cornerCheck_leaf box_0100 qloPos qBounds.1 qBounds.2 qOne.le
    pt4 pt5 pt26 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_0101 : RayRectangle := box_010.half false true

private def pw110 := cornerPower qLo qHi (190689/2097152:ℚ) (223651483826,223651483835) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (4003615/2097152:ℚ) (27867176702141,27867176702336) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw110,pw110,pw110,pw111]⟩

private def pw112 := cornerPower qLo qHi (5481831/16777216:ℚ) (1698377881449,1698377881473) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (2906777/16777216:ℚ) (621376868345,621376868360) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (28072601/16777216:ℚ) (22611979681018,22611979681145) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw112,pw113,pw113,pw114]⟩

private def gap11Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap11 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0101 : CornerCheck form profiles criticalQ box_0101 :=
  cornerCheck_leaf box_0101 qloPos qBounds.1 qBounds.2 qOne.le
    pt26 pt27 pt28 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private theorem check_010 : CornerCheck form profiles criticalQ box_010 :=
  cornerCheck_split box_010 false check_0100 check_0101

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def pw115 := cornerPower qLo qHi (9467431/33554432:ℚ) (1345968771966,1345968771987) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (1078823/33554432:ℚ) (43049534793,43049534798) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (15698393/33554432:ℚ) (3000055438377,3000055438404) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (40864217/33554432:ℚ) (13666652609501,13666652609533) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw115,pw116,pw117,pw118]⟩

private theorem check_01100 : CornerCheck form profiles criticalQ box_01100 :=
  cornerCheck_leaf box_01100 qloPos qBounds.1 qBounds.2 qOne.le
    pt5 pt10 pt27 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_01101 : RayRectangle := box_0110.half true true

private def box_011010 : RayRectangle := box_01101.half false false

private def box_0110100 : RayRectangle := box_011010.half true false

private def pw119 := cornerPower qLo qHi (1685289/8388608:ℚ) (785699628236,785699628252) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (4606167/8388608:ℚ) (3866826294589,3866826294616) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (8800471/8388608:ℚ) (10789283494679,10789283494688) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw119,pw119,pw120,pw121]⟩

private def pw122 := cornerPower qLo qHi (17438631/67108864:ℚ) (1181334700191,1181334700211) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (9050023/67108864:ℚ) (417711330161,417711330173) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (41281625/67108864:ℚ) (4629523523858,4629523523885) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (66447449/67108864:ℚ) (9844239368757,9844239368761) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw13,pw30,![pw122,pw123,pw124,pw125]⟩

private def gap12Cap : ℚ := pw30.cert.values.hi

private theorem gap12 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentGapBound_rational_uniform pw30 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110100 : CornerCheck form profiles criticalQ box_0110100 :=
  cornerCheck_leaf box_0110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt10 pt15 pt31 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_0110101 : RayRectangle := box_011010.half true true

private def box_01101010 : RayRectangle := box_0110101.half false false

private def box_011010100 : RayRectangle := box_01101010.half true false

private def pw126 := cornerPower qLo qHi (3678089/16777216:ℚ) (902308235400,902308235418) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (11001975/16777216:ℚ) (5123382999566,5123382999592) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (15196279/16777216:ℚ) (8548189308084,8548189308096) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw30,pw30,![pw126,pw126,pw127,pw128]⟩

private def pw129 := cornerPower qLo qHi (33381031/134217728:ℚ) (1102024105474,1102024105493) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (24992423/134217728:ℚ) (696586358158,696586358173) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (92448089/134217728:ℚ) (5538289316895,5538289316920) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (117613913/134217728:ℚ) (8111487893266,8111487893281) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw30,pw54,![pw129,pw130,pw131,pw132]⟩

private def gap13Cap : ℚ := pw54.cert.values.hi

private theorem gap13 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentGapBound_rational_uniform pw54 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_011010100 : CornerCheck form profiles criticalQ box_011010100 :=
  cornerCheck_leaf box_011010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt15 pt20 pt33 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_011010101 : RayRectangle := box_01101010.half true true

private def box_0110101010 : RayRectangle := box_011010101.half false false

private def box_01101010100 : RayRectangle := box_0110101010.half true false

private def pw133 := cornerPower qLo qHi (7663689/33554432:ℚ) (962818659178,962818659196) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (23793591/33554432:ℚ) (5799373869530,5799373869554) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (27987895/33554432:ℚ) (7501311492576,7501311492593) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw54,pw54,![pw133,pw133,pw134,pw135]⟩

private def pw136 := cornerPower qLo qHi (65265831/268435456:ℚ) (1063136258159,1063136258178) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (56877223/268435456:ℚ) (854852924859,854852924876) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (194781017/268435456:ℚ) (6014858609519,6014858609542) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (219946841/268435456:ℚ) (7292318640658,7292318640677) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw54,pw75,![pw136,pw137,pw138,pw139]⟩

private def gap14Cap : ℚ := pw75.cert.values.hi

private theorem gap14 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentGapBound_rational_uniform pw75 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_01101010100 : CornerCheck form profiles criticalQ box_01101010100 :=
  cornerCheck_leaf box_01101010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt20 pt24 pt35 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap8Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private def box_01101010101 : RayRectangle := box_0110101010.half true true

private def pw140 := cornerPower qLo qHi (34611075/134217728:ℚ) (1167076495507,1167076495527) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (26222467/134217728:ℚ) (751701644772,751701644788) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (99606653/134217728:ℚ) (6233231011323,6233231011345) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (107995261/134217728:ℚ) (7085513382514,7085513382533) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw54,pw15,![pw140,pw141,pw142,pw143]⟩

private theorem check_01101010101 : CornerCheck form profiles criticalQ box_01101010101 :=
  cornerCheck_leaf box_01101010101 qloPos qBounds.1 qBounds.2 qOne.le
    pt24 pt25 pt36 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private theorem check_0110101010 : CornerCheck form profiles criticalQ box_0110101010 :=
  cornerCheck_split box_0110101010 true check_01101010100 check_01101010101

private def box_0110101011 : RayRectangle := box_011010101.half false true

private def pw144 := cornerPower qLo qHi (18668675/67108864:ℚ) (1316102171467,1316102171488) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (10280067/67108864:ℚ) (511208428488,511208428501) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (48440189/67108864:ℚ) (5964999705004,5964999705028) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (56828797/67108864:ℚ) (7683296620406,7683296620423) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw30,pw15,![pw144,pw145,pw146,pw147]⟩

private def gap15Cap : ℚ := cornerSeparatedError qHi (1/16:ℚ) (1/8:ℚ) pw76.cert.values.hi

private theorem gap15 : MomentGapBound criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentGapBound_rational_separated pw76 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110101011 : CornerCheck form profiles criticalQ box_0110101011 :=
  cornerCheck_leaf box_0110101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt35 pt37 pt34 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private theorem check_011010101 : CornerCheck form profiles criticalQ box_011010101 :=
  cornerCheck_split box_011010101 false check_0110101010 check_0110101011

private theorem check_01101010 : CornerCheck form profiles criticalQ box_01101010 :=
  cornerCheck_split box_01101010 true check_011010100 check_011010101

private def box_01101011 : RayRectangle := box_0110101.half false true

private def pw148 := cornerPower qLo qHi (10697475/33554432:ℚ) (1633487698247,1633487698269) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (2308867/33554432:ℚ) (143786228329,143786228336) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (22856957/33554432:ℚ) (5441728323659,5441728323685) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (31245565/33554432:ℚ) (8931556887034,8931556887044) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw13,pw15,![pw148,pw149,pw150,pw151]⟩

private def gap16Cap : ℚ := cornerSeparatedError qHi (1/8:ℚ) (1/4:ℚ) pw55.cert.values.hi

private theorem gap16 : MomentGapBound criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentGapBound_rational_separated pw55 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_01101011 : CornerCheck form profiles criticalQ box_01101011 :=
  cornerCheck_leaf box_01101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt33 pt38 pt32 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private theorem check_0110101 : CornerCheck form profiles criticalQ box_0110101 :=
  cornerCheck_split box_0110101 false check_01101010 check_01101011

private theorem check_011010 : CornerCheck form profiles criticalQ box_011010 :=
  cornerCheck_split box_011010 true check_0110100 check_0110101

private def box_011011 : RayRectangle := box_01101.half false true

private def box_0110110 : RayRectangle := box_011011.half true false

private def pw152 := cornerPower qLo qHi (22891181/67108864:ℚ) (1818216066255,1818216066278) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (2274643/67108864:ℚ) (46807612594,46807612598) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (35829075/67108864:ℚ) (3698516144155,3698516144183) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (77772115/67108864:ℚ) (12633025533678,12633025533701) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw3,pw30,![pw152,pw153,pw154,pw155]⟩

private def gap17Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (1/2:ℚ) pw31.cert.values.hi

private theorem gap17 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentGapBound_rational_separated pw31 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110110 : CornerCheck form profiles criticalQ box_0110110 :=
  cornerCheck_leaf box_0110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt31 pt32 pt30 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_0110111 : RayRectangle := box_011011.half true true

private def pw156 := cornerPower qLo qHi (6711875/16777216:ℚ) (2340892135992,2340892136018) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (1676733/16777216:ℚ) (259795589617,259795589627) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (10065341/16777216:ℚ) (4449492169027,4449492169054) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (18453949/16777216:ℚ) (11629712525501,11629712525516) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw156,pw157,pw158,pw159]⟩

private theorem check_0110111 : CornerCheck form profiles criticalQ box_0110111 :=
  cornerCheck_leaf box_0110111 qloPos qBounds.1 qBounds.2 qOne.le
    pt32 pt39 pt40 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private theorem check_011011 : CornerCheck form profiles criticalQ box_011011 :=
  cornerCheck_split box_011011 true check_0110110 check_0110111

private theorem check_01101 : CornerCheck form profiles criticalQ box_01101 :=
  cornerCheck_split box_01101 false check_011010 check_011011

private theorem check_0110 : CornerCheck form profiles criticalQ box_0110 :=
  cornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def box_01110 : RayRectangle := box_0111.half true false

private def pw160 := cornerPower qLo qHi (14919981/33554432:ℚ) (2767721127424,2767721127451) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (10245843/33554432:ℚ) (1525540848252,1525540848274) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (52188883/33554432:ℚ) (20139114040017,20139114040115) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw160,pw161,pw161,pw162]⟩

private theorem check_01110 : CornerCheck form profiles criticalQ box_01110 :=
  cornerCheck_leaf box_01110 qloPos qBounds.1 qBounds.2 qOne.le
    pt27 pt30 pt29 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_01111 : RayRectangle := box_0111.half true true

private def box_011110 : RayRectangle := box_01111.half false false

private def pw163 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (6096853/16777216:ℚ) (2010147946720,2010147946745) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (2291755/16777216:ℚ) (426302581209,426302581221) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (6486059/16777216:ℚ) (2217298487499,2217298487525) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (23263275/16777216:ℚ) (16787535591264,16787535591326) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw163,pw13,![pw164,pw165,pw166,pw167]⟩

private def pw168 := cornerPower qLo qHi (16150025/33554432:ℚ) (3137999362672,3137999362699) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (9015799/33554432:ℚ) (1245631305504,1245631305525) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (17404407/33554432:ℚ) (3532986623404,3532986623431) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (42570231/33554432:ℚ) (14581948726547,14581948726587) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw163,pw15,![pw168,pw169,pw170,pw171]⟩

private def gap18Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (3/4:ℚ) pw14.cert.values.hi

private theorem gap18 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_011110 : CornerCheck form profiles criticalQ box_011110 :=
  cornerCheck_leaf box_011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt30 pt41 pt43 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_011111 : RayRectangle := box_01111.half false true

private def pw172 := cornerPower qLo qHi (4719075/8388608:ℚ) (4018130437572,4018130437600) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (3669533/8388608:ℚ) (2696951196104,2696951196131) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (12058141/8388608:ℚ) (17773582148990,17773582149062) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw172,pw173,pw173,pw174]⟩

private def pw175 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap19Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (1:ℚ) pw175.cert.values.hi

private theorem gap19 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentGapBound_rational_separated pw175 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_011111 : CornerCheck form profiles criticalQ box_011111 :=
  cornerCheck_leaf box_011111 qloPos qBounds.1 qBounds.2 qOne.le
    pt43 pt44 pt42 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap3Cap)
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

private def box_10000 : RayRectangle := box_1000.half true false

private def pw176 := cornerPower qLo qHi (1022419/33554432:ℚ) (39537126300,39537126304) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (26188243/33554432:ℚ) (6751325425879,6751325425900) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (40920621/33554432:ℚ) (13696563071912,13696563071944) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw176,pw177,pw178,pw176]⟩

private def pw179 := cornerPower qLo qHi (6474969/33554432:ℚ) (737097536474,737097536490) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (14863577/33554432:ℚ) (2751155715686,2751155715713) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (35468071/33554432:ℚ) (10918879311346,10918879311356) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (10302247/33554432:ℚ) (1538873091106,1538873091129) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw179,pw180,pw181,pw182]⟩

private theorem check_10000 : CornerCheck form profiles criticalQ box_10000 :=
  cornerCheck_leaf box_10000 qloPos qBounds.1 qBounds.2 qOne.le
    pt8 pt46 pt9 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_10001 : RayRectangle := box_1000.half true true

private def pw183 := cornerPower qLo qHi (2489369/16777216:ℚ) (486017091389,486017091402) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (10877977/16777216:ℚ) (5032164355529,5032164355555) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (22676455/16777216:ℚ) (16121323410772,16121323410827) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw183,pw184,pw185,pw183]⟩

private def pw186 := cornerPower qLo qHi (1303911/4194304:ℚ) (1569535265256,1569535265279) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (4987545/4194304:ℚ) (13159271618804,13159271618831) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (793241/4194304:ℚ) (713950892434,713950892449) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw186,pw186,pw187,pw188]⟩

private theorem check_10001 : CornerCheck form profiles criticalQ box_10001 :=
  cornerCheck_leaf box_10001 qloPos qBounds.1 qBounds.2 qOne.le
    pt46 pt48 pt47 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_1000 : CornerCheck form profiles criticalQ box_1000 :=
  cornerCheck_split box_1000 true check_10000 check_10001

private def box_1001 : RayRectangle := box_100.half false true

private def box_10010 : RayRectangle := box_1001.half true false

private def box_100100 : RayRectangle := box_10010.half false false

private def box_1001000 : RayRectangle := box_100100.half true false

private def pw189 := cornerPower qLo qHi (8993619/67108864:ℚ) (413592608981,413592608993) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (34159443/67108864:ℚ) (3429094574953,3429094574980) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (66503853/67108864:ℚ) (9857487070620,9857487070624) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (24560813/67108864:ℚ) (2032848384974,2032848384998) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw3,pw30,![pw189,pw190,pw191,pw192]⟩

private def pw193 := cornerPower qLo qHi (14446169/67108864:ℚ) (876570613831,876570613848) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (22834777/67108864:ℚ) (1811120403238,1811120403262) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (61051303/67108864:ℚ) (8607596397524,8607596397536) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (35885479/67108864:ℚ) (3707748673459,3707748673487) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw13,pw30,![pw193,pw194,pw195,pw196]⟩

private theorem check_1001000 : CornerCheck form profiles criticalQ box_1001000 :=
  cornerCheck_leaf box_1001000 qloPos qBounds.1 qBounds.2 qOne.le
    pt9 pt50 pt14 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_1001001 : RayRectangle := box_100100.half true true

private def pw197 := cornerPower qLo qHi (2300311/8388608:ℚ) (1286483648617,1286483648637) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (8185449/8388608:ℚ) (9618874996818,9618874996823) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (3991145/8388608:ℚ) (3081081258927,3081081258954) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw197,pw197,pw198,pw199]⟩

private theorem check_1001001 : CornerCheck form profiles criticalQ box_1001001 :=
  cornerCheck_leaf box_1001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt50 pt47 pt51 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_100100 : CornerCheck form profiles criticalQ box_100100 :=
  cornerCheck_split box_100100 true check_1001000 check_1001001

private def box_100101 : RayRectangle := box_10010.half false true

private def box_1001010 : RayRectangle := box_100101.half true false

private def box_10010100 : RayRectangle := box_1001010.half false false

private def box_100101000 : RayRectangle := box_10010100.half true false

private def pw200 := cornerPower qLo qHi (24936019/134217728:ℚ) (694096304863,694096304879) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (50101843/134217728:ℚ) (2097517055218,2097517055243) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (117670317/134217728:ℚ) (8117654292352,8117654292367) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (75727277/134217728:ℚ) (4036877923299,4036877923327) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw13,pw54,![pw200,pw201,pw202,pw203]⟩

private def pw204 := cornerPower qLo qHi (30388569/134217728:ℚ) (949601237584,949601237602) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (38777177/134217728:ℚ) (1397445295677,1397445295699) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (112217767/134217728:ℚ) (7529600299006,7529600299023) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (87051943/134217728:ℚ) (5034742457851,5034742457877) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw30,pw54,![pw204,pw205,pw206,pw207]⟩

private theorem check_100101000 : CornerCheck form profiles criticalQ box_100101000 :=
  cornerCheck_leaf box_100101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt14 pt53 pt19 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_100101001 : RayRectangle := box_10010100.half true true

private def pw208 := cornerPower qLo qHi (4293111/16777216:ℚ) (1152882292463,1152882292483) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (14581257/16777216:ℚ) (8006381285171,8006381285186) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (10386953/16777216:ℚ) (4676926204151,4676926204178) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw30,pw30,![pw208,pw208,pw209,pw210]⟩

private theorem check_100101001 : CornerCheck form profiles criticalQ box_100101001 :=
  cornerCheck_leaf box_100101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt53 pt51 pt54 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_10010100 : CornerCheck form profiles criticalQ box_10010100 :=
  cornerCheck_split box_10010100 true check_100101000 check_100101001

private def box_10010101 : RayRectangle := box_1001010.half false true

private def box_100101010 : RayRectangle := box_10010101.half true false

private def box_1001010100 : RayRectangle := box_100101010.half false false

private def box_10010101000 : RayRectangle := box_1001010100.half true false

private def pw211 := cornerPower qLo qHi (56820819/268435456:ℚ) (853509677759,853509677776) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (81986643/268435456:ℚ) (1526127887632,1526127887654) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (220003245/268435456:ℚ) (7295282853440,7295282853458) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (178060205/268435456:ℚ) (5217277837508,5217277837534) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw30,pw75,![pw211,pw212,pw213,pw214]⟩

private def pw215 := cornerPower qLo qHi (62273369/268435456:ℚ) (986919728341,986919728360) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (70661977/268435456:ℚ) (1205785332833,1205785332854) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (214550695/268435456:ℚ) (7010796702304,7010796702324) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (189384871/268435456:ℚ) (5752898955138,5752898955163) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw54,pw75,![pw215,pw216,pw217,pw218]⟩

private def gap20Cap : ℚ := pw100.cert.values.hi

private theorem gap20 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentGapBound_rational_uniform pw100 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_10010101000 : CornerCheck form profiles criticalQ box_10010101000 :=
  cornerCheck_leaf box_10010101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt19 pt56 pt22 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_10010101001 : RayRectangle := box_1001010100.half true true

private def pw219 := cornerPower qLo qHi (8278711/33554432:ℚ) (1088128356230,1088128356249) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (27372873/33554432:ℚ) (7241733592648,7241733592667) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (23178569/33554432:ℚ) (5563585149219,5563585149244) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw54,pw54,![pw219,pw219,pw220,pw221]⟩

private def gap21Cap : ℚ := cornerSeparatedError qHi (1/32:ℚ) (1/16:ℚ) pw101.cert.values.hi

private theorem gap21 : MomentGapBound criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentGapBound_rational_separated pw101 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10010101001 : CornerCheck form profiles criticalQ box_10010101001 :=
  cornerCheck_leaf box_10010101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt56 pt54 pt57 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_1001010100 : CornerCheck form profiles criticalQ box_1001010100 :=
  cornerCheck_split box_1001010100 true check_10010101000 check_10010101001

private def box_1001010101 : RayRectangle := box_100101010.half false true

private def box_10010101010 : RayRectangle := box_1001010101.half true false

private def box_100101010100 : RayRectangle := box_10010101010.half false false

private def pw222 := cornerPower qLo qHi (61043325/268435456:ℚ) (956201519611,956201519629) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (69431933/268435456:ℚ) (1172687338848,1172687338868) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (207392131/268435456:ℚ) (6643680651043,6643680651064) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (199003523/268435456:ℚ) (6222830603707,6222830603730) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw75,pw15,![pw222,pw223,pw224,pw225]⟩

private def pw226 := cornerPower qLo qHi (16249911/67108864:ℚ) (1056272053481,1056272053500) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (52956105/67108864:ℚ) (6870125187555,6870125187575) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (48761801/67108864:ℚ) (6027892022260,6027892022283) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw75,pw75,![pw226,pw226,pw227,pw228]⟩

private theorem check_100101010100 : CornerCheck form profiles criticalQ box_100101010100 :=
  cornerCheck_leaf box_100101010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt22 pt57 pt59 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_100101010101 : RayRectangle := box_10010101010.half false true

private def box_1001010101010 : RayRectangle := box_100101010101.half true false

private def pw229 := cornerPower qLo qHi (126042969/536870912:ℚ) (1005777392680,1005777392698) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (134431577/536870912:ℚ) (1113918328960,1113918328979) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (419216551/536870912:ℚ) (6756552793694,6756552793715) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (394050727/536870912:ℚ) (6125075087090,6125075087114) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw75,pw100,![pw229,pw230,pw231,pw232]⟩

private def pw233 := cornerPower qLo qHi (131495519/536870912:ℚ) (1075605517085,1075605517104) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (123106911/536870912:ℚ) (968897625250,968897625268) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (413764001/536870912:ℚ) (6617798277914,6617798277936) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (405375393/536870912:ℚ) (6406410692171,6406410692193) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw15,pw100,![pw233,pw234,pw235,pw236]⟩

private def pw237 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def gap22Cap : ℚ := pw237.cert.values.hi

private theorem gap22 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentGapBound_rational_uniform pw237 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001010101010 : CornerCheck form profiles criticalQ box_1001010101010 :=
  cornerCheck_leaf box_1001010101010 qloPos qBounds.1 qBounds.2 qOne.le
    pt59 pt61 pt25 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_1001010101011 : RayRectangle := box_100101010101.half true true

private def pw238 := cornerPower qLo qHi (67725919/268435456:ℚ) (1127347348089,1127347348108) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (59337311/268435456:ℚ) (914193299864,914193299881) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (209098145/268435456:ℚ) (6730508794275,6730508794296) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (200709537/268435456:ℚ) (6307595315471,6307595315494) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw15,pw75,![pw238,pw239,pw240,pw241]⟩

private def pw242 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap23Cap : ℚ := cornerSeparatedError qHi (1/64:ℚ) (1/32:ℚ) pw242.cert.values.hi

private theorem gap23 : MomentGapBound criticalQ ((1/64:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentGapBound_rational_separated pw242 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001010101011 : CornerCheck form profiles criticalQ box_1001010101011 :=
  cornerCheck_leaf box_1001010101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt61 pt60 pt62 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_100101010101 : CornerCheck form profiles criticalQ box_100101010101 :=
  cornerCheck_split box_100101010101 true check_1001010101010 check_1001010101011

private theorem check_10010101010 : CornerCheck form profiles criticalQ box_10010101010 :=
  cornerCheck_split box_10010101010 false check_100101010100 check_100101010101

private def box_10010101011 : RayRectangle := box_1001010101.half true true

private def box_100101010110 : RayRectangle := box_10010101011.half false false

private def pw243 := cornerPower qLo qHi (68955963/268435456:ℚ) (1159971380994,1159971381014) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (60567355/268435456:ℚ) (944411427848,944411427866) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (216256709/268435456:ℚ) (7099358573475,7099358573495) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (191090885/268435456:ℚ) (5835252892944,5835252892968) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw75,pw54,![pw243,pw244,pw245,pw246]⟩

private theorem check_100101010110 : CornerCheck form profiles criticalQ box_100101010110 :=
  cornerCheck_leaf box_100101010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt57 pt58 pt60 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private def box_100101010111 : RayRectangle := box_10010101011.half false true

private def box_1001010101110 : RayRectangle := box_100101010111.half false false

private def pw247 := cornerPower qLo qHi (132725563/536870912:ℚ) (1091596190808,1091596190828) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (124336955/536870912:ℚ) (984286280629,984286280647) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (420922565/536870912:ℚ) (6800184747660,6800184747680) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (395756741/536870912:ℚ) (6167158419908,6167158419931) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw100,pw75,![pw247,pw248,pw249,pw250]⟩

private def pw251 := cornerPower qLo qHi (140638201/536870912:ℚ) (1196525061497,1196525061517) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (115472377/536870912:ℚ) (875405102775,875405102792) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (429787143/536870912:ℚ) (7028563005322,7028563005342) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (387844103/536870912:ℚ) (5972871822431,5972871822454) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw100,pw54,![pw251,pw252,pw253,pw254]⟩

private def gap24Cap : ℚ := cornerSeparatedError qHi (-1/32:ℚ) (-1/64:ℚ) pw242.cert.values.hi

private theorem gap24 : MomentGapBound criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentGapBound_rational_separated pw242 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001010101110 : CornerCheck form profiles criticalQ box_1001010101110 :=
  cornerCheck_leaf box_1001010101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt60 pt64 pt65 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private def box_1001010101111 : RayRectangle := box_100101010111.half false true

private def box_10010101011110 : RayRectangle := box_1001010101111.half true false

private def pw255 := cornerPower qLo qHi (3/64:ℚ) (78251337374,78251337380) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (68340941/268435456:ℚ) (1143616428844,1143616428864) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (59952333/268435456:ℚ) (929257029835,929257029853) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (212677427/268435456:ℚ) (6914025856907,6914025856927) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (195900211/268435456:ℚ) (6069728214107,6069728214130) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw100,pw255,![pw256,pw257,pw258,pw259]⟩

private def pw260 := cornerPower qLo qHi (139408157/536870912:ℚ) (1179980913863,1179980913883) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (114242333/536870912:ℚ) (860671349200,860671349217) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (422628579/536870912:ℚ) (6843920270401,6843920270421) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (397462755/536870912:ℚ) (6209348005690,6209348005713) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw15,pw255,![pw260,pw261,pw262,pw263]⟩

private def gap25Cap : ℚ := pw237.cert.values.hi

private theorem gap25 : MomentGapBound criticalQ ((-1/64:ℚ):ℝ) ((0:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentGapBound_rational_uniform pw237 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap26Cap : ℚ := cornerSeparatedError qHi (1/32:ℚ) (3/64:ℚ) pw101.cert.values.hi

private theorem gap26 : MomentGapBound criticalQ ((1/32:ℚ):ℝ) ((3/64:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentGapBound_rational_separated pw101 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10010101011110 : CornerCheck form profiles criticalQ box_10010101011110 :=
  cornerCheck_leaf box_10010101011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt65 pt67 pt63 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private def box_10010101011111 : RayRectangle := box_1001010101111.half true true

private def box_100101010111110 : RayRectangle := box_10010101011111.half false false

private def pw264 := cornerPower qLo qHi (276090039/1073741824:ℚ) (1161746158189,1161746158209) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (234146999/1073741824:ℚ) (894721622913,894721622931) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (847983433/1073741824:ℚ) (6878940102428,6878940102448) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (789263177/1073741824:ℚ) (6139391625765,6139391625789) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw237,pw255,![pw264,pw265,pw266,pw267]⟩

private def pw268 := cornerPower qLo qHi (284002677/1073741824:ℚ) (1214958440114,1214958440135) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (225282421/1073741824:ℚ) (841631370978,841631370995) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (856848011/1073741824:ℚ) (6993263506269,6993263506289) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (781350539/1073741824:ℚ) (6042124364668,6042124364692) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw237,pw54,![pw268,pw269,pw270,pw271]⟩

private def pw272 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def pw273 := cornerPower (2-qHi) (2-qLo) (128:ℚ) (74915409236218,74915409240096) (by decide +kernel)

private def gap27Cap : ℚ := cornerSeparatedError qHi (-1/64:ℚ) (-1/128:ℚ) pw273.cert.values.hi

private theorem gap27 : MomentGapBound criticalQ ((-1/64:ℚ):ℝ) ((-1/128:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentGapBound_rational_separated pw273 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw274 := cornerPower (2-qHi) (2-qLo) (64/3:ℚ) (35613053098947,35613053100112) (by decide +kernel)

private def gap28Cap : ℚ := cornerSeparatedError qHi (3/64:ℚ) (1/16:ℚ) pw274.cert.values.hi

private theorem gap28 : MomentGapBound criticalQ ((3/64:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentGapBound_rational_separated pw274 (B:=(3/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_100101010111110 : CornerCheck form profiles criticalQ box_100101010111110 :=
  cornerCheck_leaf box_100101010111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt67 pt66 pt69 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap28Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private def box_100101010111111 : RayRectangle := box_10010101011111.half false true

private def pw275 := cornerPower qLo qHi (35841119/134217728:ℚ) (1233495620524,1233495620544) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (27452511/134217728:ℚ) (808350606997,808350607013) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (106765217/134217728:ℚ) (6958029645749,6958029645769) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (98376609/134217728:ℚ) (6111671102914,6111671102937) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw15,pw54,![pw275,pw276,pw277,pw278]⟩

private def gap29Cap : ℚ := pw272.cert.values.hi

private theorem gap29 : MomentGapBound criticalQ ((-1/128:ℚ):ℝ) ((0:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentGapBound_rational_uniform pw272 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_100101010111111 : CornerCheck form profiles criticalQ box_100101010111111 :=
  cornerCheck_leaf box_100101010111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt69 pt70 pt68 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap29Cap) (ey:=gap28Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private theorem check_10010101011111 : CornerCheck form profiles criticalQ box_10010101011111 :=
  cornerCheck_split box_10010101011111 false check_100101010111110 check_100101010111111

private theorem check_1001010101111 : CornerCheck form profiles criticalQ box_1001010101111 :=
  cornerCheck_split box_1001010101111 true check_10010101011110 check_10010101011111

private theorem check_100101010111 : CornerCheck form profiles criticalQ box_100101010111 :=
  cornerCheck_split box_100101010111 false check_1001010101110 check_1001010101111

private theorem check_10010101011 : CornerCheck form profiles criticalQ box_10010101011 :=
  cornerCheck_split box_10010101011 false check_100101010110 check_100101010111

private theorem check_1001010101 : CornerCheck form profiles criticalQ box_1001010101 :=
  cornerCheck_split box_1001010101 true check_10010101010 check_10010101011

private theorem check_100101010 : CornerCheck form profiles criticalQ box_100101010 :=
  cornerCheck_split box_100101010 false check_1001010100 check_1001010101

private def box_100101011 : RayRectangle := box_10010101.half true true

private def box_1001010110 : RayRectangle := box_100101011.half false false

private def pw279 := cornerPower qLo qHi (37071163/134217728:ℚ) (1301261808346,1301261808367) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (28682555/134217728:ℚ) (866504327096,866504327113) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (113923781/134217728:ℚ) (7711836508474,7711836508491) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (88757957/134217728:ℚ) (5192023346437,5192023346463) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw54,pw30,![pw279,pw280,pw281,pw282]⟩

private theorem check_1001010110 : CornerCheck form profiles criticalQ box_1001010110 :=
  cornerCheck_leaf box_1001010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt54 pt55 pt58 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_1001010111 : RayRectangle := box_100101011.half false true

private def box_10010101110 : RayRectangle := box_1001010111.half false false

private def box_100101011100 : RayRectangle := box_10010101110.half true false

private def box_1001010111000 : RayRectangle := box_100101011100.half false false

private def pw283 := cornerPower qLo qHi (3/32:ℚ) (234754012125,234754012134) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (70186007/268435456:ℚ) (1192937628626,1192937628646) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (61797399/268435456:ℚ) (974990700408,974990700426) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (223415273/268435456:ℚ) (7475421122469,7475421122487) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (181472233/268435456:ℚ) (5376619574334,5376619574360) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw54,pw283,![pw284,pw285,pw286,pw287]⟩

private def pw288 := cornerPower qLo qHi (135185651/536870912:ℚ) (1123837980056,1123837980076) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (126797043/536870912:ℚ) (1015331164177,1015331164195) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (435239693/536870912:ℚ) (7170415662964,7170415662984) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (376519437/536870912:ℚ) (5698821541733,5698821541758) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw255,pw54,![pw288,pw289,pw290,pw291]⟩

private def pw292 := cornerPower qLo qHi (143098289/536870912:ℚ) (1229867631846,1229867631866) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (117932465/536870912:ℚ) (905148495581,905148495598) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (444104271/536870912:ℚ) (7403259697754,7403259697772) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (368606799/536870912:ℚ) (5510173446568,5510173446593) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw255,pw283,![pw292,pw293,pw294,pw295]⟩

private def gap30Cap : ℚ := cornerSeparatedError qHi (-1/16:ℚ) (-3/64:ℚ) pw274.cert.values.hi

private theorem gap30 : MomentGapBound criticalQ ((-1/16:ℚ):ℝ) ((-3/64:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentGapBound_rational_separated pw274 (B:=(3/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap31Cap : ℚ := cornerSeparatedError qHi (1/16:ℚ) (3/32:ℚ) pw76.cert.values.hi

private theorem gap31 : MomentGapBound criticalQ ((1/16:ℚ):ℝ) ((3/32:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentGapBound_rational_separated pw76 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001010111000 : CornerCheck form profiles criticalQ box_1001010111000 :=
  cornerCheck_leaf box_1001010111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt58 pt73 pt74 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap30Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private def box_1001010111001 : RayRectangle := box_100101011100.half false true

private def pw296 := cornerPower qLo qHi (36456141/134217728:ℚ) (1267211523742,1267211523763) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (28067533/134217728:ℚ) (837241107952,837241107969) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (110344499/134217728:ℚ) (7331356939561,7331356939579) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (93567283/134217728:ℚ) (5644932858269,5644932858294) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw75,pw283,![pw296,pw297,pw298,pw299]⟩

private def gap32Cap : ℚ := cornerSeparatedError qHi (-3/64:ℚ) (-1/32:ℚ) pw101.cert.values.hi

private theorem gap32 : MomentGapBound criticalQ ((-3/64:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentGapBound_rational_separated pw101 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001010111001 : CornerCheck form profiles criticalQ box_1001010111001 :=
  cornerCheck_leaf box_1001010111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt74 pt75 pt64 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap32Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_100101011100 : CornerCheck form profiles criticalQ box_100101011100 :=
  cornerCheck_split box_100101011100 false check_1001010111000 check_1001010111001

private def box_100101011101 : RayRectangle := box_10010101110.half true true

private def box_1001010111010 : RayRectangle := box_100101011101.half false false

private def pw300 := cornerPower qLo qHi (151010927/536870912:ℚ) (1339384220949,1339384220970) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (109067887/536870912:ℚ) (799708645335,799708645352) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (452968849/536870912:ℚ) (7638838527076,7638838527093) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (360694161/536870912:ℚ) (5323879522343,5323879522368) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw255,pw30,![pw300,pw301,pw302,pw303]⟩

private def pw304 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def gap33Cap : ℚ := cornerSeparatedError qHi (3/32:ℚ) (1/8:ℚ) pw304.cert.values.hi

private theorem gap33 : MomentGapBound criticalQ ((3/32:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentGapBound_rational_separated pw304 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001010111010 : CornerCheck form profiles criticalQ box_1001010111010 :=
  cornerCheck_leaf box_1001010111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt73 pt72 pt75 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap30Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private def box_1001010111011 : RayRectangle := box_100101011101.half false true

private def pw305 := cornerPower qLo qHi (76868601/268435456:ℚ) (1377911378745,1377911378766) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (51702777/268435456:ℚ) (734911597010,734911597026) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (225121287/268435456:ℚ) (7566097099074,7566097099092) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (183178247/268435456:ℚ) (5456952144891,5456952144916) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw75,pw30,![pw305,pw306,pw307,pw308]⟩

private theorem check_1001010111011 : CornerCheck form profiles criticalQ box_1001010111011 :=
  cornerCheck_leaf box_1001010111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt75 pt77 pt76 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap32Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private theorem check_100101011101 : CornerCheck form profiles criticalQ box_100101011101 :=
  cornerCheck_split box_100101011101 false check_1001010111010 check_1001010111011

private theorem check_10010101110 : CornerCheck form profiles criticalQ box_10010101110 :=
  cornerCheck_split box_10010101110 true check_100101011100 check_100101011101

private def box_10010101111 : RayRectangle := box_1001010111.half false true

private def box_100101011110 : RayRectangle := box_10010101111.half true false

private def box_1001010111100 : RayRectangle := box_100101011110.half false false

private def pw309 := cornerPower qLo qHi (148550839/536870912:ℚ) (1304966074795,1304966074816) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (106607799/536870912:ℚ) (771308478897,771308478914) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (438651721/536870912:ℚ) (7259713509815,7259713509834) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (379931465/536870912:ℚ) (5780890205530,5780890205555) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw100,pw283,![pw309,pw310,pw311,pw312]⟩

private theorem check_1001010111100 : CornerCheck form profiles criticalQ box_1001010111100 :=
  cornerCheck_leaf box_1001010111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt64 pt76 pt66 pt79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private def box_1001010111101 : RayRectangle := box_100101011110.half false true

private def box_10010101111010 : RayRectangle := box_1001010111101.half false false

private def box_100101011110100 : RayRectangle := box_10010101111010.half true false

private def pw313 := cornerPower qLo qHi (5/64:ℚ) (175838397709,175838397717) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (18074315/67108864:ℚ) (1250311627688,1250311627708) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (13880011/67108864:ℚ) (822749055010,822749055027) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (54277429/67108864:ℚ) (7143793204621,7143793204640) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (47985973/67108864:ℚ) (5876591667094,5876591667118) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw100,pw313,![pw314,pw315,pw316,pw317]⟩

private def pw318 := cornerPower qLo qHi (291915315/1073741824:ℚ) (1269045147249,1269045147269) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (216417843/1073741824:ℚ) (789749387331,789749387347) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (865712589/1073741824:ℚ) (7108280875372,7108280875391) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (773437901/1073741824:ℚ) (5945431603026,5945431603049) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw237,pw313,![pw318,pw319,pw320,pw321]⟩

private def gap34Cap : ℚ := cornerSeparatedError qHi (1/16:ℚ) (5/64:ℚ) pw76.cert.values.hi

private theorem gap34 : MomentGapBound criticalQ ((1/16:ℚ):ℝ) ((5/64:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentGapBound_rational_separated pw76 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_100101011110100 : CornerCheck form profiles criticalQ box_100101011110100 :=
  cornerCheck_leaf box_100101011110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt66 pt80 pt70 pt81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap34Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private def box_100101011110101 : RayRectangle := box_10010101111010.half true true

private def pw322 := cornerPower qLo qHi (299827953/1073741824:ℚ) (1323996361443,1323996361464) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (207553265/1073741824:ℚ) (739095979590,739095979606) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (874577167/1073741824:ℚ) (7223989251547,7223989251566) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (765525263/1073741824:ℚ) (5849315772979,5849315773003) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw237,pw283,![pw322,pw323,pw324,pw325]⟩

private def pw326 := cornerPower (2-qHi) (2-qLo) (64/5:ℚ) (28809363080913,28809363081699) (by decide +kernel)

private def gap35Cap : ℚ := cornerSeparatedError qHi (5/64:ℚ) (3/32:ℚ) pw326.cert.values.hi

private theorem gap35 : MomentGapBound criticalQ ((5/64:ℚ):ℝ) ((3/32:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentGapBound_rational_separated pw326 (B:=(5/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_100101011110101 : CornerCheck form profiles criticalQ box_100101011110101 :=
  cornerCheck_leaf box_100101011110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt80 pt79 pt81 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap35Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private theorem check_10010101111010 : CornerCheck form profiles criticalQ box_10010101111010 :=
  cornerCheck_split box_10010101111010 true check_100101011110100 check_100101011110101

private def box_10010101111011 : RayRectangle := box_1001010111101.half false true

private def box_100101011110110 : RayRectangle := box_10010101111011.half true false

private def pw327 := cornerPower qLo qHi (147320795/536870912:ℚ) (1287881291416,1287881291437) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (105377755/536870912:ℚ) (757250970999,757250971015) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (431493157/536870912:ℚ) (7072833904862,7072833904882) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (389550117/536870912:ℚ) (6014566980428,6014566980452) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw15,pw313,![pw327,pw328,pw329,pw330]⟩

private theorem check_100101011110110 : CornerCheck form profiles criticalQ box_100101011110110 :=
  cornerCheck_leaf box_100101011110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt70 pt81 pt71 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap29Cap) (ey:=gap34Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private def box_100101011110111 : RayRectangle := box_10010101111011.half true true

private def pw331 := cornerPower qLo qHi (75638557/268435456:ℚ) (1343128139819,1343128139841) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (50472733/268435456:ℚ) (707393509851,707393509866) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (217962723/268435456:ℚ) (7188330076250,7188330076269) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (192796899/268435456:ℚ) (5918038045525,5918038045548) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw15,pw283,![pw331,pw332,pw333,pw334]⟩

private theorem check_100101011110111 : CornerCheck form profiles criticalQ box_100101011110111 :=
  cornerCheck_leaf box_100101011110111 qloPos qBounds.1 qBounds.2 qOne.le
    pt81 pt82 pt83 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap29Cap) (ey:=gap35Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private theorem check_10010101111011 : CornerCheck form profiles criticalQ box_10010101111011 :=
  cornerCheck_split box_10010101111011 true check_100101011110110 check_100101011110111

private theorem check_1001010111101 : CornerCheck form profiles criticalQ box_1001010111101 :=
  cornerCheck_split box_1001010111101 false check_10010101111010 check_10010101111011

private theorem check_100101011110 : CornerCheck form profiles criticalQ box_100101011110 :=
  cornerCheck_split box_100101011110 false check_1001010111100 check_1001010111101

private def box_100101011111 : RayRectangle := box_10010101111.half true true

private def box_1001010111110 : RayRectangle := box_100101011111.half false false

private def pw335 := cornerPower qLo qHi (156463477/536870912:ℚ) (1416840286985,1416840287006) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (97743221/536870912:ℚ) (672157927942,672157927957) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (447516299/536870912:ℚ) (7493612868081,7493612868098) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (372018827/536870912:ℚ) (5591233374885,5591233374910) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw100,pw30,![pw335,pw336,pw337,pw338]⟩

private theorem check_1001010111110 : CornerCheck form profiles criticalQ box_1001010111110 :=
  cornerCheck_leaf box_1001010111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt76 pt78 pt79 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private def box_1001010111111 : RayRectangle := box_100101011111.half false true

private def box_10010101111110 : RayRectangle := box_1001010111111.half false false

private def pw339 := cornerPower qLo qHi (315653229/1073741824:ℚ) (1436454482045,1436454482067) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (189824109/1073741824:ℚ) (641562317839,641562317853) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (892306323/1073741824:ℚ) (7457467404103,7457467404121) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (749699987/1073741824:ℚ) (5658824814475,5658824814500) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw237,pw30,![pw339,pw340,pw341,pw342]⟩

private theorem check_10010101111110 : CornerCheck form profiles criticalQ box_10010101111110 :=
  cornerCheck_leaf box_10010101111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt79 pt85 pt82 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private def box_10010101111111 : RayRectangle := box_1001010111111.half false true

private def pw343 := cornerPower qLo qHi (19898719/67108864:ℚ) (1456168025150,1456168025172) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (11510111/67108864:ℚ) (611495996719,611495996733) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (55598753/67108864:ℚ) (7421386483246,7421386483264) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (47210145/67108864:ℚ) (5726715542741,5726715542766) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw15,pw30,![pw343,pw344,pw345,pw346]⟩

private theorem check_10010101111111 : CornerCheck form profiles criticalQ box_10010101111111 :=
  cornerCheck_leaf box_10010101111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt82 pt86 pt84 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap29Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private theorem check_1001010111111 : CornerCheck form profiles criticalQ box_1001010111111 :=
  cornerCheck_split box_1001010111111 false check_10010101111110 check_10010101111111

private theorem check_100101011111 : CornerCheck form profiles criticalQ box_100101011111 :=
  cornerCheck_split box_100101011111 false check_1001010111110 check_1001010111111

private theorem check_10010101111 : CornerCheck form profiles criticalQ box_10010101111 :=
  cornerCheck_split box_10010101111 true check_100101011110 check_100101011111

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

private def pw347 := cornerPower qLo qHi (21128763/67108864:ℚ) (1601393654963,1601393654986) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (12740155/67108864:ℚ) (718261943825,718261943841) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (62757317/67108864:ℚ) (8991931594007,8991931594016) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (37591493/67108864:ℚ) (3990986812758,3990986812785) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw30,pw13,![pw347,pw348,pw349,pw350]⟩

private theorem check_10010110 : CornerCheck form profiles criticalQ box_10010110 :=
  cornerCheck_leaf box_10010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt51 pt52 pt55 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_10010111 : RayRectangle := box_1001011.half false true

private def box_100101110 : RayRectangle := box_10010111.half false false

private def box_1001011100 : RayRectangle := box_100101110.half true false

private def pw351 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (38301207/134217728:ℚ) (1370356320049,1370356320070) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (29912599/134217728:ℚ) (926135666258,926135666276) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (121082345/134217728:ℚ) (8493879937384,8493879937396) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (79139305/134217728:ℚ) (4328940596080,4328940596107) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw30,pw351,![pw352,pw353,pw354,pw355]⟩

private def pw356 := cornerPower qLo qHi (20513741/67108864:ℚ) (1528144056273,1528144056296) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (12125133/67108864:ℚ) (664086824905,664086824920) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (59178035/67108864:ℚ) (8192762840929,8192762840943) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (42400819/67108864:ℚ) (4830026740569,4830026740596) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw54,pw351,![pw356,pw357,pw358,pw359]⟩

private def gap36Cap : ℚ := cornerSeparatedError qHi (1/8:ℚ) (3/16:ℚ) pw55.cert.values.hi

private theorem gap36 : MomentGapBound criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentGapBound_rational_separated pw55 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001011100 : CornerCheck form profiles criticalQ box_1001011100 :=
  cornerCheck_leaf box_1001011100 qloPos qBounds.1 qBounds.2 qOne.le
    pt55 pt89 pt72 pt90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private def box_1001011101 : RayRectangle := box_100101110.half true true

private def pw360 := cornerPower qLo qHi (44983801/134217728:ℚ) (1768207120284,1768207120307) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (19817977/134217728:ℚ) (482271402817,482271402830) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (122788359/134217728:ℚ) (8684342427532,8684342427543) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (80845319/134217728:ℚ) (4477778167067,4477778167094) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw54,pw13,![pw360,pw361,pw362,pw363]⟩

private def pw364 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def gap37Cap : ℚ := cornerSeparatedError qHi (3/16:ℚ) (1/4:ℚ) pw364.cert.values.hi

private theorem gap37 : MomentGapBound criticalQ ((3/16:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentGapBound_rational_separated pw364 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001011101 : CornerCheck form profiles criticalQ box_1001011101 :=
  cornerCheck_leaf box_1001011101 qloPos qBounds.1 qBounds.2 qOne.le
    pt89 pt88 pt90 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap37Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private theorem check_100101110 : CornerCheck form profiles criticalQ box_100101110 :=
  cornerCheck_split box_100101110 true check_1001011100 check_1001011101

private def box_100101111 : RayRectangle := box_10010111.half false true

private def box_1001011110 : RayRectangle := box_100101111.half true false

private def box_10010111100 : RayRectangle := box_1001011110.half false false

private def box_100101111000 : RayRectangle := box_10010111100.half true false

private def pw365 := cornerPower qLo qHi (5/32:ℚ) (527515193131,527515193144) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (78098645/268435456:ℚ) (1413021745194,1413021745216) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (52932821/268435456:ℚ) (762815346928,762815346944) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (232279851/268435456:ℚ) (7950957598232,7950957598247) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (173559595/268435456:ℚ) (5009818243270,5009818243296) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw54,pw365,![pw366,pw367,pw368,pw369]⟩

private def pw370 := cornerPower qLo qHi (10103115/33554432:ℚ) (1491995848909,1491995848932) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (5908811/33554432:ℚ) (637591270348,637591270363) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (28694197/33554432:ℚ) (7803556515133,7803556515149) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (22402741/33554432:ℚ) (5271331593904,5271331593930) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw75,pw365,![pw370,pw371,pw372,pw373]⟩

private def gap38Cap : ℚ := cornerSeparatedError qHi (1/8:ℚ) (5/32:ℚ) pw55.cert.values.hi

private theorem gap38 : MomentGapBound criticalQ ((1/8:ℚ):ℝ) ((5/32:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentGapBound_rational_separated pw55 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_100101111000 : CornerCheck form profiles criticalQ box_100101111000 :=
  cornerCheck_leaf box_100101111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt72 pt92 pt78 pt93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap38Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private def box_100101111001 : RayRectangle := box_10010111100.half true true

private def pw374 := cornerPower qLo qHi (84781239/268435456:ℚ) (1609395121341,1609395121364) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (42838199/268435456:ℚ) (545470336498,545470336512) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (233985865/268435456:ℚ) (8043713270228,8043713270243) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (175265609/268435456:ℚ) (5088092693396,5088092693423) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw75,pw351,![pw374,pw375,pw376,pw377]⟩

private def pw378 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def gap39Cap : ℚ := cornerSeparatedError qHi (5/32:ℚ) (3/16:ℚ) pw378.cert.values.hi

private theorem gap39 : MomentGapBound criticalQ ((5/32:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentGapBound_rational_separated pw378 (B:=(5/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_100101111001 : CornerCheck form profiles criticalQ box_100101111001 :=
  cornerCheck_leaf box_100101111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt92 pt90 pt93 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap39Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel)

private theorem check_10010111100 : CornerCheck form profiles criticalQ box_10010111100 :=
  cornerCheck_split box_10010111100 true check_100101111000 check_100101111001

private def box_10010111101 : RayRectangle := box_1001011110.half false true

private def box_100101111010 : RayRectangle := box_10010111101.half true false

private def box_1001011110100 : RayRectangle := box_100101111010.half false false

private def pw379 := cornerPower qLo qHi (164376115/536870912:ℚ) (1532074496641,1532074496664) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (88878643/536870912:ℚ) (578135239437,578135239451) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (456380877/536870912:ℚ) (7730238346718,7730238346735) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (364106189/536870912:ℚ) (5403921728718,5403921728743) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw100,pw365,![pw379,pw380,pw381,pw382]⟩

private theorem check_1001011110100 : CornerCheck form profiles criticalQ box_1001011110100 :=
  cornerCheck_leaf box_1001011110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt78 pt93 pt85 pt95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap38Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private def box_1001011110101 : RayRectangle := box_100101111010.half false true

private def box_10010111101010 : RayRectangle := box_1001011110101.half false false

private def pw383 := cornerPower qLo qHi (331478505/1073741824:ℚ) (1552260517917,1552260517940) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (172094953/1073741824:ℚ) (549219584794,549219584807) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (910035479/1073741824:ℚ) (7693675131178,7693675131194) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (733874711/1073741824:ℚ) (5470671671927,5470671671952) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw237,pw365,![pw383,pw384,pw385,pw386]⟩

private theorem check_10010111101010 : CornerCheck form profiles criticalQ box_10010111101010 :=
  cornerCheck_leaf box_10010111101010 qloPos qBounds.1 qBounds.2 qOne.le
    pt85 pt95 pt86 pt96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap38Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private def box_10010111101011 : RayRectangle := box_1001011110101.half false true

private def pw387 := cornerPower qLo qHi (83551195/268435456:ℚ) (1572543890469,1572543890491) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (41608155/268435456:ℚ) (520855208066,520855208079) (by decide +kernel)

private def pw389 := cornerPower qLo qHi (226827301/268435456:ℚ) (7657175933877,7657175933893) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (184884261/268435456:ℚ) (5537723565740,5537723565765) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw15,pw365,![pw387,pw388,pw389,pw390]⟩

private theorem check_10010111101011 : CornerCheck form profiles criticalQ box_10010111101011 :=
  cornerCheck_leaf box_10010111101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt86 pt96 pt87 pt97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap29Cap) (ey:=gap38Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private theorem check_1001011110101 : CornerCheck form profiles criticalQ box_1001011110101 :=
  cornerCheck_split box_1001011110101 false check_10010111101010 check_10010111101011

private theorem check_100101111010 : CornerCheck form profiles criticalQ box_100101111010 :=
  cornerCheck_split box_100101111010 false check_1001011110100 check_1001011110101

private def box_100101111011 : RayRectangle := box_10010111101.half true true

private def box_1001011110110 : RayRectangle := box_100101111011.half false false

private def pw391 := cornerPower qLo qHi (172288753/536870912:ℚ) (1650600566269,1650600566292) (by decide +kernel)

private def pw392 := cornerPower qLo qHi (80014065/536870912:ℚ) (489447247550,489447247563) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (465245455/536870912:ℚ) (7969567840856,7969567840871) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (356193551/536870912:ℚ) (5218976288705,5218976288731) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw100,pw351,![pw391,pw392,pw393,pw394]⟩

private theorem check_1001011110110 : CornerCheck form profiles criticalQ box_1001011110110 :=
  cornerCheck_leaf box_1001011110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt93 pt94 pt95 pt98 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap39Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel)

private def box_1001011110111 : RayRectangle := box_100101111011.half false true

private def box_10010111101110 : RayRectangle := box_1001011110111.half false false

private def pw395 := cornerPower qLo qHi (347303781/1073741824:ℚ) (1671347143701,1671347143724) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (154365797/1073741824:ℚ) (462283885359,462283885371) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (927764635/1073741824:ℚ) (7932590233189,7932590233205) (by decide +kernel)

private def pw398 := cornerPower qLo qHi (718049435/1073741824:ℚ) (5284877140244,5284877140270) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw237,pw351,![pw395,pw396,pw397,pw398]⟩

private theorem check_10010111101110 : CornerCheck form profiles criticalQ box_10010111101110 :=
  cornerCheck_leaf box_10010111101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt95 pt98 pt96 pt99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap39Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel)

private def box_10010111101111 : RayRectangle := box_1001011110111.half false true

private def pw399 := cornerPower qLo qHi (43753757/134217728:ℚ) (1692189206164,1692189206187) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (18587933/134217728:ℚ) (435697253821,435697253833) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (115629795/134217728:ℚ) (7895676133155,7895676133170) (by decide +kernel)

private def pw402 := cornerPower qLo qHi (90463971/134217728:ℚ) (5351082686806,5351082686831) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw15,pw351,![pw399,pw400,pw401,pw402]⟩

private theorem check_10010111101111 : CornerCheck form profiles criticalQ box_10010111101111 :=
  cornerCheck_leaf box_10010111101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt96 pt99 pt97 pt100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap29Cap) (ey:=gap39Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel)

private theorem check_1001011110111 : CornerCheck form profiles criticalQ box_1001011110111 :=
  cornerCheck_split box_1001011110111 false check_10010111101110 check_10010111101111

private theorem check_100101111011 : CornerCheck form profiles criticalQ box_100101111011 :=
  cornerCheck_split box_100101111011 false check_1001011110110 check_1001011110111

private theorem check_10010111101 : CornerCheck form profiles criticalQ box_10010111101 :=
  cornerCheck_split box_10010111101 true check_100101111010 check_100101111011

private theorem check_1001011110 : CornerCheck form profiles criticalQ box_1001011110 :=
  cornerCheck_split box_1001011110 false check_10010111100 check_10010111101

private def box_1001011111 : RayRectangle := box_100101111.half true true

private def box_10010111110 : RayRectangle := box_1001011111.half false false

private def box_100101111100 : RayRectangle := box_10010111110.half true false

private def pw403 := cornerPower qLo qHi (7/32:ℚ) (899171284973,899171284991) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (86011283/268435456:ℚ) (1646560443543,1646560443566) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (44068243/268435456:ℚ) (570502444301,570502444315) (by decide +kernel)

private def pw406 := cornerPower qLo qHi (241144429/268435456:ℚ) (8437231260008,8437231260021) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (165646957/268435456:ℚ) (4652672051134,4652672051161) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw54,pw403,![pw404,pw405,pw406,pw407]⟩

private def pw408 := cornerPower qLo qHi (44368779/134217728:ℚ) (1730044062521,1730044062545) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (19202955/134217728:ℚ) (458766168187,458766168200) (by decide +kernel)

private def pw410 := cornerPower qLo qHi (119209077/134217728:ℚ) (8286546037722,8286546037735) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (85654645/134217728:ℚ) (4907257613503,4907257613530) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw75,pw403,![pw408,pw409,pw410,pw411]⟩

private def gap40Cap : ℚ := cornerSeparatedError qHi (3/16:ℚ) (7/32:ℚ) pw364.cert.values.hi

private theorem gap40 : MomentGapBound criticalQ ((3/16:ℚ):ℝ) ((7/32:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentGapBound_rational_separated pw364 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_100101111100 : CornerCheck form profiles criticalQ box_100101111100 :=
  cornerCheck_leaf box_100101111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt90 pt101 pt94 pt102 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap40Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel)

private def box_100101111101 : RayRectangle := box_10010111110.half true true

private def pw412 := cornerPower qLo qHi (92693877/268435456:ℚ) (1853881706997,1853881707021) (by decide +kernel)

private def pw413 := cornerPower qLo qHi (33973621/268435456:ℚ) (377730686606,377730686618) (by decide +kernel)

private def pw414 := cornerPower qLo qHi (242850443/268435456:ℚ) (8532034055168,8532034055180) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (167352971/268435456:ℚ) (4728849244206,4728849244233) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw75,pw13,![pw412,pw413,pw414,pw415]⟩

private def pw416 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def gap41Cap : ℚ := cornerSeparatedError qHi (7/32:ℚ) (1/4:ℚ) pw416.cert.values.hi

private theorem gap41 : MomentGapBound criticalQ ((7/32:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentGapBound_rational_separated pw416 (B:=(7/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_100101111101 : CornerCheck form profiles criticalQ box_100101111101 :=
  cornerCheck_leaf box_100101111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt101 pt91 pt102 pt103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap41Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel)

private theorem check_10010111110 : CornerCheck form profiles criticalQ box_10010111110 :=
  cornerCheck_split box_10010111110 true check_100101111100 check_100101111101

private def box_10010111111 : RayRectangle := box_1001011111.half false true

private def box_100101111110 : RayRectangle := box_10010111111.half false false

private def box_1001011111100 : RayRectangle := box_100101111110.half true false

private def pw417 := cornerPower qLo qHi (180201391/536870912:ℚ) (1772354852023,1772354852046) (by decide +kernel)

private def pw418 := cornerPower qLo qHi (71149487/536870912:ℚ) (406332371337,406332371349) (by decide +kernel)

private def pw419 := cornerPower qLo qHi (474110033/536870912:ℚ) (8211579845057,8211579845071) (by decide +kernel)

private def pw420 := cornerPower qLo qHi (348280913/536870912:ℚ) (5036418733223,5036418733250) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw100,pw403,![pw417,pw418,pw419,pw420]⟩

private theorem check_1001011111100 : CornerCheck form profiles criticalQ box_1001011111100 :=
  cornerCheck_leaf box_1001011111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt94 pt102 pt98 pt104 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap40Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel)

private def box_1001011111101 : RayRectangle := box_100101111110.half true true

private def pw421 := cornerPower qLo qHi (188114029/536870912:ℚ) (1897277720239,1897277720263) (by decide +kernel)

private def pw422 := cornerPower qLo qHi (62284909/536870912:ℚ) (329069871572,329069871582) (by decide +kernel)

private def pw423 := cornerPower qLo qHi (482974611/536870912:ℚ) (8456253426098,8456253426111) (by decide +kernel)

private def pw424 := cornerPower qLo qHi (340368275/536870912:ℚ) (4856271433156,4856271433182) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw100,pw13,![pw421,pw422,pw423,pw424]⟩

private theorem check_1001011111101 : CornerCheck form profiles criticalQ box_1001011111101 :=
  cornerCheck_leaf box_1001011111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt102 pt103 pt104 pt105 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap41Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel)

private theorem check_100101111110 : CornerCheck form profiles criticalQ box_100101111110 :=
  cornerCheck_split box_100101111110 true check_1001011111100 check_1001011111101

private def box_100101111111 : RayRectangle := box_10010111111.half false true

private def box_1001011111110 : RayRectangle := box_100101111111.half true false

private def pw425 := cornerPower qLo qHi (91463833/268435456:ℚ) (1815041760812,1815041760836) (by decide +kernel)

private def pw426 := cornerPower qLo qHi (32743577/268435456:ℚ) (356285344320,356285344331) (by decide +kernel)

private def pw427 := cornerPower qLo qHi (235691879/268435456:ℚ) (8136865394272,8136865394286) (by decide +kernel)

private def pw428 := cornerPower qLo qHi (176971623/268435456:ℚ) (5166814110888,5166814110914) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw15,pw403,![pw425,pw426,pw427,pw428]⟩

private theorem check_1001011111110 : CornerCheck form profiles criticalQ box_1001011111110 :=
  cornerCheck_leaf box_1001011111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt98 pt104 pt100 pt106 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap40Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel)

private def box_1001011111111 : RayRectangle := box_100101111111.half true true

private def pw429 := cornerPower qLo qHi (11927519/33554432:ℚ) (1941043203617,1941043203641) (by decide +kernel)

private def pw430 := cornerPower qLo qHi (3538911/33554432:ℚ) (282931586382,282931586392) (by decide +kernel)

private def pw431 := cornerPower qLo qHi (30015521/33554432:ℚ) (8380722610816,8380722610829) (by decide +kernel)

private def pw432 := cornerPower qLo qHi (21626913/33554432:ℚ) (4984939709547,4984939709574) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw15,pw13,![pw429,pw430,pw431,pw432]⟩

private theorem check_1001011111111 : CornerCheck form profiles criticalQ box_1001011111111 :=
  cornerCheck_leaf box_1001011111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt104 pt105 pt106 pt107 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap41Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel)

private theorem check_100101111111 : CornerCheck form profiles criticalQ box_100101111111 :=
  cornerCheck_split box_100101111111 true check_1001011111110 check_1001011111111

private theorem check_10010111111 : CornerCheck form profiles criticalQ box_10010111111 :=
  cornerCheck_split box_10010111111 false check_100101111110 check_100101111111

private theorem check_1001011111 : CornerCheck form profiles criticalQ box_1001011111 :=
  cornerCheck_split box_1001011111 false check_10010111110 check_10010111111

private theorem check_100101111 : CornerCheck form profiles criticalQ box_100101111 :=
  cornerCheck_split box_100101111 true check_1001011110 check_1001011111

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

private def pw433 := cornerPower qLo qHi (13157563/33554432:ℚ) (2267747877972,2267747877998) (by decide +kernel)

private def pw434 := cornerPower qLo qHi (4768955/33554432:ℚ) (453961483618,453961483630) (by decide +kernel)

private def pw435 := cornerPower qLo qHi (37174085/33554432:ℚ) (11762932621119,11762932621135) (by decide +kernel)

private def pw436 := cornerPower qLo qHi (12008261/33554432:ℚ) (1961910289105,1961910289129) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw433,pw434,pw435,pw436]⟩

private theorem check_100110 : CornerCheck form profiles criticalQ box_100110 :=
  cornerCheck_leaf box_100110 qloPos qBounds.1 qBounds.2 qOne.le
    pt47 pt49 pt52 pt108 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_100111 : RayRectangle := box_10011.half false true

private def box_1001110 : RayRectangle := box_100111.half false false

private def pw437 := cornerPower qLo qHi (29041401/67108864:ℚ) (2651248023273,2651248023299) (by decide +kernel)

private def pw438 := cornerPower qLo qHi (3875577/67108864:ℚ) (108921462914,108921462920) (by decide +kernel)

private def pw439 := cornerPower qLo qHi (71621895/67108864:ℚ) (11086652206469,11086652206480) (by decide +kernel)

private def pw440 := cornerPower qLo qHi (29678855/67108864:ℚ) (2744074423826,2744074423852) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw30,pw3,![pw437,pw438,pw439,pw440]⟩

private theorem check_1001110 : CornerCheck form profiles criticalQ box_1001110 :=
  cornerCheck_leaf box_1001110 qloPos qBounds.1 qBounds.2 qOne.le
    pt52 pt108 pt88 pt109 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_1001111 : RayRectangle := box_100111.half false true

private def box_10011110 : RayRectangle := box_1001111.half true false

private def box_100111100 : RayRectangle := box_10011110.half false false

private def pw441 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw442 := cornerPower qLo qHi (12542541/33554432:ℚ) (2102052273052,2102052273077) (by decide +kernel)

private def pw443 := cornerPower qLo qHi (4153933/33554432:ℚ) (364736084914,364736084926) (by decide +kernel)

private def pw444 := cornerPower qLo qHi (33594803/33554432:ℚ) (10019076178711,10019076178714) (by decide +kernel)

private def pw445 := cornerPower qLo qHi (16817587/33554432:ℚ) (3346055257255,3346055257282) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw30,pw441,![pw442,pw443,pw444,pw445]⟩

private def pw446 := cornerPower qLo qHi (52896439/134217728:ℚ) (2285953548204,2285953548230) (by decide +kernel)

private def pw447 := cornerPower qLo qHi (10953399/134217728:ℚ) (188428748554,188428748562) (by decide +kernel)

private def pw448 := cornerPower qLo qHi (131652937/134217728:ℚ) (9698823918585,9698823918590) (by decide +kernel)

private def pw449 := cornerPower qLo qHi (72932681/134217728:ℚ) (3803320476166,3803320476194) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw54,pw441,![pw446,pw447,pw448,pw449]⟩

private def gap42Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (3/8:ℚ) pw31.cert.values.hi

private theorem gap42 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentGapBound_rational_separated pw31 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_100111100 : CornerCheck form profiles criticalQ box_100111100 :=
  cornerCheck_leaf box_100111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt88 pt110 pt91 pt111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap42Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel)

private def box_100111101 : RayRectangle := box_10011110.half false true

private def box_1001111010 : RayRectangle := box_100111101.half true false

private def box_10011110100 : RayRectangle := box_1001111010.half false false

private def pw450 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (by decide +kernel)

private def pw451 := cornerPower qLo qHi (6117515/16777216:ℚ) (2020955906226,2020955906251) (by decide +kernel)

private def pw452 := cornerPower qLo qHi (1923211/16777216:ℚ) (322876867518,322876867529) (by decide +kernel)

private def pw453 := cornerPower qLo qHi (15902581/16777216:ℚ) (9186413896460,9186413896468) (by decide +kernel)

private def pw454 := cornerPower qLo qHi (9611125/16777216:ℚ) (4135472958293,4135472958320) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw54,pw450,![pw451,pw452,pw453,pw454]⟩

private def pw455 := cornerPower qLo qHi (100606515/268435456:ℚ) (2110897531893,2110897531918) (by decide +kernel)

private def pw456 := cornerPower qLo qHi (25109043/268435456:ℚ) (233915060125,233915060134) (by decide +kernel)

private def pw457 := cornerPower qLo qHi (251715021/268435456:ℚ) (9030895462592,9030895462602) (by decide +kernel)

private def pw458 := cornerPower qLo qHi (159440333/268435456:ℚ) (4379408044911,4379408044938) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw75,pw450,![pw455,pw456,pw457,pw458]⟩

private def gap43Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (5/16:ℚ) pw31.cert.values.hi

private theorem gap43 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((5/16:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentGapBound_rational_separated pw31 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10011110100 : CornerCheck form profiles criticalQ box_10011110100 :=
  cornerCheck_leaf box_10011110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt91 pt112 pt103 pt113 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap43Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel)

private def box_10011110101 : RayRectangle := box_1001111010.half false true

private def pw459 := cornerPower qLo qHi (51666395/134217728:ℚ) (2202276356513,2202276356538) (by decide +kernel)

private def pw460 := cornerPower qLo qHi (9723355/134217728:ℚ) (156010083681,156010083689) (by decide +kernel)

private def pw461 := cornerPower qLo qHi (124494373/134217728:ℚ) (8876359232012,8876359232023) (by decide +kernel)

private def pw462 := cornerPower qLo qHi (82551333/134217728:ℚ) (4628464472281,4628464472308) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw15,pw450,![pw459,pw460,pw461,pw462]⟩

private theorem check_10011110101 : CornerCheck form profiles criticalQ box_10011110101 :=
  cornerCheck_leaf box_10011110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt103 pt113 pt107 pt114 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap43Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel)

private theorem check_1001111010 : CornerCheck form profiles criticalQ box_1001111010 :=
  cornerCheck_split box_1001111010 false check_10011110100 check_10011110101

private def box_1001111011 : RayRectangle := box_100111101.half true true

private def pw463 := cornerPower qLo qHi (27811357/67108864:ℚ) (2475485458242,2475485458269) (by decide +kernel)

private def pw464 := cornerPower qLo qHi (2645533/67108864:ℚ) (59468903790,59468903796) (by decide +kernel)

private def pw465 := cornerPower qLo qHi (64463331/67108864:ℚ) (9382427804083,9382427804090) (by decide +kernel)

private def pw466 := cornerPower qLo qHi (39297507/67108864:ℚ) (4281846744928,4281846744955) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw15,pw441,![pw463,pw464,pw465,pw466]⟩

private def pw467 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def gap44Cap : ℚ := cornerSeparatedError qHi (5/16:ℚ) (3/8:ℚ) pw467.cert.values.hi

private theorem gap44 : MomentGapBound criticalQ ((5/16:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentGapBound_rational_separated pw467 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001111011 : CornerCheck form profiles criticalQ box_1001111011 :=
  cornerCheck_leaf box_1001111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt112 pt111 pt114 pt115 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap44Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel)

private theorem check_100111101 : CornerCheck form profiles criticalQ box_100111101 :=
  cornerCheck_split box_100111101 true check_1001111010 check_1001111011

private theorem check_10011110 : CornerCheck form profiles criticalQ box_10011110 :=
  cornerCheck_split box_10011110 false check_100111100 check_100111101

private def box_10011111 : RayRectangle := box_1001111.half true true

private def pw468 := cornerPower qLo qHi (7941919/16777216:ℚ) (3056419684747,3056419684774) (by decide +kernel)

private def pw469 := cornerPower qLo qHi (446689/16777216:ℚ) (31925400140,31925400144) (by decide +kernel)

private def pw470 := cornerPower qLo qHi (17223905/16777216:ℚ) (10425266292776,10425266292782) (by decide +kernel)

private def pw471 := cornerPower qLo qHi (8835297/16777216:ℚ) (3619011272924,3619011272952) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw468,pw469,pw470,pw471]⟩

private def pw472 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def gap45Cap : ℚ := cornerSeparatedError qHi (3/8:ℚ) (1/2:ℚ) pw472.cert.values.hi

private theorem gap45 : MomentGapBound criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentGapBound_rational_separated pw472 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10011111 : CornerCheck form profiles criticalQ box_10011111 :=
  cornerCheck_leaf box_10011111 qloPos qBounds.1 qBounds.2 qOne.le
    pt110 pt109 pt115 pt116 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap45Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel)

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

private def pw473 := cornerPower qLo qHi (805711/2097152:ℚ) (2195464164296,2195464164321) (by decide +kernel)

private def pw474 := cornerPower qLo qHi (3388593/2097152:ℚ) (21393879419687,21393879419800) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw473,pw473,pw474,pw473]⟩

private def pw475 := cornerPower qLo qHi (9171963/16777216:ℚ) (3840002751599,3840002751626) (by decide +kernel)

private def pw476 := cornerPower qLo qHi (783355/16777216:ℚ) (77766630103,77766630109) (by decide +kernel)

private def pw477 := cornerPower qLo qHi (24382469/16777216:ℚ) (18085520014688,18085520014763) (by decide +kernel)

private def pt118 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw475,pw476,pw477,pw476]⟩

private theorem check_1010 : CornerCheck form profiles criticalQ box_1010 :=
  cornerCheck_leaf box_1010 qloPos qBounds.1 qBounds.2 qOne.le
    pt48 pt117 pt49 pt118 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_1011 : RayRectangle := box_101.half false true

private def box_10110 : RayRectangle := box_1011.half false false

private def pw478 := cornerPower qLo qHi (21070201/33554432:ℚ) (4783093331922,4783093331949) (by decide +kernel)

private def pw479 := cornerPower qLo qHi (4095623/33554432:ℚ) (356654602111,356654602122) (by decide +kernel)

private def pw480 := cornerPower qLo qHi (46038663/33554432:ℚ) (16509379642547,16509379642605) (by decide +kernel)

private def pt119 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw478,pw479,pw480,pw479]⟩

private theorem check_10110 : CornerCheck form profiles criticalQ box_10110 :=
  cornerCheck_leaf box_10110 qloPos qBounds.1 qBounds.2 qOne.le
    pt49 pt118 pt108 pt119 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_10111 : RayRectangle := box_1011.half false true

private def box_101110 : RayRectangle := box_10111.half true false

private def box_1011100 : RayRectangle := box_101110.half false false

private def pw481 := cornerPower qLo qHi (8556941/16777216:ℚ) (3439971241091,3439971241118) (by decide +kernel)

private def pw482 := cornerPower qLo qHi (168333/16777216:ℚ) (6797859615,6797859618) (by decide +kernel)

private def pw483 := cornerPower qLo qHi (20803187/16777216:ℚ) (14062136548781,14062136548816) (by decide +kernel)

private def pw484 := cornerPower qLo qHi (4025971/16777216:ℚ) (1041267172419,1041267172438) (by decide +kernel)

private def pt120 : CornerPoint qLo qHi := ⟨pw13,pw163,![pw481,pw482,pw483,pw484]⟩

private def pw485 := cornerPower qLo qHi (36954039/67108864:ℚ) (3884254944357,3884254944385) (by decide +kernel)

private def pw486 := cornerPower qLo qHi (4989001/67108864:ℚ) (162535319135,162535319143) (by decide +kernel)

private def pw487 := cornerPower qLo qHi (80486473/67108864:ℚ) (13338951990885,13338951990913) (by decide +kernel)

private def pw488 := cornerPower qLo qHi (21766217/67108864:ℚ) (1678642439423,1678642439446) (by decide +kernel)

private def pt121 : CornerPoint qLo qHi := ⟨pw30,pw163,![pw485,pw486,pw487,pw488]⟩

private theorem check_1011100 : CornerCheck form profiles criticalQ box_1011100 :=
  cornerCheck_leaf box_1011100 qloPos qBounds.1 qBounds.2 qOne.le
    pt108 pt120 pt109 pt121 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_1011101 : RayRectangle := box_101110.half false true

private def pw489 := cornerPower qLo qHi (19840157/33554432:ℚ) (4348144516053,4348144516080) (by decide +kernel)

private def pw490 := cornerPower qLo qHi (5325667/33554432:ℚ) (540778229984,540778229997) (by decide +kernel)

private def pw491 := cornerPower qLo qHi (38880099/33554432:ℚ) (12629957572000,12629957572023) (by decide +kernel)

private def pw492 := cornerPower qLo qHi (13714275/33554432:ℚ) (2421697906513,2421697906539) (by decide +kernel)

private def pt122 : CornerPoint qLo qHi := ⟨pw15,pw163,![pw489,pw490,pw491,pw492]⟩

private theorem check_1011101 : CornerCheck form profiles criticalQ box_1011101 :=
  cornerCheck_leaf box_1011101 qloPos qBounds.1 qBounds.2 qOne.le
    pt109 pt121 pt116 pt122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private theorem check_101110 : CornerCheck form profiles criticalQ box_101110 :=
  cornerCheck_split box_101110 false check_1011100 check_1011101

private def box_101111 : RayRectangle := box_10111.half true true

private def pw493 := cornerPower qLo qHi (5949119/8388608:ℚ) (5800488424071,5800488424095) (by decide +kernel)

private def pw494 := cornerPower qLo qHi (2439489/8388608:ℚ) (1412018289441,1412018289462) (by decide +kernel)

private def pw495 := cornerPower qLo qHi (10828097/8388608:ℚ) (14986923445968,14986923446011) (by decide +kernel)

private def pt123 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw493,pw494,pw495,pw494]⟩

private theorem check_101111 : CornerCheck form profiles criticalQ box_101111 :=
  cornerCheck_leaf box_101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt120 pt119 pt122 pt123 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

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

private def box_1100000000000 : RayRectangle := box_110000000000.half true false

private def pw496 := cornerPower qLo qHi (66495875/268435456:ℚ) (1095068096129,1095068096149) (by decide +kernel)

private def pw497 := cornerPower qLo qHi (58107267/268435456:ℚ) (884339405271,884339405288) (by decide +kernel)

private def pw498 := cornerPower qLo qHi (201939581/268435456:ℚ) (6368973290287,6368973290309) (by decide +kernel)

private def pw499 := cornerPower qLo qHi (210328189/268435456:ℚ) (6793370090773,6793370090794) (by decide +kernel)

private def pt124 : CornerPoint qLo qHi := ⟨pw75,pw15,![pw496,pw497,pw498,pw499]⟩

private def pw500 := cornerPower qLo qHi (136948069/536870912:ℚ) (1147148443591,1147148443611) (by decide +kernel)

private def pw501 := cornerPower qLo qHi (111782245/536870912:ℚ) (831481779239,831481779256) (by decide +kernel)

private def pw502 := cornerPower qLo qHi (408311451/536870912:ℚ) (6480109273636,6480109273658) (by decide +kernel)

private def pw503 := cornerPower qLo qHi (416700059/536870912:ℚ) (6692381987661,6692381987682) (by decide +kernel)

private def pt125 : CornerPoint qLo qHi := ⟨pw75,pw100,![pw500,pw501,pw502,pw503]⟩

private theorem check_1100000000000 : CornerCheck form profiles criticalQ box_1100000000000 :=
  cornerCheck_leaf box_1100000000000 qloPos qBounds.1 qBounds.2 qOne.le
    pt25 pt62 pt124 pt125 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_1100000000001 : RayRectangle := box_110000000000.half true true

private def pw504 := cornerPower qLo qHi (35226097/134217728:ℚ) (1200116468443,1200116468463) (by decide +kernel)

private def pw505 := cornerPower qLo qHi (26837489/134217728:ℚ) (779836267772,779836267788) (by decide +kernel)

private def pw506 := cornerPower qLo qHi (103185935/134217728:ℚ) (6591953210713,6591953210734) (by decide +kernel)

private def pt126 : CornerPoint qLo qHi := ⟨pw75,pw75,![pw504,pw505,pw506,pw506]⟩

private theorem check_1100000000001 : CornerCheck form profiles criticalQ box_1100000000001 :=
  cornerCheck_leaf box_1100000000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt62 pt63 pt125 pt126 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_110000000000 : CornerCheck form profiles criticalQ box_110000000000 :=
  cornerCheck_split box_110000000000 true check_1100000000000 check_1100000000001

private def box_110000000001 : RayRectangle := box_11000000000.half false true

private def pw507 := cornerPower qLo qHi (73178469/268435456:ℚ) (1274551886250,1274551886271) (by decide +kernel)

private def pw508 := cornerPower qLo qHi (48012645/268435456:ℚ) (653529955497,653529955512) (by decide +kernel)

private def pw509 := cornerPower qLo qHi (203645595/268435456:ℚ) (6454464231049,6454464231071) (by decide +kernel)

private def pw510 := cornerPower qLo qHi (212034203/268435456:ℚ) (6880912261891,6880912261912) (by decide +kernel)

private def pt127 : CornerPoint qLo qHi := ⟨pw54,pw75,![pw507,pw508,pw509,pw510]⟩

private theorem check_110000000001 : CornerCheck form profiles criticalQ box_110000000001 :=
  cornerCheck_leaf box_110000000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt124 pt126 pt37 pt127 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private theorem check_11000000000 : CornerCheck form profiles criticalQ box_11000000000 :=
  cornerCheck_split box_11000000000 false check_110000000000 check_110000000001

private def box_11000000001 : RayRectangle := box_1100000000.half true true

private def box_110000000010 : RayRectangle := box_11000000001.half false false

private def box_1100000000100 : RayRectangle := box_110000000010.half false false

private def box_11000000001000 : RayRectangle := box_1100000000100.half true false

private def pw511 := cornerPower qLo qHi (138178113/536870912:ℚ) (1163521936607,1163521936626) (by decide +kernel)

private def pw512 := cornerPower qLo qHi (113012289/536870912:ℚ) (846030102497,846030102514) (by decide +kernel)

private def pw513 := cornerPower qLo qHi (415470015/536870912:ℚ) (6661098041665,6661098041686) (by decide +kernel)

private def pw514 := cornerPower qLo qHi (407081407/536870912:ℚ) (6449195827540,6449195827562) (by decide +kernel)

private def pt128 : CornerPoint qLo qHi := ⟨pw100,pw75,![pw511,pw512,pw513,pw514]⟩

private def pw515 := cornerPower qLo qHi (4441701/16777216:ℚ) (1216763800235,1216763800255) (by decide +kernel)

private def pw516 := cornerPower qLo qHi (3393125/16777216:ℚ) (794046197683,794046197700) (by decide +kernel)

private def pw517 := cornerPower qLo qHi (13121947/16777216:ℚ) (6774078726764,6774078726784) (by decide +kernel)

private def pw518 := cornerPower qLo qHi (12597659/16777216:ℚ) (6350136207282,6350136207304) (by decide +kernel)

private def pt129 : CornerPoint qLo qHi := ⟨pw100,pw255,![pw515,pw516,pw517,pw518]⟩

private theorem check_11000000001000 : CornerCheck form profiles criticalQ box_11000000001000 :=
  cornerCheck_leaf box_11000000001000 qloPos qBounds.1 qBounds.2 qOne.le
    pt63 pt68 pt128 pt129 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private def box_11000000001001 : RayRectangle := box_1100000000100.half true true

private def box_110000000010010 : RayRectangle := box_11000000001001.half false false

private def pw519 := cornerPower qLo qHi (281542589/1073741824:ℚ) (1198320268406,1198320268426) (by decide +kernel)

private def pw520 := cornerPower qLo qHi (222822333/1073741824:ℚ) (827111163538,827111163555) (by decide +kernel)

private def pw521 := cornerPower qLo qHi (842530883/1073741824:ℚ) (6808966448990,6808966449011) (by decide +kernel)

private def pw522 := cornerPower qLo qHi (800587843/1073741824:ℚ) (6279596485940,6279596485963) (by decide +kernel)

private def pt130 : CornerPoint qLo qHi := ⟨pw237,pw255,![pw519,pw520,pw521,pw522]⟩

private def pw523 := cornerPower qLo qHi (289455227/1073741824:ℚ) (1252136191944,1252136191965) (by decide +kernel)

private def pw524 := cornerPower qLo qHi (213957755/1073741824:ℚ) (775568047472,775568047489) (by decide +kernel)

private def pw525 := cornerPower qLo qHi (851395461/1073741824:ℚ) (6922861510635,6922861510655) (by decide +kernel)

private def pw526 := cornerPower qLo qHi (792675205/1073741824:ℚ) (6181511156809,6181511156832) (by decide +kernel)

private def pt131 : CornerPoint qLo qHi := ⟨pw237,pw54,![pw523,pw524,pw525,pw526]⟩

private def gap46Cap : ℚ := pw272.cert.values.hi

private theorem gap46 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentGapBound_rational_uniform pw272 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_110000000010010 : CornerCheck form profiles criticalQ box_110000000010010 :=
  cornerCheck_leaf box_110000000010010 qloPos qBounds.1 qBounds.2 qOne.le
    pt68 pt71 pt130 pt131 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap46Cap) (ey:=gap28Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private def box_110000000010011 : RayRectangle := box_11000000001001.half false true

private def pw527 := cornerPower qLo qHi (146090751/536870912:ℚ) (1270879749082,1270879749103) (by decide +kernel)

private def pw528 := cornerPower qLo qHi (104147711/536870912:ℚ) (743289123713,743289123729) (by decide +kernel)

private def pw529 := cornerPower qLo qHi (424334593/536870912:ℚ) (6887759188196,6887759188216) (by decide +kernel)

private def pw530 := cornerPower qLo qHi (399168769/536870912:ℚ) (6251643654913,6251643654936) (by decide +kernel)

private def pt132 : CornerPoint qLo qHi := ⟨pw100,pw54,![pw527,pw528,pw529,pw530]⟩

private def gap47Cap : ℚ := cornerSeparatedError qHi (1/128:ℚ) (1/64:ℚ) pw273.cert.values.hi

private theorem gap47 : MomentGapBound criticalQ ((1/128:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentGapBound_rational_separated pw273 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_110000000010011 : CornerCheck form profiles criticalQ box_110000000010011 :=
  cornerCheck_leaf box_110000000010011 qloPos qBounds.1 qBounds.2 qOne.le
    pt130 pt131 pt129 pt132 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap47Cap) (ey:=gap28Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap47) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private theorem check_11000000001001 : CornerCheck form profiles criticalQ box_11000000001001 :=
  cornerCheck_split box_11000000001001 false check_110000000010010 check_110000000010011

private theorem check_1100000000100 : CornerCheck form profiles criticalQ box_1100000000100 :=
  cornerCheck_split box_1100000000100 true check_11000000001000 check_11000000001001

private def box_1100000000101 : RayRectangle := box_110000000010.half false true

private def pw531 := cornerPower qLo qHi (74408513/268435456:ℚ) (1308674226054,1308674226075) (by decide +kernel)

private def pw532 := cornerPower qLo qHi (49242689/268435456:ℚ) (680264959378,680264959393) (by decide +kernel)

private def pw533 := cornerPower qLo qHi (210804159/268435456:ℚ) (6817752332398,6817752332418) (by decide +kernel)

private def pw534 := cornerPower qLo qHi (202415551/268435456:ℚ) (6392782541658,6392782541681) (by decide +kernel)

private def pt133 : CornerPoint qLo qHi := ⟨pw75,pw54,![pw531,pw532,pw533,pw534]⟩

private theorem check_1100000000101 : CornerCheck form profiles criticalQ box_1100000000101 :=
  cornerCheck_leaf box_1100000000101 qloPos qBounds.1 qBounds.2 qOne.le
    pt128 pt132 pt126 pt133 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_110000000010 : CornerCheck form profiles criticalQ box_110000000010 :=
  cornerCheck_split box_110000000010 false check_1100000000100 check_1100000000101

private def box_110000000011 : RayRectangle := box_11000000001.half false true

private def pw535 := cornerPower qLo qHi (19283697/67108864:ℚ) (1385481756930,1385481756952) (by decide +kernel)

private def pw536 := cornerPower qLo qHi (10895089/67108864:ℚ) (560524082027,560524082041) (by decide +kernel)

private def pw537 := cornerPower qLo qHi (52019471/67108864:ℚ) (6678532257050,6678532257071) (by decide +kernel)

private def pt134 : CornerPoint qLo qHi := ⟨pw54,pw54,![pw535,pw536,pw537,pw537]⟩

private theorem check_110000000011 : CornerCheck form profiles criticalQ box_110000000011 :=
  cornerCheck_leaf box_110000000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt126 pt133 pt127 pt134 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_11000000001 : CornerCheck form profiles criticalQ box_11000000001 :=
  cornerCheck_split box_11000000001 false check_110000000010 check_110000000011

private theorem check_1100000000 : CornerCheck form profiles criticalQ box_1100000000 :=
  cornerCheck_split box_1100000000 true check_11000000000 check_11000000001

private def box_1100000001 : RayRectangle := box_110000000.half false true

private def pw538 := cornerPower qLo qHi (41293669/134217728:ℚ) (1543888157590,1543888157613) (by decide +kernel)

private def pw539 := cornerPower qLo qHi (16127845/134217728:ℚ) (347907942889,347907942899) (by decide +kernel)

private def pw540 := cornerPower qLo qHi (101312667/134217728:ℚ) (6403286837566,6403286837588) (by decide +kernel)

private def pw541 := cornerPower qLo qHi (109701275/134217728:ℚ) (7263737240906,7263737240925) (by decide +kernel)

private def pt135 : CornerPoint qLo qHi := ⟨pw30,pw54,![pw538,pw539,pw540,pw541]⟩

private theorem check_1100000001 : CornerCheck form profiles criticalQ box_1100000001 :=
  cornerCheck_leaf box_1100000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt37 pt134 pt38 pt135 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_110000000 : CornerCheck form profiles criticalQ box_110000000 :=
  cornerCheck_split box_110000000 false check_1100000000 check_1100000001

private def box_110000001 : RayRectangle := box_11000000.half true true

private def box_1100000010 : RayRectangle := box_110000001.half false false

private def box_11000000100 : RayRectangle := box_1100000010.half false false

private def box_110000001000 : RayRectangle := box_11000000100.half true false

private def box_1100000010000 : RayRectangle := box_110000001000.half false false

private def box_11000000100000 : RayRectangle := box_1100000010000.half false false

private def box_110000001000000 : RayRectangle := box_11000000100000.half true false

private def pw542 := cornerPower qLo qHi (297367865/1073741824:ℚ) (1306819665004,1306819665025) (by decide +kernel)

private def pw543 := cornerPower qLo qHi (205093177/1073741824:ℚ) (725259352955,725259352971) (by decide +kernel)

private def pw544 := cornerPower qLo qHi (860260039/1073741824:ℚ) (7037452378708,7037452378727) (by decide +kernel)

private def pw545 := cornerPower qLo qHi (784762567/1073741824:ℚ) (6083996906219,6083996906242) (by decide +kernel)

private def pt136 : CornerPoint qLo qHi := ⟨pw237,pw313,![pw542,pw543,pw544,pw545]⟩

private theorem check_110000001000000 : CornerCheck form profiles criticalQ box_110000001000000 :=
  cornerCheck_leaf box_110000001000000 qloPos qBounds.1 qBounds.2 qOne.le
    pt71 pt83 pt131 pt136 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap46Cap) (ey:=gap34Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private def box_110000001000001 : RayRectangle := box_11000000100000.half true true

private def pw546 := cornerPower qLo qHi (305280503/1073741824:ℚ) (1362361029349,1362361029370) (by decide +kernel)

private def pw547 := cornerPower qLo qHi (196228599/1073741824:ℚ) (676206959677,676206959692) (by decide +kernel)

private def pw548 := cornerPower qLo qHi (869124617/1073741824:ℚ) (7152736068312,7152736068331) (by decide +kernel)

private def pw549 := cornerPower qLo qHi (776849929/1073741824:ℚ) (5987056117041,5987056117064) (by decide +kernel)

private def pt137 : CornerPoint qLo qHi := ⟨pw237,pw283,![pw546,pw547,pw548,pw549]⟩

private theorem check_110000001000001 : CornerCheck form profiles criticalQ box_110000001000001 :=
  cornerCheck_leaf box_110000001000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt83 pt84 pt136 pt137 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap46Cap) (ey:=gap35Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private theorem check_11000000100000 : CornerCheck form profiles criticalQ box_11000000100000 :=
  cornerCheck_split box_11000000100000 true check_110000001000000 check_110000001000001

private def box_11000000100001 : RayRectangle := box_1100000010000.half false true

private def pw550 := cornerPower qLo qHi (154003389/536870912:ℚ) (1381694654276,1381694654298) (by decide +kernel)

private def pw551 := cornerPower qLo qHi (95283133/536870912:ℚ) (645542457655,645542457670) (by decide +kernel)

private def pw552 := cornerPower qLo qHi (433199171/536870912:ℚ) (7117207312498,7117207312517) (by decide +kernel)

private def pw553 := cornerPower qLo qHi (391256131/536870912:ℚ) (6056369090767,6056369090791) (by decide +kernel)

private def pt138 : CornerPoint qLo qHi := ⟨pw100,pw283,![pw550,pw551,pw552,pw553]⟩

private theorem check_11000000100001 : CornerCheck form profiles criticalQ box_11000000100001 :=
  cornerCheck_leaf box_11000000100001 qloPos qBounds.1 qBounds.2 qOne.le
    pt131 pt137 pt132 pt138 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap47Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap47) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_1100000010000 : CornerCheck form profiles criticalQ box_1100000010000 :=
  cornerCheck_split box_1100000010000 false check_11000000100000 check_11000000100001

private def box_1100000010001 : RayRectangle := box_110000001000.half false true

private def pw554 := cornerPower qLo qHi (2448901/8388608:ℚ) (1420662630807,1420662630828) (by decide +kernel)

private def pw555 := cornerPower qLo qHi (1400325/8388608:ℚ) (585805409012,585805409026) (by decide +kernel)

private def pw556 := cornerPower qLo qHi (6726139/8388608:ℚ) (7046345898181,7046345898200) (by decide +kernel)

private def pw557 := cornerPower qLo qHi (6201851/8388608:ℚ) (6195876203663,6195876203685) (by decide +kernel)

private def pt139 : CornerPoint qLo qHi := ⟨pw75,pw283,![pw554,pw555,pw556,pw557]⟩

private theorem check_1100000010001 : CornerCheck form profiles criticalQ box_1100000010001 :=
  cornerCheck_leaf box_1100000010001 qloPos qBounds.1 qBounds.2 qOne.le
    pt132 pt138 pt133 pt139 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_110000001000 : CornerCheck form profiles criticalQ box_110000001000 :=
  cornerCheck_split box_110000001000 false check_1100000010000 check_1100000010001

private def box_110000001001 : RayRectangle := box_11000000100.half true true

private def box_1100000010010 : RayRectangle := box_110000001001.half false false

private def pw558 := cornerPower qLo qHi (161916027/536870912:ℚ) (1495891743863,1495891743885) (by decide +kernel)

private def pw559 := cornerPower qLo qHi (86418555/536870912:ℚ) (552978303062,552978303076) (by decide +kernel)

private def pw560 := cornerPower qLo qHi (442063749/536870912:ℚ) (7349418599343,7349418599361) (by decide +kernel)

private def pw561 := cornerPower qLo qHi (383343493/536870912:ℚ) (5863391142319,5863391142343) (by decide +kernel)

private def pt140 : CornerPoint qLo qHi := ⟨pw100,pw30,![pw558,pw559,pw560,pw561]⟩

private theorem check_1100000010010 : CornerCheck form profiles criticalQ box_1100000010010 :=
  cornerCheck_leaf box_1100000010010 qloPos qBounds.1 qBounds.2 qOne.le
    pt84 pt87 pt138 pt140 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private def box_1100000010011 : RayRectangle := box_110000001001.half false true

private def pw562 := cornerPower qLo qHi (82321151/268435456:ℚ) (1536008661983,1536008662005) (by decide +kernel)

private def pw563 := cornerPower qLo qHi (40378111/268435456:ℚ) (496662132627,496662132640) (by decide +kernel)

private def pw564 := cornerPower qLo qHi (219668737/268435456:ℚ) (7277709876846,7277709876864) (by decide +kernel)

private def pw565 := cornerPower qLo qHi (194502913/268435456:ℚ) (6001252825066,6001252825090) (by decide +kernel)

private def pt141 : CornerPoint qLo qHi := ⟨pw75,pw30,![pw562,pw563,pw564,pw565]⟩

private theorem check_1100000010011 : CornerCheck form profiles criticalQ box_1100000010011 :=
  cornerCheck_leaf box_1100000010011 qloPos qBounds.1 qBounds.2 qOne.le
    pt138 pt140 pt139 pt141 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private theorem check_110000001001 : CornerCheck form profiles criticalQ box_110000001001 :=
  cornerCheck_split box_110000001001 false check_1100000010010 check_1100000010011

private theorem check_11000000100 : CornerCheck form profiles criticalQ box_11000000100 :=
  cornerCheck_split box_11000000100 true check_110000001000 check_110000001001

private def box_11000000101 : RayRectangle := box_1100000010.half false true

private def pw566 := cornerPower qLo qHi (42523713/134217728:ℚ) (1617411296750,1617411296772) (by decide +kernel)

private def pw567 := cornerPower qLo qHi (17357889/134217728:ℚ) (390892415573,390892415585) (by decide +kernel)

private def pw568 := cornerPower qLo qHi (108471231/134217728:ℚ) (7135072587004,7135072587023) (by decide +kernel)

private def pw569 := cornerPower qLo qHi (100082623/134217728:ℚ) (6280505800691,6280505800714) (by decide +kernel)

private def pt142 : CornerPoint qLo qHi := ⟨pw54,pw30,![pw566,pw567,pw568,pw569]⟩

private theorem check_11000000101 : CornerCheck form profiles criticalQ box_11000000101 :=
  cornerCheck_leaf box_11000000101 qloPos qBounds.1 qBounds.2 qOne.le
    pt133 pt141 pt134 pt142 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_1100000010 : CornerCheck form profiles criticalQ box_1100000010 :=
  cornerCheck_split box_1100000010 false check_11000000100 check_11000000101

private def box_1100000011 : RayRectangle := box_110000001.half false true

private def pw570 := cornerPower qLo qHi (11312497/33554432:ℚ) (1784819551729,1784819551753) (by decide +kernel)

private def pw571 := cornerPower qLo qHi (2923889/33554432:ℚ) (209061547215,209061547223) (by decide +kernel)

private def pw572 := cornerPower qLo qHi (26436239/33554432:ℚ) (6852937658581,6852937658601) (by decide +kernel)

private def pt143 : CornerPoint qLo qHi := ⟨pw30,pw30,![pw570,pw571,pw572,pw572]⟩

private theorem check_1100000011 : CornerCheck form profiles criticalQ box_1100000011 :=
  cornerCheck_leaf box_1100000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt134 pt142 pt135 pt143 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_110000001 : CornerCheck form profiles criticalQ box_110000001 :=
  cornerCheck_split box_110000001 false check_1100000010 check_1100000011

private theorem check_11000000 : CornerCheck form profiles criticalQ box_11000000 :=
  cornerCheck_split box_11000000 true check_110000000 check_110000001

private def box_11000001 : RayRectangle := box_1100000.half false true

private def pw573 := cornerPower qLo qHi (25351269/67108864:ℚ) (2137515451286,2137515451311) (by decide +kernel)

private def pw574 := cornerPower qLo qHi (185445/67108864:ℚ) (880584021,880584024) (by decide +kernel)

private def pw575 := cornerPower qLo qHi (50146203/67108864:ℚ) (6301383917321,6301383917344) (by decide +kernel)

private def pw576 := cornerPower qLo qHi (58534811/67108864:ℚ) (8052071900216,8052071900231) (by decide +kernel)

private def pt144 : CornerPoint qLo qHi := ⟨pw13,pw30,![pw573,pw574,pw575,pw576]⟩

private theorem check_11000001 : CornerCheck form profiles criticalQ box_11000001 :=
  cornerCheck_leaf box_11000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt38 pt143 pt39 pt144 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_1100000 : CornerCheck form profiles criticalQ box_1100000 :=
  cornerCheck_split box_1100000 false check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half true true

private def box_11000010 : RayRectangle := box_1100001.half false false

private def box_110000100 : RayRectangle := box_11000010.half false false

private def box_1100001000 : RayRectangle := box_110000100.half true false

private def box_11000010000 : RayRectangle := box_1100001000.half false false

private def box_110000100000 : RayRectangle := box_11000010000.half true false

private def box_1100001000000 : RayRectangle := box_110000100000.half false false

private def pw577 := cornerPower qLo qHi (169828665/536870912:ℚ) (1613401371614,1613401371636) (by decide +kernel)

private def pw578 := cornerPower qLo qHi (77553977/536870912:ℚ) (465811509610,465811509623) (by decide +kernel)

private def pw579 := cornerPower qLo qHi (450928327/536870912:ℚ) (7584369913402,7584369913419) (by decide +kernel)

private def pw580 := cornerPower qLo qHi (375430855/536870912:ℚ) (5672729368736,5672729368760) (by decide +kernel)

private def pt145 : CornerPoint qLo qHi := ⟨pw100,pw365,![pw577,pw578,pw579,pw580]⟩

private theorem check_1100001000000 : CornerCheck form profiles criticalQ box_1100001000000 :=
  cornerCheck_leaf box_1100001000000 qloPos qBounds.1 qBounds.2 qOne.le
    pt87 pt97 pt140 pt145 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap38Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private def box_1100001000001 : RayRectangle := box_110000100000.half false true

private def pw581 := cornerPower qLo qHi (43138735/134217728:ℚ) (1654644341988,1654644342011) (by decide +kernel)

private def pw582 := cornerPower qLo qHi (17972911/134217728:ℚ) (413070595952,413070595964) (by decide +kernel)

private def pw583 := cornerPower qLo qHi (112050513/134217728:ℚ) (7511820927526,7511820927544) (by decide +kernel)

private def pw584 := cornerPower qLo qHi (95273297/134217728:ℚ) (5808931567328,5808931567353) (by decide +kernel)

private def pt146 : CornerPoint qLo qHi := ⟨pw75,pw365,![pw581,pw582,pw583,pw584]⟩

private theorem check_1100001000001 : CornerCheck form profiles criticalQ box_1100001000001 :=
  cornerCheck_leaf box_1100001000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt140 pt145 pt141 pt146 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap38Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private theorem check_110000100000 : CornerCheck form profiles criticalQ box_110000100000 :=
  cornerCheck_split box_110000100000 false check_1100001000000 check_1100001000001

private def box_110000100001 : RayRectangle := box_11000010000.half true true

private def box_1100001000010 : RayRectangle := box_110000100001.half false false

private def pw585 := cornerPower qLo qHi (177741303/536870912:ℚ) (1734158552071,1734158552095) (by decide +kernel)

private def pw586 := cornerPower qLo qHi (68689399/536870912:ℚ) (384290754526,384290754537) (by decide +kernel)

private def pw587 := cornerPower qLo qHi (459792905/536870912:ℚ) (7822038766767,7822038766783) (by decide +kernel)

private def pw588 := cornerPower qLo qHi (367518217/536870912:ℚ) (5484403909065,5484403909090) (by decide +kernel)

private def pt147 : CornerPoint qLo qHi := ⟨pw100,pw351,![pw585,pw586,pw587,pw588]⟩

private theorem check_1100001000010 : CornerCheck form profiles criticalQ box_1100001000010 :=
  cornerCheck_leaf box_1100001000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt97 pt100 pt145 pt147 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap39Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel)

private def box_1100001000011 : RayRectangle := box_110000100001.half false true

private def pw589 := cornerPower qLo qHi (90233789/268435456:ℚ) (1776506169306,1776506169330) (by decide +kernel)

private def pw590 := cornerPower qLo qHi (31513533/268435456:ℚ) (335306193193,335306193204) (by decide +kernel)

private def pw591 := cornerPower qLo qHi (228533315/268435456:ℚ) (7748656366527,7748656366543) (by decide +kernel)

private def pw592 := cornerPower qLo qHi (186590275/268435456:ℚ) (5618932151602,5618932151627) (by decide +kernel)

private def pt148 : CornerPoint qLo qHi := ⟨pw75,pw351,![pw589,pw590,pw591,pw592]⟩

private theorem check_1100001000011 : CornerCheck form profiles criticalQ box_1100001000011 :=
  cornerCheck_leaf box_1100001000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt145 pt147 pt146 pt148 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap39Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel)

private theorem check_110000100001 : CornerCheck form profiles criticalQ box_110000100001 :=
  cornerCheck_split box_110000100001 false check_1100001000010 check_1100001000011

private theorem check_11000010000 : CornerCheck form profiles criticalQ box_11000010000 :=
  cornerCheck_split box_11000010000 true check_110000100000 check_110000100001

private def box_11000010001 : RayRectangle := box_1100001000.half false true

private def pw593 := cornerPower qLo qHi (1452501/4194304:ℚ) (1862326738548,1862326738572) (by decide +kernel)

private def pw594 := cornerPower qLo qHi (403925/4194304:ℚ) (244967701208,244967701217) (by decide +kernel)

private def pw595 := cornerPower qLo qHi (3528235/4194304:ℚ) (7602658990216,7602658990233) (by decide +kernel)

private def pw596 := cornerPower qLo qHi (3003947/4194304:ℚ) (5891579317497,5891579317521) (by decide +kernel)

private def pt149 : CornerPoint qLo qHi := ⟨pw54,pw351,![pw593,pw594,pw595,pw596]⟩

private theorem check_11000010001 : CornerCheck form profiles criticalQ box_11000010001 :=
  cornerCheck_leaf box_11000010001 qloPos qBounds.1 qBounds.2 qOne.le
    pt141 pt148 pt142 pt149 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private theorem check_1100001000 : CornerCheck form profiles criticalQ box_1100001000 :=
  cornerCheck_split box_1100001000 false check_11000010000 check_11000010001

private def box_1100001001 : RayRectangle := box_110000100.half true true

private def box_11000010010 : RayRectangle := box_1100001001.half false false

private def box_110000100100 : RayRectangle := box_11000010010.half false false

private def box_1100001001000 : RayRectangle := box_110000100100.half true false

private def pw597 := cornerPower qLo qHi (185653941/536870912:ℚ) (1858102452043,1858102452067) (by decide +kernel)

private def pw598 := cornerPower qLo qHi (59824821/536870912:ℚ) (308708805360,308708805370) (by decide +kernel)

private def pw599 := cornerPower qLo qHi (468657483/536870912:ℚ) (8062403288633,8062403288647) (by decide +kernel)

private def pw600 := cornerPower qLo qHi (359605579/536870912:ℚ) (5298435512207,5298435512233) (by decide +kernel)

private def pt150 : CornerPoint qLo qHi := ⟨pw100,pw403,![pw597,pw598,pw599,pw600]⟩

private theorem check_1100001001000 : CornerCheck form profiles criticalQ box_1100001001000 :=
  cornerCheck_leaf box_1100001001000 qloPos qBounds.1 qBounds.2 qOne.le
    pt100 pt106 pt147 pt150 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap40Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel)

private def box_1100001001001 : RayRectangle := box_110000100100.half true true

private def pw601 := cornerPower qLo qHi (193566579/536870912:ℚ) (1985175957186,1985175957210) (by decide +kernel)

private def pw602 := cornerPower qLo qHi (50960243/536870912:ℚ) (239417840657,239417840666) (by decide +kernel)

private def pw603 := cornerPower qLo qHi (477522061/536870912:ℚ) (8305442196935,8305442196948) (by decide +kernel)

private def pw604 := cornerPower qLo qHi (351692941/536870912:ℚ) (5114845569127,5114845569153) (by decide +kernel)

private def pt151 : CornerPoint qLo qHi := ⟨pw100,pw13,![pw601,pw602,pw603,pw604]⟩

private theorem check_1100001001001 : CornerCheck form profiles criticalQ box_1100001001001 :=
  cornerCheck_leaf box_1100001001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt106 pt107 pt150 pt151 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap41Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel)

private theorem check_110000100100 : CornerCheck form profiles criticalQ box_110000100100 :=
  cornerCheck_split box_110000100100 true check_1100001001000 check_1100001001001

private def box_110000100101 : RayRectangle := box_11000010010.half false true

private def pw605 := cornerPower qLo qHi (98146427/268435456:ℚ) (2029673825030,2029673825055) (by decide +kernel)

private def pw606 := cornerPower qLo qHi (22648955/268435456:ℚ) (198646266282,198646266290) (by decide +kernel)

private def pw607 := cornerPower qLo qHi (237397893/268435456:ℚ) (8230412776806,8230412776820) (by decide +kernel)

private def pw608 := cornerPower qLo qHi (178677637/268435456:ℚ) (5245980702332,5245980702357) (by decide +kernel)

private def pt152 : CornerPoint qLo qHi := ⟨pw75,pw13,![pw605,pw606,pw607,pw608]⟩

private theorem check_110000100101 : CornerCheck form profiles criticalQ box_110000100101 :=
  cornerCheck_leaf box_110000100101 qloPos qBounds.1 qBounds.2 qOne.le
    pt147 pt151 pt148 pt152 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap37Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private theorem check_11000010010 : CornerCheck form profiles criticalQ box_11000010010 :=
  cornerCheck_split box_11000010010 false check_110000100100 check_110000100101

private def box_11000010011 : RayRectangle := box_1100001001.half false true

private def pw609 := cornerPower qLo qHi (50436351/134217728:ℚ) (2119756491214,2119756491239) (by decide +kernel)

private def pw610 := cornerPower qLo qHi (8493311/134217728:ℚ) (125908014355,125908014362) (by decide +kernel)

private def pw611 := cornerPower qLo qHi (117335809/134217728:ℚ) (8081109311308,8081109311323) (by decide +kernel)

private def pw612 := cornerPower qLo qHi (92169985/134217728:ℚ) (5511906480302,5511906480327) (by decide +kernel)

private def pt153 : CornerPoint qLo qHi := ⟨pw54,pw13,![pw609,pw610,pw611,pw612]⟩

private theorem check_11000010011 : CornerCheck form profiles criticalQ box_11000010011 :=
  cornerCheck_leaf box_11000010011 qloPos qBounds.1 qBounds.2 qOne.le
    pt148 pt152 pt149 pt153 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap37Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private theorem check_1100001001 : CornerCheck form profiles criticalQ box_1100001001 :=
  cornerCheck_split box_1100001001 false check_11000010010 check_11000010011

private theorem check_110000100 : CornerCheck form profiles criticalQ box_110000100 :=
  cornerCheck_split box_110000100 true check_1100001000 check_1100001001

private def box_110000101 : RayRectangle := box_11000010.half false true

private def pw613 := cornerPower qLo qHi (26581313/67108864:ℚ) (2304212888952,2304212888977) (by decide +kernel)

private def pw614 := cornerPower qLo qHi (1415489/67108864:ℚ) (22070060476,22070060480) (by decide +kernel)

private def pw615 := cornerPower qLo qHi (57304767/67108864:ℚ) (7785540910536,7785540910552) (by decide +kernel)

private def pw616 := cornerPower qLo qHi (48916159/67108864:ℚ) (6058163637646,6058163637670) (by decide +kernel)

private def pt154 : CornerPoint qLo qHi := ⟨pw30,pw13,![pw613,pw614,pw615,pw616]⟩

private theorem check_110000101 : CornerCheck form profiles criticalQ box_110000101 :=
  cornerCheck_leaf box_110000101 qloPos qBounds.1 qBounds.2 qOne.le
    pt142 pt153 pt143 pt154 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_11000010 : CornerCheck form profiles criticalQ box_11000010 :=
  cornerCheck_split box_11000010 false check_110000100 check_110000101

private def box_11000011 : RayRectangle := box_1100001.half false true

private def pw617 := cornerPower qLo qHi (7326897/16777216:ℚ) (2689866920329,2689866920356) (by decide +kernel)

private def pw618 := cornerPower qLo qHi (1061711/16777216:ℚ) (125916872491,125916872498) (by decide +kernel)

private def pw619 := cornerPower qLo qHi (13644623/16777216:ℚ) (7206698823186,7206698823205) (by decide +kernel)

private def pt155 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw617,pw618,pw619,pw619]⟩

private theorem check_11000011 : CornerCheck form profiles criticalQ box_11000011 :=
  cornerCheck_leaf box_11000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt143 pt154 pt144 pt155 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_1100001 : CornerCheck form profiles criticalQ box_1100001 :=
  cornerCheck_split box_1100001 false check_11000010 check_11000011

private theorem check_110000 : CornerCheck form profiles criticalQ box_110000 :=
  cornerCheck_split box_110000 true check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half false true

private def box_1100010 : RayRectangle := box_110001.half true false

private def pw620 := cornerPower qLo qHi (30803819/67108864:ℚ) (2910749236049,2910749236076) (by decide +kernel)

private def pw621 := cornerPower qLo qHi (11139221/67108864:ℚ) (580561210457,580561210471) (by decide +kernel)

private def pw622 := cornerPower qLo qHi (44693653/67108864:ℚ) (5250494106208,5250494106234) (by decide +kernel)

private def pw623 := cornerPower qLo qHi (69859477/67108864:ℚ) (10657378067465,10657378067473) (by decide +kernel)

private def pt156 : CornerPoint qLo qHi := ⟨pw3,pw30,![pw620,pw621,pw622,pw623]⟩

private theorem check_1100010 : CornerCheck form profiles criticalQ box_1100010 :=
  cornerCheck_leaf box_1100010 qloPos qBounds.1 qBounds.2 qOne.le
    pt39 pt144 pt41 pt156 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_1100011 : RayRectangle := box_110001.half true true

private def box_11000110 : RayRectangle := box_1100011.half false false

private def pw624 := cornerPower qLo qHi (3509693/8388608:ℚ) (2513143392415,2513143392441) (by decide +kernel)

private def pw625 := cornerPower qLo qHi (684611/8388608:ℚ) (188439027841,188439027849) (by decide +kernel)

private def pw626 := cornerPower qLo qHi (5927491/8388608:ℚ) (5767100840312,5767100840336) (by decide +kernel)

private def pw627 := cornerPower qLo qHi (8024643/8388608:ℚ) (9321096359953,9321096359961) (by decide +kernel)

private def pt157 : CornerPoint qLo qHi := ⟨pw441,pw30,![pw624,pw625,pw626,pw627]⟩

private def pw628 := cornerPower qLo qHi (32033863/67108864:ℚ) (3097110387974,3097110388002) (by decide +kernel)

private def pw629 := cornerPower qLo qHi (9909177/67108864:ℚ) (482285943840,482285943853) (by decide +kernel)

private def pw630 := cornerPower qLo qHi (51852217/67108864:ℚ) (6644530463970,6644530463991) (by decide +kernel)

private def pw631 := cornerPower qLo qHi (60240825/67108864:ℚ) (8427188935048,8427188935061) (by decide +kernel)

private def pt158 : CornerPoint qLo qHi := ⟨pw441,pw13,![pw628,pw629,pw630,pw631]⟩

private theorem check_11000110 : CornerCheck form profiles criticalQ box_11000110 :=
  cornerCheck_leaf box_11000110 qloPos qBounds.1 qBounds.2 qOne.le
    pt144 pt155 pt157 pt158 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap42Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_11000111 : RayRectangle := box_1100011.half false true

private def pw632 := cornerPower qLo qHi (17380069/33554432:ℚ) (3525159378123,3525159378151) (by decide +kernel)

private def pw633 := cornerPower qLo qHi (7785755/33554432:ℚ) (987238027284,987238027302) (by decide +kernel)

private def pw634 := cornerPower qLo qHi (24562971/33554432:ℚ) (6099394462696,6099394462720) (by decide +kernel)

private def pw635 := cornerPower qLo qHi (32951579/33554432:ℚ) (9716739105851,9716739105855) (by decide +kernel)

private def pt159 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw632,pw633,pw634,pw635]⟩

private theorem check_11000111 : CornerCheck form profiles criticalQ box_11000111 :=
  cornerCheck_leaf box_11000111 qloPos qBounds.1 qBounds.2 qOne.le
    pt157 pt158 pt156 pt159 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap45Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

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

private def box_1100100000 : RayRectangle := box_110010000.half true false

private def box_11001000000 : RayRectangle := box_1100100000.half false false

private def pw636 := cornerPower qLo qHi (106059065/268435456:ℚ) (2295076516763,2295076516789) (by decide +kernel)

private def pw637 := cornerPower qLo qHi (13784377/268435456:ℚ) (90420263184,90420263190) (by decide +kernel)

private def pw638 := cornerPower qLo qHi (246262471/268435456:ℚ) (8722809654164,8722809654175) (by decide +kernel)

private def pw639 := cornerPower qLo qHi (170764999/268435456:ℚ) (4882568577162,4882568577189) (by decide +kernel)

private def pt160 : CornerPoint qLo qHi := ⟨pw75,pw450,![pw636,pw637,pw638,pw639]⟩

private theorem check_11001000000 : CornerCheck form profiles criticalQ box_11001000000 :=
  cornerCheck_leaf box_11001000000 qloPos qBounds.1 qBounds.2 qOne.le
    pt107 pt114 pt152 pt160 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap43Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel)

private def box_11001000001 : RayRectangle := box_1100100000.half false true

private def pw640 := cornerPower qLo qHi (27196335/67108864:ℚ) (2389282730908,2389282730934) (by decide +kernel)

private def pw641 := cornerPower qLo qHi (2030511/67108864:ℚ) (39098970375,39098970380) (by decide +kernel)

private def pw642 := cornerPower qLo qHi (60884049/67108864:ℚ) (8570251247973,8570251247985) (by decide +kernel)

private def pw643 := cornerPower qLo qHi (44106833/67108864:ℚ) (5141650188577,5141650188603) (by decide +kernel)

private def pt161 : CornerPoint qLo qHi := ⟨pw54,pw450,![pw640,pw641,pw642,pw643]⟩

private theorem check_11001000001 : CornerCheck form profiles criticalQ box_11001000001 :=
  cornerCheck_leaf box_11001000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt152 pt160 pt153 pt161 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap43Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel)

private theorem check_1100100000 : CornerCheck form profiles criticalQ box_1100100000 :=
  cornerCheck_split box_1100100000 false check_11001000000 check_11001000001

private def box_1100100001 : RayRectangle := box_110010000.half true true

private def pw644 := cornerPower qLo qHi (58348989/134217728:ℚ) (2670531707272,2670531707298) (by decide +kernel)

private def pw645 := cornerPower qLo qHi (371267/134217728:ℚ) (882003128,882003131) (by decide +kernel)

private def pw646 := cornerPower qLo qHi (126200387/134217728:ℚ) (9069921474599,9069921474608) (by decide +kernel)

private def pw647 := cornerPower qLo qHi (84257347/134217728:ℚ) (4780983556207,4780983556234) (by decide +kernel)

private def pt162 : CornerPoint qLo qHi := ⟨pw54,pw441,![pw644,pw645,pw646,pw647]⟩

private theorem check_1100100001 : CornerCheck form profiles criticalQ box_1100100001 :=
  cornerCheck_leaf box_1100100001 qloPos qBounds.1 qBounds.2 qOne.le
    pt114 pt115 pt161 pt162 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap44Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel)

private theorem check_110010000 : CornerCheck form profiles criticalQ box_110010000 :=
  cornerCheck_split box_110010000 true check_1100100000 check_1100100001

private def box_110010001 : RayRectangle := box_11001000.half false true

private def pw648 := cornerPower qLo qHi (954301/2097152:ℚ) (2870983804355,2870983804382) (by decide +kernel)

private def pw649 := cornerPower qLo qHi (94275/2097152:ℚ) (73229426374,73229426379) (by decide +kernel)

private def pw650 := cornerPower qLo qHi (1929283/2097152:ℚ) (8761339591625,8761339591636) (by decide +kernel)

private def pw651 := cornerPower qLo qHi (1404995/2097152:ℚ) (5300143665928,5300143665954) (by decide +kernel)

private def pt163 : CornerPoint qLo qHi := ⟨pw30,pw441,![pw648,pw649,pw650,pw651]⟩

private theorem check_110010001 : CornerCheck form profiles criticalQ box_110010001 :=
  cornerCheck_leaf box_110010001 qloPos qBounds.1 qBounds.2 qOne.le
    pt153 pt162 pt154 pt163 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap42Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel)

private theorem check_11001000 : CornerCheck form profiles criticalQ box_11001000 :=
  cornerCheck_split box_11001000 false check_110010000 check_110010001

private def box_11001001 : RayRectangle := box_1100100.half true true

private def pw652 := cornerPower qLo qHi (34493951/67108864:ℚ) (3482469171987,3482469172014) (by decide +kernel)

private def pw653 := cornerPower qLo qHi (7449089/67108864:ℚ) (306812600693,306812600703) (by decide +kernel)

private def pw654 := cornerPower qLo qHi (66169345/67108864:ℚ) (9779016812921,9779016812925) (by decide +kernel)

private def pw655 := cornerPower qLo qHi (41003521/67108864:ℚ) (4580189292022,4580189292049) (by decide +kernel)

private def pt164 : CornerPoint qLo qHi := ⟨pw30,pw3,![pw652,pw653,pw654,pw655]⟩

private theorem check_11001001 : CornerCheck form profiles criticalQ box_11001001 :=
  cornerCheck_leaf box_11001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt115 pt116 pt163 pt164 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap45Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel)

private theorem check_1100100 : CornerCheck form profiles criticalQ box_1100100 :=
  cornerCheck_split box_1100100 true check_11001000 check_11001001

private def box_1100101 : RayRectangle := box_110010.half false true

private def box_11001010 : RayRectangle := box_1100101.half true false

private def pw656 := cornerPower qLo qHi (33263907/67108864:ℚ) (3287705606831,3287705606859) (by decide +kernel)

private def pw657 := cornerPower qLo qHi (8679133/67108864:ℚ) (390905871804,390905871816) (by decide +kernel)

private def pw658 := cornerPower qLo qHi (59010781/67108864:ℚ) (8156093250838,8156093250852) (by decide +kernel)

private def pw659 := cornerPower qLo qHi (50622173/67108864:ℚ) (6396444149553,6396444149575) (by decide +kernel)

private def pt165 : CornerPoint qLo qHi := ⟨pw13,pw441,![pw656,pw657,pw658,pw659]⟩

private theorem check_11001010 : CornerCheck form profiles criticalQ box_11001010 :=
  cornerCheck_leaf box_11001010 qloPos qBounds.1 qBounds.2 qOne.le
    pt154 pt163 pt155 pt165 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap42Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel)

private def box_11001011 : RayRectangle := box_1100101.half true true

private def pw660 := cornerPower qLo qHi (18610113/33554432:ℚ) (3928693992538,3928693992566) (by decide +kernel)

private def pw661 := cornerPower qLo qHi (6555711/33554432:ℚ) (751718773855,751718773871) (by decide +kernel)

private def pw662 := cornerPower qLo qHi (31721535/33554432:ℚ) (9148159648623,9148159648632) (by decide +kernel)

private def pw663 := cornerPower qLo qHi (23332927/33554432:ℚ) (5622423510175,5622423510200) (by decide +kernel)

private def pt166 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw660,pw661,pw662,pw663]⟩

private theorem check_11001011 : CornerCheck form profiles criticalQ box_11001011 :=
  cornerCheck_leaf box_11001011 qloPos qBounds.1 qBounds.2 qOne.le
    pt163 pt164 pt165 pt166 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap45Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel)

private theorem check_1100101 : CornerCheck form profiles criticalQ box_1100101 :=
  cornerCheck_split box_1100101 true check_11001010 check_11001011

private theorem check_110010 : CornerCheck form profiles criticalQ box_110010 :=
  cornerCheck_split box_110010 false check_1100100 check_1100101

private def box_110011 : RayRectangle := box_11001.half false true

private def box_1100110 : RayRectangle := box_110011.half false false

private def pw664 := cornerPower qLo qHi (39946501/67108864:ℚ) (4394466290510,4394466290537) (by decide +kernel)

private def pw665 := cornerPower qLo qHi (18773755/67108864:ℚ) (1327862758366,1327862758387) (by decide +kernel)

private def pw666 := cornerPower qLo qHi (60716795/67108864:ℚ) (8532966061884,8532966061896) (by decide +kernel)

private def pw667 := cornerPower qLo qHi (52328187/67108864:ℚ) (6741460526723,6741460526744) (by decide +kernel)

private def pt167 : CornerPoint qLo qHi := ⟨pw441,pw3,![pw664,pw665,pw666,pw667]⟩

private theorem check_1100110 : CornerCheck form profiles criticalQ box_1100110 :=
  cornerCheck_leaf box_1100110 qloPos qBounds.1 qBounds.2 qOne.le
    pt155 pt166 pt158 pt167 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap42Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_1100111 : RayRectangle := box_110011.half false true

private def box_11001110 : RayRectangle := box_1100111.half true false

private def pw668 := cornerPower qLo qHi (17995091/33554432:ℚ) (3724909569682,3724909569709) (by decide +kernel)

private def pw669 := cornerPower qLo qHi (7170733/33554432:ℚ) (866522378663,866522378681) (by decide +kernel)

private def pw670 := cornerPower qLo qHi (28142253/33554432:ℚ) (7566988681294,7566988681311) (by decide +kernel)

private def pt168 : CornerPoint qLo qHi := ⟨pw441,pw441,![pw668,pw669,pw670,pw670]⟩

private def pw671 := cornerPower qLo qHi (38716457/67108864:ℚ) (4181935927585,4181935927613) (by decide +kernel)

private def pw672 := cornerPower qLo qHi (20003799/67108864:ℚ) (1468374638737,1468374638759) (by decide +kernel)

private def pw673 := cornerPower qLo qHi (53558231/67108864:ℚ) (6994346074099,6994346074119) (by decide +kernel)

private def pw674 := cornerPower qLo qHi (61946839/67108864:ℚ) (8808572543679,8808572543690) (by decide +kernel)

private def pt169 : CornerPoint qLo qHi := ⟨pw3,pw441,![pw671,pw672,pw673,pw674]⟩

private theorem check_11001110 : CornerCheck form profiles criticalQ box_11001110 :=
  cornerCheck_leaf box_11001110 qloPos qBounds.1 qBounds.2 qOne.le
    pt158 pt168 pt159 pt169 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap45Cap) (ey:=gap42Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel)

private def box_11001111 : RayRectangle := box_1100111.half true true

private def pw675 := cornerPower qLo qHi (5334097/8388608:ℚ) (4879220244776,4879220244802) (by decide +kernel)

private def pw676 := cornerPower qLo qHi (3054511/8388608:ℚ) (2016510765711,2016510765736) (by decide +kernel)

private def pw677 := cornerPower qLo qHi (7248815/8388608:ℚ) (7933724343441,7933724343457) (by decide +kernel)

private def pt170 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw675,pw676,pw677,pw677]⟩

private theorem check_11001111 : CornerCheck form profiles criticalQ box_11001111 :=
  cornerCheck_leaf box_11001111 qloPos qBounds.1 qBounds.2 qOne.le
    pt168 pt167 pt169 pt170 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap45Cap) (ey:=gap45Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel)

private theorem check_1100111 : CornerCheck form profiles criticalQ box_1100111 :=
  cornerCheck_split box_1100111 true check_11001110 check_11001111

private theorem check_110011 : CornerCheck form profiles criticalQ box_110011 :=
  cornerCheck_split box_110011 false check_1100110 check_1100111

private theorem check_11001 : CornerCheck form profiles criticalQ box_11001 :=
  cornerCheck_split box_11001 false check_110010 check_110011

private theorem check_1100 : CornerCheck form profiles criticalQ box_1100 :=
  cornerCheck_split box_1100 true check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half false true

private def box_11010 : RayRectangle := box_1101.half true false

private def box_110100 : RayRectangle := box_11010.half false false

private def box_1101000 : RayRectangle := box_110100.half true false

private def pw678 := cornerPower qLo qHi (36256369/67108864:ℚ) (3768669339360,3768669339387) (by decide +kernel)

private def pw679 := cornerPower qLo qHi (22463887/67108864:ℚ) (1764717846210,1764717846234) (by decide +kernel)

private def pw680 := cornerPower qLo qHi (39241103/67108864:ℚ) (4272110026232,4272110026259) (by decide +kernel)

private def pw681 := cornerPower qLo qHi (81184143/67108864:ℚ) (13522676122274,13522676122304) (by decide +kernel)

private def pt171 : CornerPoint qLo qHi := ⟨pw163,pw30,![pw678,pw679,pw680,pw681]⟩

private theorem check_1101000 : CornerCheck form profiles criticalQ box_1101000 :=
  cornerCheck_leaf box_1101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt41 pt156 pt44 pt171 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_1101001 : RayRectangle := box_110100.half true true

private def pw682 := cornerPower qLo qHi (2513293/4194304:ℚ) (4440968978183,4440968978210) (by decide +kernel)

private def pw683 := cornerPower qLo qHi (1681011/4194304:ℚ) (2347622547315,2347622547341) (by decide +kernel)

private def pw684 := cornerPower qLo qHi (2729587/4194304:ℚ) (5061796705743,5061796705769) (by decide +kernel)

private def pw685 := cornerPower qLo qHi (4826739/4194304:ℚ) (12493181849095,12493181849117) (by decide +kernel)

private def pt172 : CornerPoint qLo qHi := ⟨pw163,pw13,![pw682,pw683,pw684,pw685]⟩

private theorem check_1101001 : CornerCheck form profiles criticalQ box_1101001 :=
  cornerCheck_leaf box_1101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt156 pt159 pt171 pt172 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_110100 : CornerCheck form profiles criticalQ box_110100 :=
  cornerCheck_split box_110100 true check_1101000 check_1101001

private def box_110101 : RayRectangle := box_11010.half false true

private def box_1101010 : RayRectangle := box_110101.half true false

private def pw686 := cornerPower qLo qHi (41708919/67108864:ℚ) (4705702690649,4705702690676) (by decide +kernel)

private def pw687 := cornerPower qLo qHi (33788553/67108864:ℚ) (3370271279554,3370271279581) (by decide +kernel)

private def pw688 := cornerPower qLo qHi (92508809/67108864:ℚ) (16632167433599,16632167433659) (by decide +kernel)

private def pt173 : CornerPoint qLo qHi := ⟨pw0,pw30,![pw686,pw687,pw687,pw688]⟩

private theorem check_1101010 : CornerCheck form profiles criticalQ box_1101010 :=
  cornerCheck_leaf box_1101010 qloPos qBounds.1 qBounds.2 qOne.le
    pt44 pt171 pt45 pt173 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_1101011 : RayRectangle := box_110101.half true true

private def pw689 := cornerPower qLo qHi (22832619/33554432:ℚ) (5432547386212,5432547386237) (by decide +kernel)

private def pw690 := cornerPower qLo qHi (19110421/33554432:ℚ) (4097405472817,4097405472845) (by decide +kernel)

private def pw691 := cornerPower qLo qHi (44276245/33554432:ℚ) (15518959347021,15518959347070) (by decide +kernel)

private def pt174 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw689,pw690,pw690,pw691]⟩

private theorem check_1101011 : CornerCheck form profiles criticalQ box_1101011 :=
  cornerCheck_leaf box_1101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt171 pt172 pt173 pt174 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_110101 : CornerCheck form profiles criticalQ box_110101 :=
  cornerCheck_split box_110101 true check_1101010 check_1101011

private theorem check_11010 : CornerCheck form profiles criticalQ box_11010 :=
  cornerCheck_split box_11010 false check_110100 check_110101

private def box_11011 : RayRectangle := box_1101.half true true

private def box_110110 : RayRectangle := box_11011.half false false

private def box_1101100 : RayRectangle := box_110110.half true false

private def box_11011000 : RayRectangle := box_1101100.half false false

private def box_110110000 : RayRectangle := box_11011000.half true false

private def pw692 := cornerPower qLo qHi (73476595/134217728:ℚ) (3848374675266,3848374675294) (by decide +kernel)

private def pw693 := cornerPower qLo qHi (35575309/134217728:ℚ) (1219027826468,1219027826488) (by decide +kernel)

private def pw694 := cornerPower qLo qHi (102684173/134217728:ℚ) (6541220059270,6541220059291) (by decide +kernel)

private def pw695 := cornerPower qLo qHi (127849997/134217728:ℚ) (9258545640319,9258545640326) (by decide +kernel)

private def pt175 : CornerPoint qLo qHi := ⟨pw3,pw450,![pw692,pw693,pw694,pw695]⟩

private def pw696 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw697 := cornerPower qLo qHi (37486413/67108864:ℚ) (3973319340344,3973319340372) (by decide +kernel)

private def pw698 := cornerPower qLo qHi (21233843/67108864:ℚ) (1614035018490,1614035018513) (by decide +kernel)

private def pw699 := cornerPower qLo qHi (46399667/67108864:ℚ) (5571677203537,5571677203562) (by decide +kernel)

private def pw700 := cornerPower qLo qHi (71565491/67108864:ℚ) (11072817069743,11072817069753) (by decide +kernel)

private def pt176 : CornerPoint qLo qHi := ⟨pw696,pw13,![pw697,pw698,pw699,pw700]⟩

private def pw701 := cornerPower qLo qHi (78929145/134217728:ℚ) (4310734330574,4310734330601) (by decide +kernel)

private def pw702 := cornerPower qLo qHi (46899975/134217728:ℚ) (1889065636270,1889065636294) (by decide +kernel)

private def pw703 := cornerPower qLo qHi (97231623/134217728:ℚ) (5999313108591,5999313108615) (by decide +kernel)

private def pw704 := cornerPower qLo qHi (139174663/134217728:ℚ) (10591650159469,10591650159476) (by decide +kernel)

private def pt177 : CornerPoint qLo qHi := ⟨pw696,pw450,![pw701,pw702,pw703,pw704]⟩

private def gap48Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (5/8:ℚ) pw14.cert.values.hi

private theorem gap48 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap48Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_110110000 : CornerCheck form profiles criticalQ box_110110000 :=
  cornerCheck_leaf box_110110000 qloPos qBounds.1 qBounds.2 qOne.le
    pt159 pt175 pt176 pt177 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap48Cap) (ey:=gap43Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap48) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel)

private def box_110110001 : RayRectangle := box_11011000.half true true

private def pw705 := cornerPower qLo qHi (10360683/16777216:ℚ) (4658192229619,4658192229646) (by decide +kernel)

private def pw706 := cornerPower qLo qHi (6416533/16777216:ℚ) (2179745565779,2179745565805) (by decide +kernel)

private def pw707 := cornerPower qLo qHi (12707989/16777216:ℚ) (6438508374105,6438508374127) (by decide +kernel)

private def pw708 := cornerPower qLo qHi (16902293/16777216:ℚ) (10118419037456,10118419037459) (by decide +kernel)

private def pt178 : CornerPoint qLo qHi := ⟨pw696,pw441,![pw705,pw706,pw707,pw708]⟩

private theorem check_110110001 : CornerCheck form profiles criticalQ box_110110001 :=
  cornerCheck_leaf box_110110001 qloPos qBounds.1 qBounds.2 qOne.le
    pt175 pt169 pt177 pt178 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap48Cap) (ey:=gap44Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap48) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel)

private theorem check_11011000 : CornerCheck form profiles criticalQ box_11011000 :=
  cornerCheck_split box_11011000 true check_110110000 check_110110001

private def box_11011001 : RayRectangle := box_1101100.half false true

private def box_110110010 : RayRectangle := box_11011001.half true false

private def pw709 := cornerPower qLo qHi (84381695/134217728:ℚ) (4792171612657,4792171612684) (by decide +kernel)

private def pw710 := cornerPower qLo qHi (58224641/134217728:ℚ) (2661517006093,2661517006120) (by decide +kernel)

private def pw711 := cornerPower qLo qHi (91779073/134217728:ℚ) (5474900583343,5474900583369) (by decide +kernel)

private def pw712 := cornerPower qLo qHi (150499329/134217728:ℚ) (11989794907029,11989794907046) (by decide +kernel)

private def pt179 : CornerPoint qLo qHi := ⟨pw163,pw450,![pw709,pw710,pw711,pw712]⟩

private def pw713 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def gap49Cap : ℚ := cornerSeparatedError qHi (5/8:ℚ) (3/4:ℚ) pw713.cert.values.hi

private theorem gap49 : MomentGapBound criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap49Cap:ℝ) :=
  momentGapBound_rational_separated pw713 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_110110010 : CornerCheck form profiles criticalQ box_110110010 :=
  cornerCheck_leaf box_110110010 qloPos qBounds.1 qBounds.2 qOne.le
    pt176 pt177 pt172 pt179 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap49Cap) (ey:=gap43Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap49) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel)

private def box_110110011 : RayRectangle := box_11011001.half true true

private def pw714 := cornerPower qLo qHi (44169007/67108864:ℚ) (5153142395418,5153142395444) (by decide +kernel)

private def pw715 := cornerPower qLo qHi (31328465/67108864:ℚ) (2989714958032,2989714958059) (by decide +kernel)

private def pw716 := cornerPower qLo qHi (48105681/67108864:ℚ) (5899844187210,5899844187234) (by decide +kernel)

private def pw717 := cornerPower qLo qHi (73271505/67108864:ℚ) (11494090188482,11494090188496) (by decide +kernel)

private def pt180 : CornerPoint qLo qHi := ⟨pw163,pw441,![pw714,pw715,pw716,pw717]⟩

private theorem check_110110011 : CornerCheck form profiles criticalQ box_110110011 :=
  cornerCheck_leaf box_110110011 qloPos qBounds.1 qBounds.2 qOne.le
    pt177 pt178 pt179 pt180 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap49Cap) (ey:=gap44Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap49) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel)

private theorem check_11011001 : CornerCheck form profiles criticalQ box_11011001 :=
  cornerCheck_split box_11011001 true check_110110010 check_110110011

private theorem check_1101100 : CornerCheck form profiles criticalQ box_1101100 :=
  cornerCheck_split box_1101100 false check_11011000 check_11011001

private def box_1101101 : RayRectangle := box_110110.half true true

private def box_11011010 : RayRectangle := box_1101101.half false false

private def box_110110100 : RayRectangle := box_11011010.half true false

private def pw718 := cornerPower qLo qHi (7/16:ℚ) (2697513854924,2697513854951) (by decide +kernel)

private def pw719 := cornerPower qLo qHi (81389233/134217728:ℚ) (4525620228289,4525620228316) (by decide +kernel)

private def pw720 := cornerPower qLo qHi (44439887/134217728:ℚ) (1734440699658,1734440699682) (by decide +kernel)

private def pw721 := cornerPower qLo qHi (111548751/134217728:ℚ) (7458575955715,7458575955733) (by decide +kernel)

private def pw722 := cornerPower qLo qHi (119937359/134217728:ℚ) (8366927788916,8366927788929) (by decide +kernel)

private def pt181 : CornerPoint qLo qHi := ⟨pw3,pw718,![pw719,pw720,pw721,pw722]⟩

private def pw723 := cornerPower qLo qHi (86841783/134217728:ℚ) (5015491117432,5015491117458) (by decide +kernel)

private def pw724 := cornerPower qLo qHi (55764553/134217728:ℚ) (2485498050539,2485498050565) (by decide +kernel)

private def pw725 := cornerPower qLo qHi (106096201/134217728:ℚ) (6889051009401,6889051009421) (by decide +kernel)

private def pw726 := cornerPower qLo qHi (131262025/134217728:ℚ) (9653219278452,9653219278458) (by decide +kernel)

private def pt182 : CornerPoint qLo qHi := ⟨pw696,pw718,![pw723,pw724,pw725,pw726]⟩

private def gap50Cap : ℚ := cornerSeparatedError qHi (3/8:ℚ) (7/16:ℚ) pw472.cert.values.hi

private theorem gap50 : MomentGapBound criticalQ ((3/8:ℚ):ℝ) ((7/16:ℚ):ℝ) (gap50Cap:ℝ) :=
  momentGapBound_rational_separated pw472 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_110110100 : CornerCheck form profiles criticalQ box_110110100 :=
  cornerCheck_leaf box_110110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt169 pt181 pt178 pt182 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap48Cap) (ey:=gap50Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap48) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap50) hp (by decide +kernel)

private def box_110110101 : RayRectangle := box_11011010.half true true

private def pw727 := cornerPower qLo qHi (45399051/67108864:ℚ) (5382442281902,5382442281928) (by decide +kernel)

private def pw728 := cornerPower qLo qHi (30098421/67108864:ℚ) (2805812991197,2805812991224) (by decide +kernel)

private def pw729 := cornerPower qLo qHi (55264245/67108864:ℚ) (7350741722807,7350741722825) (by decide +kernel)

private def pw730 := cornerPower qLo qHi (63652853/67108864:ℚ) (9196150499706,9196150499714) (by decide +kernel)

private def pt183 : CornerPoint qLo qHi := ⟨pw696,pw3,![pw727,pw728,pw729,pw730]⟩

private def pw731 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def gap51Cap : ℚ := cornerSeparatedError qHi (7/16:ℚ) (1/2:ℚ) pw731.cert.values.hi

private theorem gap51 : MomentGapBound criticalQ ((7/16:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap51Cap:ℝ) :=
  momentGapBound_rational_separated pw731 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_110110101 : CornerCheck form profiles criticalQ box_110110101 :=
  cornerCheck_leaf box_110110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt181 pt170 pt182 pt183 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap48Cap) (ey:=gap51Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap48) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap51) hp (by decide +kernel)

private theorem check_11011010 : CornerCheck form profiles criticalQ box_11011010 :=
  cornerCheck_split box_11011010 true check_110110100 check_110110101

private def box_11011011 : RayRectangle := box_1101101.half false true

private def box_110110110 : RayRectangle := box_11011011.half true false

private def box_1101101100 : RayRectangle := box_110110110.half false false

private def pw732 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (by decide +kernel)

private def pw733 := cornerPower qLo qHi (85611739/134217728:ℚ) (4903362130437,4903362130464) (by decide +kernel)

private def pw734 := cornerPower qLo qHi (56994597/134217728:ℚ) (2572951966330,2572951966357) (by decide +kernel)

private def pw735 := cornerPower qLo qHi (98937637/134217728:ℚ) (6167005460967,6167005460990) (by decide +kernel)

private def pw736 := cornerPower qLo qHi (140880677/134217728:ℚ) (10798167576755,10798167576763) (by decide +kernel)

private def pt184 : CornerPoint qLo qHi := ⟨pw732,pw441,![pw733,pw734,pw735,pw736]⟩

private def pw737 := cornerPower qLo qHi (44784029/67108864:ℚ) (5267331820579,5267331820604) (by decide +kernel)

private def pw738 := cornerPower qLo qHi (30713443/67108864:ℚ) (2897225417054,2897225417081) (by decide +kernel)

private def pw739 := cornerPower qLo qHi (51684963/67108864:ℚ) (6610592766738,6610592766759) (by decide +kernel)

private def pw740 := cornerPower qLo qHi (68462179/67108864:ℚ) (10321502949864,10321502949869) (by decide +kernel)

private def pt185 : CornerPoint qLo qHi := ⟨pw732,pw718,![pw737,pw738,pw739,pw740]⟩

private def gap52Cap : ℚ := cornerSeparatedError qHi (5/8:ℚ) (11/16:ℚ) pw713.cert.values.hi

private theorem gap52 : MomentGapBound criticalQ ((5/8:ℚ):ℝ) ((11/16:ℚ):ℝ) (gap52Cap:ℝ) :=
  momentGapBound_rational_separated pw713 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1101101100 : CornerCheck form profiles criticalQ box_1101101100 :=
  cornerCheck_leaf box_1101101100 qloPos qBounds.1 qBounds.2 qOne.le
    pt178 pt182 pt184 pt185 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap52Cap) (ey:=gap50Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap52) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap50) hp (by decide +kernel)

private def box_1101101101 : RayRectangle := box_110110110.half false true

private def pw741 := cornerPower qLo qHi (92294333/134217728:ℚ) (5523697230071,5523697230096) (by decide +kernel)

private def pw742 := cornerPower qLo qHi (67089219/134217728:ℚ) (3331786894680,3331786894707) (by decide +kernel)

private def pw743 := cornerPower qLo qHi (100643651/134217728:ℚ) (6336397895015,6336397895037) (by decide +kernel)

private def pw744 := cornerPower qLo qHi (142586691/134217728:ℚ) (11006153117301,11006153117311) (by decide +kernel)

private def pt186 : CornerPoint qLo qHi := ⟨pw163,pw718,![pw741,pw742,pw743,pw744]⟩

private def pw745 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def gap53Cap : ℚ := cornerSeparatedError qHi (11/16:ℚ) (3/4:ℚ) pw745.cert.values.hi

private theorem gap53 : MomentGapBound criticalQ ((11/16:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap53Cap:ℝ) :=
  momentGapBound_rational_separated pw745 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1101101101 : CornerCheck form profiles criticalQ box_1101101101 :=
  cornerCheck_leaf box_1101101101 qloPos qBounds.1 qBounds.2 qOne.le
    pt184 pt185 pt180 pt186 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap53Cap) (ey:=gap50Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap53) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap50) hp (by decide +kernel)

private theorem check_110110110 : CornerCheck form profiles criticalQ box_110110110 :=
  cornerCheck_split box_110110110 false check_1101101100 check_1101101101

private def box_110110111 : RayRectangle := box_11011011.half true true

private def box_1101101110 : RayRectangle := box_110110111.half false false

private def pw746 := cornerPower qLo qHi (93524377/134217728:ℚ) (5640830689470,5640830689495) (by decide +kernel)

private def pw747 := cornerPower qLo qHi (65859175/134217728:ℚ) (3235487628828,3235487628855) (by decide +kernel)

private def pw748 := cornerPower qLo qHi (107802215/134217728:ℚ) (7065449302615,7065449302635) (by decide +kernel)

private def pw749 := cornerPower qLo qHi (132968039/134217728:ℚ) (9852827993757,9852827993761) (by decide +kernel)

private def pt187 : CornerPoint qLo qHi := ⟨pw732,pw3,![pw746,pw747,pw748,pw749]⟩

private theorem check_1101101110 : CornerCheck form profiles criticalQ box_1101101110 :=
  cornerCheck_leaf box_1101101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt182 pt183 pt185 pt187 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap52Cap) (ey:=gap51Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap52) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap51) hp (by decide +kernel)

private def box_1101101111 : RayRectangle := box_110110111.half false true

private def box_11011011110 : RayRectangle := box_1101101111.half true false

private def pw750 := cornerPower qLo qHi (15/32:ℚ) (3009222285514,3009222285541) (by decide +kernel)

private def pw751 := cornerPower qLo qHi (183092435/268435456:ℚ) (5452900944285,5452900944311) (by decide +kernel)

private def pw752 := cornerPower qLo qHi (127286061/268435456:ℚ) (3064633798420,3064633798447) (by decide +kernel)

private def pw753 := cornerPower qLo qHi (211172141/268435456:ℚ) (6836624823763,6836624823784) (by decide +kernel)

private def pw754 := cornerPower qLo qHi (269892397/268435456:ℚ) (10086160743182,10086160743185) (by decide +kernel)

private def pt188 : CornerPoint qLo qHi := ⟨pw732,pw750,![pw751,pw752,pw753,pw754]⟩

private def pw755 := cornerPower qLo qHi (188544985/268435456:ℚ) (5712514264343,5712514264367) (by decide +kernel)

private def pw756 := cornerPower qLo qHi (138610727/268435456:ℚ) (3507902790668,3507902790696) (by decide +kernel)

private def pw757 := cornerPower qLo qHi (205719591/268435456:ℚ) (6558960791491,6558960791512) (by decide +kernel)

private def pw758 := cornerPower qLo qHi (281217063/268435456:ℚ) (10765125048419,10765125048427) (by decide +kernel)

private def pt189 : CornerPoint qLo qHi := ⟨pw163,pw750,![pw755,pw756,pw757,pw758]⟩

private def gap54Cap : ℚ := cornerSeparatedError qHi (7/16:ℚ) (15/32:ℚ) pw731.cert.values.hi

private theorem gap54 : MomentGapBound criticalQ ((7/16:ℚ):ℝ) ((15/32:ℚ):ℝ) (gap54Cap:ℝ) :=
  momentGapBound_rational_separated pw731 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11011011110 : CornerCheck form profiles criticalQ box_11011011110 :=
  cornerCheck_leaf box_11011011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt185 pt188 pt186 pt189 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap53Cap) (ey:=gap54Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap53) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap54) hp (by decide +kernel)

private def box_11011011111 : RayRectangle := box_1101101111.half true true

private def pw759 := cornerPower qLo qHi (24062663/33554432:ℚ) (5903663340292,5903663340316) (by decide +kernel)

private def pw760 := cornerPower qLo qHi (17880377/33554432:ℚ) (3687344353678,3687344353706) (by decide +kernel)

private def pw761 := cornerPower qLo qHi (26268985/33554432:ℚ) (6784346596172,6784346596192) (by decide +kernel)

private def pw762 := cornerPower qLo qHi (34657593/33554432:ℚ) (10526072445589,10526072445596) (by decide +kernel)

private def pt190 : CornerPoint qLo qHi := ⟨pw163,pw3,![pw759,pw760,pw761,pw762]⟩

private def pw763 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def gap55Cap : ℚ := cornerSeparatedError qHi (15/32:ℚ) (1/2:ℚ) pw763.cert.values.hi

private theorem gap55 : MomentGapBound criticalQ ((15/32:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap55Cap:ℝ) :=
  momentGapBound_rational_separated pw763 (B:=(15/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11011011111 : CornerCheck form profiles criticalQ box_11011011111 :=
  cornerCheck_leaf box_11011011111 qloPos qBounds.1 qBounds.2 qOne.le
    pt188 pt187 pt189 pt190 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap53Cap) (ey:=gap55Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap53) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap55) hp (by decide +kernel)

private theorem check_1101101111 : CornerCheck form profiles criticalQ box_1101101111 :=
  cornerCheck_split box_1101101111 true check_11011011110 check_11011011111

private theorem check_110110111 : CornerCheck form profiles criticalQ box_110110111 :=
  cornerCheck_split box_110110111 false check_1101101110 check_1101101111

private theorem check_11011011 : CornerCheck form profiles criticalQ box_11011011 :=
  cornerCheck_split box_11011011 true check_110110110 check_110110111

private theorem check_1101101 : CornerCheck form profiles criticalQ box_1101101 :=
  cornerCheck_split box_1101101 false check_11011010 check_11011011

private theorem check_110110 : CornerCheck form profiles criticalQ box_110110 :=
  cornerCheck_split box_110110 true check_1101100 check_1101101

private def box_110111 : RayRectangle := box_11011.half false true

private def box_1101110 : RayRectangle := box_110111.half true false

private def box_11011100 : RayRectangle := box_1101110.half false false

private def pw764 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw765 := cornerPower qLo qHi (42938963/67108864:ℚ) (4927547965022,4927547965049) (by decide +kernel)

private def pw766 := cornerPower qLo qHi (32558509/67108864:ℚ) (3177890315974,3177890316002) (by decide +kernel)

private def pw767 := cornerPower qLo qHi (40947117/67108864:ℚ) (4570207319474,4570207319501) (by decide +kernel)

private def pw768 := cornerPower qLo qHi (82890157/67108864:ℚ) (13975830802862,13975830802896) (by decide +kernel)

private def pt191 : CornerPoint qLo qHi := ⟨pw764,pw13,![pw765,pw766,pw767,pw768]⟩

private def pw769 := cornerPower qLo qHi (23447641/33554432:ℚ) (5666298130623,5666298130647) (by decide +kernel)

private def pw770 := cornerPower qLo qHi (18495399/33554432:ℚ) (3890380631482,3890380631509) (by decide +kernel)

private def pw771 := cornerPower qLo qHi (22689703/33554432:ℚ) (5378751242686,5378751242711) (by decide +kernel)

private def pw772 := cornerPower qLo qHi (39466919/33554432:ℚ) (12933421734926,12933421734951) (by decide +kernel)

private def pt192 : CornerPoint qLo qHi := ⟨pw764,pw441,![pw769,pw770,pw771,pw772]⟩

private def gap56Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (7/8:ℚ) pw175.cert.values.hi

private theorem gap56 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap56Cap:ℝ) :=
  momentGapBound_rational_separated pw175 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11011100 : CornerCheck form profiles criticalQ box_11011100 :=
  cornerCheck_leaf box_11011100 qloPos qBounds.1 qBounds.2 qOne.le
    pt172 pt180 pt191 pt192 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap56Cap) (ey:=gap42Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap56) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel)

private def box_11011101 : RayRectangle := box_1101110.half false true

private def pw773 := cornerPower qLo qHi (49621557/67108864:ℚ) (6197212082637,6197212082660) (by decide +kernel)

private def pw774 := cornerPower qLo qHi (42653131/67108864:ℚ) (4875660555694,4875660555720) (by decide +kernel)

private def pw775 := cornerPower qLo qHi (84596171/67108864:ℚ) (14434474479444,14434474479483) (by decide +kernel)

private def pt193 : CornerPoint qLo qHi := ⟨pw0,pw441,![pw773,pw774,pw774,pw775]⟩

private def pw776 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def gap57Cap : ℚ := cornerSeparatedError qHi (7/8:ℚ) (1:ℚ) pw776.cert.values.hi

private theorem gap57 : MomentGapBound criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap57Cap:ℝ) :=
  momentGapBound_rational_separated pw776 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11011101 : CornerCheck form profiles criticalQ box_11011101 :=
  cornerCheck_leaf box_11011101 qloPos qBounds.1 qBounds.2 qOne.le
    pt191 pt192 pt174 pt193 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap57Cap) (ey:=gap42Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap57) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel)

private theorem check_1101110 : CornerCheck form profiles criticalQ box_1101110 :=
  cornerCheck_split box_1101110 false check_11011100 check_11011101

private def box_1101111 : RayRectangle := box_110111.half true true

private def box_11011110 : RayRectangle := box_1101111.half false false

private def box_110111100 : RayRectangle := box_11011110.half true false

private def box_1101111000 : RayRectangle := box_110111100.half false false

private def pw777 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw778 := cornerPower qLo qHi (91064289/134217728:ℚ) (5407473415556,5407473415581) (by decide +kernel)

private def pw779 := cornerPower qLo qHi (68319263/134217728:ℚ) (3429124566559,3429124566587) (by decide +kernel)

private def pw780 := cornerPower qLo qHi (93485087/134217728:ℚ) (5637075205681,5637075205706) (by decide +kernel)

private def pw781 := cornerPower qLo qHi (152205343/134217728:ℚ) (12205924404195,12205924404215) (by decide +kernel)

private def pt194 : CornerPoint qLo qHi := ⟨pw777,pw441,![pw778,pw779,pw780,pw781]⟩

private def pw782 := cornerPower qLo qHi (1484697/2097152:ℚ) (5784531375418,5784531375442) (by decide +kernel)

private def pw783 := cornerPower qLo qHi (1136743/2097152:ℚ) (3788360460855,3788360460882) (by decide +kernel)

private def pw784 := cornerPower qLo qHi (1529959/2097152:ℚ) (6066513959677,6066513959700) (by decide +kernel)

private def pw785 := cornerPower qLo qHi (2316391/2097152:ℚ) (11706896726492,11706896726508) (by decide +kernel)

private def pt195 : CornerPoint qLo qHi := ⟨pw777,pw718,![pw782,pw783,pw784,pw785]⟩

private def gap58Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (13/16:ℚ) pw175.cert.values.hi

private theorem gap58 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((13/16:ℚ):ℝ) (gap58Cap:ℝ) :=
  momentGapBound_rational_separated pw175 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1101111000 : CornerCheck form profiles criticalQ box_1101111000 :=
  cornerCheck_leaf box_1101111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt180 pt186 pt194 pt195 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap58Cap) (ey:=gap50Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap58) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap50) hp (by decide +kernel)

private def box_1101111001 : RayRectangle := box_110111100.half false true

private def pw786 := cornerPower qLo qHi (97746883/134217728:ℚ) (6049780578750,6049780578773) (by decide +kernel)

private def pw787 := cornerPower qLo qHi (78413885/134217728:ℚ) (4266217061678,4266217061706) (by decide +kernel)

private def pw788 := cornerPower qLo qHi (95191101/134217728:ℚ) (5800990385757,5800990385781) (by decide +kernel)

private def pw789 := cornerPower qLo qHi (153911357/134217728:ℚ) (12423475659587,12423475659608) (by decide +kernel)

private def pt196 : CornerPoint qLo qHi := ⟨pw764,pw718,![pw786,pw787,pw788,pw789]⟩

private def pw790 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def gap59Cap : ℚ := cornerSeparatedError qHi (13/16:ℚ) (7/8:ℚ) pw790.cert.values.hi

private theorem gap59 : MomentGapBound criticalQ ((13/16:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap59Cap:ℝ) :=
  momentGapBound_rational_separated pw790 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1101111001 : CornerCheck form profiles criticalQ box_1101111001 :=
  cornerCheck_leaf box_1101111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt194 pt195 pt192 pt196 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap59Cap) (ey:=gap50Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap59) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap50) hp (by decide +kernel)

private theorem check_110111100 : CornerCheck form profiles criticalQ box_110111100 :=
  cornerCheck_split box_110111100 false check_1101111000 check_1101111001

private def box_110111101 : RayRectangle := box_11011110.half true true

private def box_1101111010 : RayRectangle := box_110111101.half false false

private def box_11011110100 : RayRectangle := box_1101111010.half true false

private def pw791 := cornerPower qLo qHi (193997535/268435456:ℚ) (5976557153059,5976557153082) (by decide +kernel)

private def pw792 := cornerPower qLo qHi (149935393/268435456:ℚ) (3972888481586,3972888481614) (by decide +kernel)

private def pw793 := cornerPower qLo qHi (200267041/268435456:ℚ) (6285568894493,6285568894516) (by decide +kernel)

private def pw794 := cornerPower qLo qHi (292541729/268435456:ℚ) (11460276416304,11460276416317) (by decide +kernel)

private def pt197 : CornerPoint qLo qHi := ⟨pw777,pw750,![pw791,pw792,pw793,pw794]⟩

private theorem check_11011110100 : CornerCheck form profiles criticalQ box_11011110100 :=
  cornerCheck_leaf box_11011110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt186 pt189 pt195 pt197 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap58Cap) (ey:=gap54Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap58) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap54) hp (by decide +kernel)

private def box_11011110101 : RayRectangle := box_1101111010.half true true

private def pw795 := cornerPower qLo qHi (98976927/134217728:ℚ) (6170887538968,6170887538991) (by decide +kernel)

private def pw796 := cornerPower qLo qHi (77183841/134217728:ℚ) (4160635493494,4160635493521) (by decide +kernel)

private def pw797 := cornerPower qLo qHi (102349665/134217728:ℚ) (6507478389463,6507478389485) (by decide +kernel)

private def pw798 := cornerPower qLo qHi (144292705/134217728:ℚ) (11215599464748,11215599464760) (by decide +kernel)

private def pt198 : CornerPoint qLo qHi := ⟨pw777,pw3,![pw795,pw796,pw797,pw798]⟩

private theorem check_11011110101 : CornerCheck form profiles criticalQ box_11011110101 :=
  cornerCheck_leaf box_11011110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt189 pt190 pt197 pt198 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap58Cap) (ey:=gap55Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap58) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap55) hp (by decide +kernel)

private theorem check_1101111010 : CornerCheck form profiles criticalQ box_1101111010 :=
  cornerCheck_split box_1101111010 true check_11011110100 check_11011110101

private def box_1101111011 : RayRectangle := box_110111101.half false true

private def pw799 := cornerPower qLo qHi (50851601/67108864:ℚ) (6442452661513,6442452661535) (by decide +kernel)

private def pw800 := cornerPower qLo qHi (41423087/67108864:ℚ) (4654692940443,4654692940470) (by decide +kernel)

private def pw801 := cornerPower qLo qHi (49811695/67108864:ℚ) (6234891144106,6234891144129) (by decide +kernel)

private def pw802 := cornerPower qLo qHi (74977519/67108864:ℚ) (11921140649527,11921140649544) (by decide +kernel)

private def pt199 : CornerPoint qLo qHi := ⟨pw764,pw3,![pw799,pw800,pw801,pw802]⟩

private theorem check_1101111011 : CornerCheck form profiles criticalQ box_1101111011 :=
  cornerCheck_leaf box_1101111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt195 pt198 pt196 pt199 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap59Cap) (ey:=gap51Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap59) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap51) hp (by decide +kernel)

private theorem check_110111101 : CornerCheck form profiles criticalQ box_110111101 :=
  cornerCheck_split box_110111101 false check_1101111010 check_1101111011

private theorem check_11011110 : CornerCheck form profiles criticalQ box_11011110 :=
  cornerCheck_split box_11011110 true check_110111100 check_110111101

private def box_11011111 : RayRectangle := box_1101111.half false true

private def box_110111110 : RayRectangle := box_11011111.half true false

private def pw803 := cornerPower qLo qHi (103199433/134217728:ℚ) (6593319990801,6593319990823) (by decide +kernel)

private def pw804 := cornerPower qLo qHi (89738551/134217728:ℚ) (5283232098736,5283232098762) (by decide +kernel)

private def pw805 := cornerPower qLo qHi (165236023/134217728:ℚ) (13903173815199,13903173815232) (by decide +kernel)

private def pt200 : CornerPoint qLo qHi := ⟨pw0,pw718,![pw803,pw804,pw804,pw805]⟩

private theorem check_110111110 : CornerCheck form profiles criticalQ box_110111110 :=
  cornerCheck_leaf box_110111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt192 pt196 pt193 pt200 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap57Cap) (ey:=gap50Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap57) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap50) hp (by decide +kernel)

private def box_110111111 : RayRectangle := box_11011111.half true true

private def pw806 := cornerPower qLo qHi (13394469/16777216:ℚ) (6998412740096,6998412740116) (by decide +kernel)

private def pw807 := cornerPower qLo qHi (11771355/16777216:ℚ) (5702754432064,5702754432088) (by decide +kernel)

private def pw808 := cornerPower qLo qHi (20159963/16777216:ℚ) (13379263182517,13379263182546) (by decide +kernel)

private def pt201 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw806,pw807,pw807,pw808]⟩

private theorem check_110111111 : CornerCheck form profiles criticalQ box_110111111 :=
  cornerCheck_leaf box_110111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt196 pt199 pt200 pt201 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap57Cap) (ey:=gap51Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap57) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap51) hp (by decide +kernel)

private theorem check_11011111 : CornerCheck form profiles criticalQ box_11011111 :=
  cornerCheck_split box_11011111 true check_110111110 check_110111111

private theorem check_1101111 : CornerCheck form profiles criticalQ box_1101111 :=
  cornerCheck_split box_1101111 false check_11011110 check_11011111

private theorem check_110111 : CornerCheck form profiles criticalQ box_110111 :=
  cornerCheck_split box_110111 true check_1101110 check_1101111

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

private def pw809 := cornerPower qLo qHi (35723995/67108864:ℚ) (3681338716339,3681338716367) (by decide +kernel)

private def pw810 := cornerPower qLo qHi (6219045/67108864:ℚ) (230486068993,230486069001) (by decide +kernel)

private def pw811 := cornerPower qLo qHi (73327909/67108864:ℚ) (11508117231991,11508117232005) (by decide +kernel)

private def pw812 := cornerPower qLo qHi (31384869/67108864:ℚ) (2998250834858,2998250834885) (by decide +kernel)

private def pt202 : CornerPoint qLo qHi := ⟨pw15,pw696,![pw809,pw810,pw811,pw812]⟩

private def pw813 := cornerPower qLo qHi (19225135/33554432:ℚ) (4136456753804,4136456753832) (by decide +kernel)

private def pw814 := cornerPower qLo qHi (5940689/33554432:ℚ) (643051822506,643051822521) (by decide +kernel)

private def pw815 := cornerPower qLo qHi (35300817/33554432:ℚ) (10837383328213,10837383328221) (by decide +kernel)

private def pw816 := cornerPower qLo qHi (18523601/33554432:ℚ) (3899786976224,3899786976251) (by decide +kernel)

private def pt203 : CornerPoint qLo qHi := ⟨pw30,pw696,![pw813,pw814,pw815,pw816]⟩

private theorem check_11100000 : CornerCheck form profiles criticalQ box_11100000 :=
  cornerCheck_leaf box_11100000 qloPos qBounds.1 qBounds.2 qOne.le
    pt116 pt202 pt164 pt203 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap48Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel)

private def box_11100001 : RayRectangle := box_1110000.half true true

private def pw817 := cornerPower qLo qHi (42406589/67108864:ℚ) (4831068547829,4831068547855) (by decide +kernel)

private def pw818 := cornerPower qLo qHi (16313667/67108864:ℚ) (1062848066606,1062848066625) (by decide +kernel)

private def pw819 := cornerPower qLo qHi (75033923/67108864:ℚ) (11935357754762,11935357754779) (by decide +kernel)

private def pw820 := cornerPower qLo qHi (33090883/67108864:ℚ) (3260642147610,3260642147638) (by decide +kernel)

private def pt204 : CornerPoint qLo qHi := ⟨pw30,pw163,![pw817,pw818,pw819,pw820]⟩

private theorem check_11100001 : CornerCheck form profiles criticalQ box_11100001 :=
  cornerCheck_leaf box_11100001 qloPos qBounds.1 qBounds.2 qOne.le
    pt202 pt122 pt203 pt204 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap49Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel)

private theorem check_1110000 : CornerCheck form profiles criticalQ box_1110000 :=
  cornerCheck_split box_1110000 true check_11100000 check_11100001

private def box_1110001 : RayRectangle := box_111000.half false true

private def box_11100010 : RayRectangle := box_1110001.half true false

private def pw821 := cornerPower qLo qHi (41176545/67108864:ℚ) (4610859941727,4610859941754) (by decide +kernel)

private def pw822 := cornerPower qLo qHi (17543711/67108864:ℚ) (1192636919288,1192636919308) (by decide +kernel)

private def pw823 := cornerPower qLo qHi (67875359/67108864:ℚ) (10181632914194,10181632914198) (by decide +kernel)

private def pw824 := cornerPower qLo qHi (42709535/67108864:ℚ) (4885883579021,4885883579048) (by decide +kernel)

private def pt205 : CornerPoint qLo qHi := ⟨pw13,pw696,![pw821,pw822,pw823,pw824]⟩

private theorem check_11100010 : CornerCheck form profiles criticalQ box_11100010 :=
  cornerCheck_leaf box_11100010 qloPos qBounds.1 qBounds.2 qOne.le
    pt164 pt203 pt166 pt205 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap48Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel)

private def box_11100011 : RayRectangle := box_1110001.half true true

private def pw825 := cornerPower qLo qHi (705201/1048576:ℚ) (5332508734126,5332508734152) (by decide +kernel)

private def pw826 := cornerPower qLo qHi (343375/1048576:ℚ) (1704357374466,1704357374490) (by decide +kernel)

private def pw827 := cornerPower qLo qHi (1129807/1048576:ℚ) (11255367410307,11255367410319) (by decide +kernel)

private def pw828 := cornerPower qLo qHi (605519/1048576:ℚ) (4188230772213,4188230772241) (by decide +kernel)

private def pt206 : CornerPoint qLo qHi := ⟨pw13,pw163,![pw825,pw826,pw827,pw828]⟩

private theorem check_11100011 : CornerCheck form profiles criticalQ box_11100011 :=
  cornerCheck_leaf box_11100011 qloPos qBounds.1 qBounds.2 qOne.le
    pt203 pt204 pt205 pt206 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap49Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel)

private theorem check_1110001 : CornerCheck form profiles criticalQ box_1110001 :=
  cornerCheck_split box_1110001 true check_11100010 check_11100011

private theorem check_111000 : CornerCheck form profiles criticalQ box_111000 :=
  cornerCheck_split box_111000 false check_1110000 check_1110001

private def box_111001 : RayRectangle := box_11100.half true true

private def box_1110010 : RayRectangle := box_111001.half false false

private def pw829 := cornerPower qLo qHi (50319227/67108864:ℚ) (6335879308515,6335879308537) (by decide +kernel)

private def pw830 := cornerPower qLo qHi (25178245/67108864:ℚ) (2114439146303,2114439146328) (by decide +kernel)

private def pw831 := cornerPower qLo qHi (83898501/67108864:ℚ) (14246252959156,14246252959193) (by decide +kernel)

private def pt207 : CornerPoint qLo qHi := ⟨pw30,pw0,![pw829,pw830,pw831,pw830]⟩

private theorem check_1110010 : CornerCheck form profiles criticalQ box_1110010 :=
  cornerCheck_leaf box_1110010 qloPos qBounds.1 qBounds.2 qOne.le
    pt122 pt123 pt204 pt207 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private def box_1110011 : RayRectangle := box_111001.half false true

private def box_11100110 : RayRectangle := box_1110011.half true false

private def pw832 := cornerPower qLo qHi (11590727/16777216:ℚ) (5564682760945,5564682760970) (by decide +kernel)

private def pw833 := cornerPower qLo qHi (5186489/16777216:ℚ) (1555652243789,1555652243811) (by decide +kernel)

private def pw834 := cornerPower qLo qHi (19866553/16777216:ℚ) (13071950869965,13071950869991) (by decide +kernel)

private def pw835 := cornerPower qLo qHi (7283641/16777216:ℚ) (2664740831913,2664740831940) (by decide +kernel)

private def pt208 : CornerPoint qLo qHi := ⟨pw30,pw764,![pw832,pw833,pw834,pw835]⟩

private def pw836 := cornerPower qLo qHi (49089183/67108864:ℚ) (6092162379006,6092162379029) (by decide +kernel)

private def pw837 := cornerPower qLo qHi (26408289/67108864:ℚ) (2280485871298,2280485871323) (by decide +kernel)

private def pw838 := cornerPower qLo qHi (76739937/67108864:ℚ) (12368318900473,12368318900494) (by decide +kernel)

private def pw839 := cornerPower qLo qHi (34796897/67108864:ℚ) (3531069742167,3531069742195) (by decide +kernel)

private def pt209 : CornerPoint qLo qHi := ⟨pw13,pw764,![pw836,pw837,pw838,pw839]⟩

private theorem check_11100110 : CornerCheck form profiles criticalQ box_11100110 :=
  cornerCheck_leaf box_11100110 qloPos qBounds.1 qBounds.2 qOne.le
    pt204 pt208 pt206 pt209 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap56Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap56) hp (by decide +kernel)

private def box_11100111 : RayRectangle := box_1110011.half true true

private def pw840 := cornerPower qLo qHi (26522751/33554432:ℚ) (6888516167956,6888516167976) (by decide +kernel)

private def pw841 := cornerPower qLo qHi (15420289/33554432:ℚ) (2916256481558,2916256481585) (by decide +kernel)

private def pw842 := cornerPower qLo qHi (40586113/33554432:ℚ) (13519530122258,13519530122289) (by decide +kernel)

private def pt210 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw840,pw841,pw842,pw841]⟩

private theorem check_11100111 : CornerCheck form profiles criticalQ box_11100111 :=
  cornerCheck_leaf box_11100111 qloPos qBounds.1 qBounds.2 qOne.le
    pt208 pt207 pt209 pt210 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap57Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap57) hp (by decide +kernel)

private theorem check_1110011 : CornerCheck form profiles criticalQ box_1110011 :=
  cornerCheck_split box_1110011 true check_11100110 check_11100111

private theorem check_111001 : CornerCheck form profiles criticalQ box_111001 :=
  cornerCheck_split box_111001 false check_1110010 check_1110011

private theorem check_11100 : CornerCheck form profiles criticalQ box_11100 :=
  cornerCheck_split box_11100 true check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half false true

private def box_111010 : RayRectangle := box_11101.half true false

private def box_1110100 : RayRectangle := box_111010.half false false

private def box_11101000 : RayRectangle := box_1110100.half true false

private def pw843 := cornerPower qLo qHi (10975705/16777216:ℚ) (5104007106563,5104007106589) (by decide +kernel)

private def pw844 := cornerPower qLo qHi (5801511/16777216:ℚ) (1858013794690,1858013794714) (by decide +kernel)

private def pw845 := cornerPower qLo qHi (16287271/16777216:ℚ) (9541112987518,9541112987524) (by decide +kernel)

private def pw846 := cornerPower qLo qHi (12092967/16777216:ℚ) (5951670674073,5951670674097) (by decide +kernel)

private def pt211 : CornerPoint qLo qHi := ⟨pw441,pw696,![pw843,pw844,pw845,pw846]⟩

private theorem check_11101000 : CornerCheck form profiles criticalQ box_11101000 :=
  cornerCheck_leaf box_11101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt166 pt205 pt167 pt211 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap42Cap) (ey:=gap48Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel)

private def box_11101001 : RayRectangle := box_1110100.half true true

private def pw847 := cornerPower qLo qHi (47859139/67108864:ℚ) (5851991962211,5851991962236) (by decide +kernel)

private def pw848 := cornerPower qLo qHi (27638333/67108864:ℚ) (2451120151536,2451120151562) (by decide +kernel)

private def pw849 := cornerPower qLo qHi (69581373/67108864:ℚ) (10590212756613,10590212756620) (by decide +kernel)

private def pw850 := cornerPower qLo qHi (44415549/67108864:ℚ) (5198806222373,5198806222399) (by decide +kernel)

private def pt212 : CornerPoint qLo qHi := ⟨pw441,pw163,![pw847,pw848,pw849,pw850]⟩

private theorem check_11101001 : CornerCheck form profiles criticalQ box_11101001 :=
  cornerCheck_leaf box_11101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt205 pt206 pt211 pt212 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap42Cap) (ey:=gap49Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel)

private theorem check_1110100 : CornerCheck form profiles criticalQ box_1110100 :=
  cornerCheck_split box_1110100 true check_11101000 check_11101001

private def box_1110101 : RayRectangle := box_111010.half false true

private def box_11101010 : RayRectangle := box_1110101.half true false

private def pw851 := cornerPower qLo qHi (46629095/67108864:ℚ) (5615405614008,5615405614033) (by decide +kernel)

private def pw852 := cornerPower qLo qHi (28868377/67108864:ℚ) (2626256077797,2626256077824) (by decide +kernel)

private def pw853 := cornerPower qLo qHi (62422809/67108864:ℚ) (8916085007319,8916085007329) (by decide +kernel)

private def pw854 := cornerPower qLo qHi (54034201/67108864:ℚ) (7093120717151,7093120717170) (by decide +kernel)

private def pt213 : CornerPoint qLo qHi := ⟨pw3,pw696,![pw851,pw852,pw853,pw854]⟩

private theorem check_11101010 : CornerCheck form profiles criticalQ box_11101010 :=
  cornerCheck_leaf box_11101010 qloPos qBounds.1 qBounds.2 qOne.le
    pt167 pt211 pt170 pt213 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap45Cap) (ey:=gap48Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel)

private def box_11101011 : RayRectangle := box_1110101.half true true

private def pw855 := cornerPower qLo qHi (25292707/33554432:ℚ) (6389083972660,6389083972683) (by decide +kernel)

private def pw856 := cornerPower qLo qHi (16650333/33554432:ℚ) (3293465874565,3293465874593) (by decide +kernel)

private def pw857 := cornerPower qLo qHi (33427549/33554432:ℚ) (9940132421141,9940132421144) (by decide +kernel)

private def pw858 := cornerPower qLo qHi (25038941/33554432:ℚ) (6287782067865,6287782067887) (by decide +kernel)

private def pt214 : CornerPoint qLo qHi := ⟨pw3,pw163,![pw855,pw856,pw857,pw858]⟩

private theorem check_11101011 : CornerCheck form profiles criticalQ box_11101011 :=
  cornerCheck_leaf box_11101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt211 pt212 pt213 pt214 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap45Cap) (ey:=gap49Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel)

private theorem check_1110101 : CornerCheck form profiles criticalQ box_1110101 :=
  cornerCheck_split box_1110101 true check_11101010 check_11101011

private theorem check_111010 : CornerCheck form profiles criticalQ box_111010 :=
  cornerCheck_split box_111010 false check_1110100 check_1110101

private def box_111011 : RayRectangle := box_11101.half true true

private def box_1110110 : RayRectangle := box_111011.half false false

private def box_11101100 : RayRectangle := box_1110110.half true false

private def box_111011000 : RayRectangle := box_11101100.half false false

private def pw859 := cornerPower qLo qHi (92992003/134217728:ℚ) (5590022954383,5590022954408) (by decide +kernel)

private def pw860 := cornerPower qLo qHi (49614333/134217728:ℚ) (2065260729145,2065260729170) (by decide +kernel)

private def pw861 := cornerPower qLo qHi (141889021/134217728:ℚ) (10920921012139,10920921012149) (by decide +kernel)

private def pw862 := cornerPower qLo qHi (83168765/134217728:ℚ) (4683452609249,4683452609276) (by decide +kernel)

private def pt215 : CornerPoint qLo qHi := ⟨pw450,pw163,![pw859,pw860,pw861,pw862]⟩

private def pw863 := cornerPower qLo qHi (100904641/134217728:ℚ) (6362461115089,6362461115112) (by decide +kernel)

private def pw864 := cornerPower qLo qHi (58478911/134217728:ℚ) (2679962511882,2679962511909) (by decide +kernel)

private def pw865 := cornerPower qLo qHi (150753599/134217728:ℚ) (12021917145995,12021917146013) (by decide +kernel)

private def pw866 := cornerPower qLo qHi (75256127/134217728:ℚ) (3997142324252,3997142324279) (by decide +kernel)

private def pt216 : CornerPoint qLo qHi := ⟨pw450,pw764,![pw863,pw864,pw865,pw866]⟩

private theorem check_111011000 : CornerCheck form profiles criticalQ box_111011000 :=
  cornerCheck_leaf box_111011000 qloPos qBounds.1 qBounds.2 qOne.le
    pt206 pt209 pt215 pt216 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap43Cap) (ey:=gap56Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap56) hp (by decide +kernel)

private def box_111011001 : RayRectangle := box_11101100.half false true

private def pw867 := cornerPower qLo qHi (25907729/33554432:ℚ) (6637066155484,6637066155505) (by decide +kernel)

private def pw868 := cornerPower qLo qHi (16035311/33554432:ℚ) (3102745152381,3102745152408) (by decide +kernel)

private def pw869 := cornerPower qLo qHi (37006831/33554432:ℚ) (11679160677825,11679160677840) (by decide +kernel)

private def pw870 := cornerPower qLo qHi (20229615/33554432:ℚ) (4484200642760,4484200642787) (by decide +kernel)

private def pt217 : CornerPoint qLo qHi := ⟨pw441,pw764,![pw867,pw868,pw869,pw870]⟩

private theorem check_111011001 : CornerCheck form profiles criticalQ box_111011001 :=
  cornerCheck_leaf box_111011001 qloPos qBounds.1 qBounds.2 qOne.le
    pt215 pt216 pt212 pt217 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap44Cap) (ey:=gap56Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap56) hp (by decide +kernel)

private theorem check_11101100 : CornerCheck form profiles criticalQ box_11101100 :=
  cornerCheck_split box_11101100 false check_111011000 check_111011001

private def box_11101101 : RayRectangle := box_1110110.half true true

private def box_111011010 : RayRectangle := box_11101101.half false false

private def pw871 := cornerPower qLo qHi (108817279/134217728:ℚ) (7171183962140,7171183962159) (by decide +kernel)

private def pw872 := cornerPower qLo qHi (67343489/134217728:ℚ) (3351823285590,3351823285618) (by decide +kernel)

private def pw873 := cornerPower qLo qHi (159618177/134217728:ℚ) (13161458901784,13161458901812) (by decide +kernel)

private def pt218 : CornerPoint qLo qHi := ⟨pw450,pw0,![pw871,pw872,pw873,pw872]⟩

private theorem check_111011010 : CornerCheck form profiles criticalQ box_111011010 :=
  cornerCheck_leaf box_111011010 qloPos qBounds.1 qBounds.2 qOne.le
    pt209 pt210 pt216 pt218 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap43Cap) (ey:=gap57Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap57) hp (by decide +kernel)

private def box_111011011 : RayRectangle := box_11101101.half false true

private def pw874 := cornerPower qLo qHi (55771777/67108864:ℚ) (7458025202558,7458025202576) (by decide +kernel)

private def pw875 := cornerPower qLo qHi (36502911/67108864:ℚ) (3809367587686,3809367587714) (by decide +kernel)

private def pw876 := cornerPower qLo qHi (78445951/67108864:ℚ) (12806947532799,12806947532823) (by decide +kernel)

private def pt219 : CornerPoint qLo qHi := ⟨pw441,pw0,![pw874,pw875,pw876,pw875]⟩

private theorem check_111011011 : CornerCheck form profiles criticalQ box_111011011 :=
  cornerCheck_leaf box_111011011 qloPos qBounds.1 qBounds.2 qOne.le
    pt216 pt218 pt217 pt219 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap44Cap) (ey:=gap57Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap57) hp (by decide +kernel)

private theorem check_11101101 : CornerCheck form profiles criticalQ box_11101101 :=
  cornerCheck_split box_11101101 false check_111011010 check_111011011

private theorem check_1110110 : CornerCheck form profiles criticalQ box_1110110 :=
  cornerCheck_split box_1110110 true check_11101100 check_11101101

private def box_1110111 : RayRectangle := box_111011.half false true

private def box_11101110 : RayRectangle := box_1110111.half true false

private def box_111011100 : RayRectangle := box_11101110.half false false

private def box_1110111000 : RayRectangle := box_111011100.half true false

private def pw877 := cornerPower qLo qHi (99674597/134217728:ℚ) (6239971348260,6239971348283) (by decide +kernel)

private def pw878 := cornerPower qLo qHi (59708955/134217728:ℚ) (2769855335878,2769855335905) (by decide +kernel)

private def pw879 := cornerPower qLo qHi (143595035/134217728:ℚ) (11129770842657,11129770842668) (by decide +kernel)

private def pw880 := cornerPower qLo qHi (84874779/134217728:ℚ) (4836631160955,4836631160982) (by decide +kernel)

private def pt220 : CornerPoint qLo qHi := ⟨pw441,pw777,![pw877,pw878,pw879,pw880]⟩

private def pw881 := cornerPower qLo qHi (98444553/134217728:ℚ) (6118362640787,6118362640810) (by decide +kernel)

private def pw882 := cornerPower qLo qHi (60938999/134217728:ℚ) (2860838031835,2860838031862) (by decide +kernel)

private def pw883 := cornerPower qLo qHi (136436471/134217728:ℚ) (10263272868189,10263272868194) (by decide +kernel)

private def pw884 := cornerPower qLo qHi (94493431/134217728:ℚ) (5733748185246,5733748185270) (by decide +kernel)

private def pt221 : CornerPoint qLo qHi := ⟨pw718,pw163,![pw881,pw882,pw883,pw884]⟩

private def pw885 := cornerPower qLo qHi (12800109/16777216:ℚ) (6512639440765,6512639440787) (by decide +kernel)

private def pw886 := cornerPower qLo qHi (8171411/16777216:ℚ) (3197580689976,3197580690003) (by decide +kernel)

private def pw887 := cornerPower qLo qHi (17608595/16777216:ℚ) (10796719892607,10796719892616) (by decide +kernel)

private def pw888 := cornerPower qLo qHi (11317139/16777216:ℚ) (5357941493694,5357941493720) (by decide +kernel)

private def pt222 : CornerPoint qLo qHi := ⟨pw718,pw777,![pw885,pw886,pw887,pw888]⟩

private theorem check_1110111000 : CornerCheck form profiles criticalQ box_1110111000 :=
  cornerCheck_leaf box_1110111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt212 pt220 pt221 pt222 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap50Cap) (ey:=gap58Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap50) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap58) hp (by decide +kernel)

private def box_1110111001 : RayRectangle := box_111011100.half true true

private def pw889 := cornerPower qLo qHi (106357191/134217728:ℚ) (6915930106496,6915930106516) (by decide +kernel)

private def pw890 := cornerPower qLo qHi (69803577/134217728:ℚ) (3547954997585,3547954997612) (by decide +kernel)

private def pw891 := cornerPower qLo qHi (145301049/134217728:ℚ) (11340077213706,11340077213718) (by decide +kernel)

private def pw892 := cornerPower qLo qHi (86580793/134217728:ℚ) (4991621496763,4991621496789) (by decide +kernel)

private def pt223 : CornerPoint qLo qHi := ⟨pw718,pw764,![pw889,pw890,pw891,pw892]⟩

private theorem check_1110111001 : CornerCheck form profiles criticalQ box_1110111001 :=
  cornerCheck_leaf box_1110111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt220 pt217 pt222 pt223 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap50Cap) (ey:=gap59Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap50) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap59) hp (by decide +kernel)

private theorem check_111011100 : CornerCheck form profiles criticalQ box_111011100 :=
  cornerCheck_split box_111011100 true check_1110111000 check_1110111001

private def box_111011101 : RayRectangle := box_11101110.half false true

private def box_1110111010 : RayRectangle := box_111011101.half true false

private def pw893 := cornerPower qLo qHi (105127147/134217728:ℚ) (6789587605849,6789587605870) (by decide +kernel)

private def pw894 := cornerPower qLo qHi (71033621/134217728:ℚ) (3647556813266,3647556813294) (by decide +kernel)

private def pw895 := cornerPower qLo qHi (138142485/134217728:ℚ) (10467418299198,10467418299204) (by decide +kernel)

private def pw896 := cornerPower qLo qHi (96199445/134217728:ℚ) (5898685985035,5898685985059) (by decide +kernel)

private def pt224 : CornerPoint qLo qHi := ⟨pw3,pw777,![pw893,pw894,pw895,pw896]⟩

private theorem check_1110111010 : CornerCheck form profiles criticalQ box_1110111010 :=
  cornerCheck_leaf box_1110111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt221 pt222 pt214 pt224 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap51Cap) (ey:=gap58Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap51) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap58) hp (by decide +kernel)

private def box_1110111011 : RayRectangle := box_111011101.half true true

private def pw897 := cornerPower qLo qHi (54541733/67108864:ℚ) (7199007307089,7199007307108) (by decide +kernel)

private def pw898 := cornerPower qLo qHi (37732955/67108864:ℚ) (4014816974909,4014816974937) (by decide +kernel)

private def pw899 := cornerPower qLo qHi (71287387/67108864:ℚ) (11004695203409,11004695203419) (by decide +kernel)

private def pw900 := cornerPower qLo qHi (46121563/67108864:ℚ) (5518840626349,5518840626374) (by decide +kernel)

private def pt225 : CornerPoint qLo qHi := ⟨pw3,pw764,![pw897,pw898,pw899,pw900]⟩

private theorem check_1110111011 : CornerCheck form profiles criticalQ box_1110111011 :=
  cornerCheck_leaf box_1110111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt222 pt223 pt224 pt225 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap51Cap) (ey:=gap59Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap51) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap59) hp (by decide +kernel)

private theorem check_111011101 : CornerCheck form profiles criticalQ box_111011101 :=
  cornerCheck_split box_111011101 true check_1110111010 check_1110111011

private theorem check_11101110 : CornerCheck form profiles criticalQ box_11101110 :=
  cornerCheck_split box_11101110 false check_111011100 check_111011101

private def box_11101111 : RayRectangle := box_1110111.half true true

private def box_111011110 : RayRectangle := box_11101111.half false false

private def box_1110111100 : RayRectangle := box_111011110.half true false

private def pw901 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw902 := cornerPower qLo qHi (107587235/134217728:ℚ) (7043130253077,7043130253096) (by decide +kernel)

private def pw903 := cornerPower qLo qHi (68573533/134217728:ℚ) (3449374633187,3449374633215) (by decide +kernel)

private def pw904 := cornerPower qLo qHi (152459613/134217728:ℚ) (12238258966951,12238258966970) (by decide +kernel)

private def pw905 := cornerPower qLo qHi (76962141/134217728:ℚ) (4141709755982,4141709756010) (by decide +kernel)

private def pt226 : CornerPoint qLo qHi := ⟨pw441,pw901,![pw902,pw903,pw904,pw905]⟩

private def pw906 := cornerPower qLo qHi (55156755/67108864:ℚ) (7328093883352,7328093883371) (by decide +kernel)

private def pw907 := cornerPower qLo qHi (37117933/67108864:ℚ) (3911594440580,3911594440608) (by decide +kernel)

private def pw908 := cornerPower qLo qHi (74866669/67108864:ℚ) (11893218197077,11893218197094) (by decide +kernel)

private def pw909 := cornerPower qLo qHi (41312237/67108864:ℚ) (4634965847689,4634965847716) (by decide +kernel)

private def pt227 : CornerPoint qLo qHi := ⟨pw718,pw901,![pw906,pw907,pw908,pw909]⟩

private def gap60Cap : ℚ := cornerSeparatedError qHi (7/8:ℚ) (15/16:ℚ) pw776.cert.values.hi

private theorem gap60 : MomentGapBound criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap60Cap:ℝ) :=
  momentGapBound_rational_separated pw776 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1110111100 : CornerCheck form profiles criticalQ box_1110111100 :=
  cornerCheck_leaf box_1110111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt217 pt226 pt223 pt227 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap50Cap) (ey:=gap60Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap50) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap60) hp (by decide +kernel)

private def box_1110111101 : RayRectangle := box_111011110.half true true

private def pw910 := cornerPower qLo qHi (114269829/134217728:ℚ) (7748997240710,7748997240727) (by decide +kernel)

private def pw911 := cornerPower qLo qHi (78668155/134217728:ℚ) (4288164083975,4288164084003) (by decide +kernel)

private def pw912 := cornerPower qLo qHi (154165627/134217728:ℚ) (12456021561490,12456021561511) (by decide +kernel)

private def pt228 : CornerPoint qLo qHi := ⟨pw718,pw0,![pw910,pw911,pw912,pw911]⟩

private def pw913 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def gap61Cap : ℚ := cornerSeparatedError qHi (15/16:ℚ) (1:ℚ) pw913.cert.values.hi

private theorem gap61 : MomentGapBound criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap61Cap:ℝ) :=
  momentGapBound_rational_separated pw913 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1110111101 : CornerCheck form profiles criticalQ box_1110111101 :=
  cornerCheck_leaf box_1110111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt226 pt219 pt227 pt228 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap50Cap) (ey:=gap61Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap50) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap61) hp (by decide +kernel)

private theorem check_111011110 : CornerCheck form profiles criticalQ box_111011110 :=
  cornerCheck_split box_111011110 true check_1110111100 check_1110111101

private def box_111011111 : RayRectangle := box_11101111.half false true

private def box_1110111110 : RayRectangle := box_111011111.half true false

private def pw914 := cornerPower qLo qHi (113039785/134217728:ℚ) (7617207368815,7617207368832) (by decide +kernel)

private def pw915 := cornerPower qLo qHi (79898199/134217728:ℚ) (4394919373094,4394919373121) (by decide +kernel)

private def pw916 := cornerPower qLo qHi (147007063/134217728:ℚ) (11551833002726,11551833002741) (by decide +kernel)

private def pw917 := cornerPower qLo qHi (88286807/134217728:ℚ) (5148408712181,5148408712207) (by decide +kernel)

private def pt229 : CornerPoint qLo qHi := ⟨pw3,pw901,![pw914,pw915,pw916,pw917]⟩

private theorem check_1110111110 : CornerCheck form profiles criticalQ box_1110111110 :=
  cornerCheck_leaf box_1110111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt223 pt227 pt225 pt229 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap51Cap) (ey:=gap60Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap51) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap60) hp (by decide +kernel)

private def box_1110111111 : RayRectangle := box_111011111.half true true

private def pw918 := cornerPower qLo qHi (14624513/16777216:ℚ) (8044058878481,8044058878496) (by decide +kernel)

private def pw919 := cornerPower qLo qHi (10541311/16777216:ℚ) (4787563157725,4787563157751) (by decide +kernel)

private def pw920 := cornerPower qLo qHi (18929919/16777216:ℚ) (12108707170118,12108707170137) (by decide +kernel)

private def pt230 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw918,pw919,pw920,pw919]⟩

private theorem check_1110111111 : CornerCheck form profiles criticalQ box_1110111111 :=
  cornerCheck_leaf box_1110111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt227 pt228 pt229 pt230 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap51Cap) (ey:=gap61Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap51) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap61) hp (by decide +kernel)

private theorem check_111011111 : CornerCheck form profiles criticalQ box_111011111 :=
  cornerCheck_split box_111011111 true check_1110111110 check_1110111111

private theorem check_11101111 : CornerCheck form profiles criticalQ box_11101111 :=
  cornerCheck_split box_11101111 false check_111011110 check_111011111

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

private def box_1111000 : RayRectangle := box_111100.half false false

private def box_11110000 : RayRectangle := box_1111000.half true false

private def box_111100000 : RayRectangle := box_11110000.half false false

private def pw921 := cornerPower qLo qHi (9/16:ℚ) (4017478628693,4017478628721) (by decide +kernel)

private def pw922 := cornerPower qLo qHi (88071827/134217728:ℚ) (5128553033395,5128553033421) (by decide +kernel)

private def pw923 := cornerPower qLo qHi (54534509/134217728:ℚ) (2399165367125,2399165367151) (by decide +kernel)

private def pw924 := cornerPower qLo qHi (113254765/134217728:ℚ) (7640180645802,7640180645819) (by decide +kernel)

private def pw925 := cornerPower qLo qHi (121643373/134217728:ℚ) (8556342040339,8556342040351) (by decide +kernel)

private def pt231 : CornerPoint qLo qHi := ⟨pw921,pw3,![pw922,pw923,pw924,pw925]⟩

private def pw926 := cornerPower qLo qHi (95984465/134217728:ℚ) (5877806695451,5877806695475) (by decide +kernel)

private def pw927 := cornerPower qLo qHi (63399087/134217728:ℚ) (3046036555365,3046036555392) (by decide +kernel)

private def pw928 := cornerPower qLo qHi (122119343/134217728:ℚ) (8609466524008,8609466524020) (by decide +kernel)

private def pw929 := cornerPower qLo qHi (113730735/134217728:ℚ) (7691134719573,7691134719590) (by decide +kernel)

private def pt232 : CornerPoint qLo qHi := ⟨pw921,pw696,![pw926,pw927,pw928,pw929]⟩

private def gap62Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (9/16:ℚ) pw14.cert.values.hi

private theorem gap62 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((9/16:ℚ):ℝ) (gap62Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111100000 : CornerCheck form profiles criticalQ box_111100000 :=
  cornerCheck_leaf box_111100000 qloPos qBounds.1 qBounds.2 qOne.le
    pt170 pt213 pt231 pt232 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap62Cap) (ey:=gap48Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap62) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel)

private def box_111100001 : RayRectangle := box_11110000.half false true

private def pw930 := cornerPower qLo qHi (24677685/33554432:ℚ) (6144604376259,6144604376282) (by decide +kernel)

private def pw931 := cornerPower qLo qHi (17265355/33554432:ℚ) (3488353032130,3488353032158) (by decide +kernel)

private def pw932 := cornerPower qLo qHi (29848267/33554432:ℚ) (8306826402331,8306826402344) (by decide +kernel)

private def pt233 : CornerPoint qLo qHi := ⟨pw696,pw696,![pw930,pw931,pw932,pw932]⟩

private def pw933 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def gap63Cap : ℚ := cornerSeparatedError qHi (9/16:ℚ) (5/8:ℚ) pw933.cert.values.hi

private theorem gap63 : MomentGapBound criticalQ ((9/16:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap63Cap:ℝ) :=
  momentGapBound_rational_separated pw933 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111100001 : CornerCheck form profiles criticalQ box_111100001 :=
  cornerCheck_leaf box_111100001 qloPos qBounds.1 qBounds.2 qOne.le
    pt231 pt232 pt183 pt233 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap63Cap) (ey:=gap48Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap63) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel)

private theorem check_11110000 : CornerCheck form profiles criticalQ box_11110000 :=
  cornerCheck_split box_11110000 false check_111100000 check_111100001

private def box_11110001 : RayRectangle := box_1111000.half true true

private def pw934 := cornerPower qLo qHi (53311689/67108864:ℚ) (6943384209106,6943384209126) (by decide +kernel)

private def pw935 := cornerPower qLo qHi (38962999/67108864:ℚ) (4224222168462,4224222168490) (by decide +kernel)

private def pw936 := cornerPower qLo qHi (64128823/67108864:ℚ) (9305378649923,9305378649930) (by decide +kernel)

private def pw937 := cornerPower qLo qHi (55740215/67108864:ℚ) (7451336821999,7451336822017) (by decide +kernel)

private def pt234 : CornerPoint qLo qHi := ⟨pw696,pw163,![pw934,pw935,pw936,pw937]⟩

private theorem check_11110001 : CornerCheck form profiles criticalQ box_11110001 :=
  cornerCheck_leaf box_11110001 qloPos qBounds.1 qBounds.2 qOne.le
    pt213 pt214 pt233 pt234 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap48Cap) (ey:=gap49Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap48) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel)

private theorem check_1111000 : CornerCheck form profiles criticalQ box_1111000 :=
  cornerCheck_split box_1111000 true check_11110000 check_11110001

private def box_1111001 : RayRectangle := box_111100.half false true

private def box_11110010 : RayRectangle := box_1111001.half true false

private def box_111100100 : RayRectangle := box_11110010.half true false

private def box_1111001000 : RayRectangle := box_111100100.half false false

private def pw938 := cornerPower qLo qHi (94754421/134217728:ℚ) (5758868808905,5758868808929) (by decide +kernel)

private def pw939 := cornerPower qLo qHi (64629131/134217728:ℚ) (3140234775425,3140234775453) (by decide +kernel)

private def pw940 := cornerPower qLo qHi (114960779/134217728:ℚ) (7823392675632,7823392675648) (by decide +kernel)

private def pw941 := cornerPower qLo qHi (123349387/134217728:ℚ) (8747316661825,8747316661836) (by decide +kernel)

private def pt235 : CornerPoint qLo qHi := ⟨pw696,pw921,![pw938,pw939,pw940,pw941]⟩

private def pw942 := cornerPower qLo qHi (12185087/16777216:ℚ) (6023689240301,6023689240324) (by decide +kernel)

private def pw943 := cornerPower qLo qHi (8786433/16777216:ℚ) (3587339441635,3587339441662) (by decide +kernel)

private def pw944 := cornerPower qLo qHi (14029313/16777216:ℚ) (7531380322982,7531380323000) (by decide +kernel)

private def pw945 := cornerPower qLo qHi (16126465/16777216:ℚ) (9392240547369,9392240547376) (by decide +kernel)

private def pt236 : CornerPoint qLo qHi := ⟨pw732,pw921,![pw942,pw943,pw944,pw945]⟩

private theorem check_1111001000 : CornerCheck form profiles criticalQ box_1111001000 :=
  cornerCheck_leaf box_1111001000 qloPos qBounds.1 qBounds.2 qOne.le
    pt183 pt235 pt187 pt236 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap52Cap) (ey:=gap62Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap52) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap62) hp (by decide +kernel)

private def box_1111001001 : RayRectangle := box_111100100.half false true

private def box_11110010010 : RayRectangle := box_1111001001.half true false

private def pw946 := cornerPower qLo qHi (17/32:ℚ) (3669518874201,3669518874229) (by decide +kernel)

private def pw947 := cornerPower qLo qHi (191005073/268435456:ℚ) (5831100201360,5831100201384) (by decide +kernel)

private def pw948 := cornerPower qLo qHi (136150639/268435456:ℚ) (3409738293924,3409738293952) (by decide +kernel)

private def pw949 := cornerPower qLo qHi (220036719/268435456:ℚ) (7297042230713,7297042230732) (by decide +kernel)

private def pw950 := cornerPower qLo qHi (261979759/268435456:ℚ) (9621517056043,9621517056049) (by decide +kernel)

private def pt237 : CornerPoint qLo qHi := ⟨pw732,pw946,![pw947,pw948,pw949,pw950]⟩

private def pw951 := cornerPower qLo qHi (196457623/268435456:ℚ) (6097124442873,6097124442897) (by decide +kernel)

private def pw952 := cornerPower qLo qHi (147475305/268435456:ℚ) (3870068410760,3870068410788) (by decide +kernel)

private def pw953 := cornerPower qLo qHi (214584169/268435456:ℚ) (7012530441902,7012530441922) (by decide +kernel)

private def pw954 := cornerPower qLo qHi (273304425/268435456:ℚ) (10289006960202,10289006960207) (by decide +kernel)

private def pt238 : CornerPoint qLo qHi := ⟨pw163,pw946,![pw951,pw952,pw953,pw954]⟩

private def gap64Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (17/32:ℚ) pw14.cert.values.hi

private theorem gap64 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((17/32:ℚ):ℝ) (gap64Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11110010010 : CornerCheck form profiles criticalQ box_11110010010 :=
  cornerCheck_leaf box_11110010010 qloPos qBounds.1 qBounds.2 qOne.le
    pt187 pt237 pt190 pt238 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap53Cap) (ey:=gap64Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap53) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap64) hp (by decide +kernel)

private def box_11110010011 : RayRectangle := box_1111001001.half true true

private def pw955 := cornerPower qLo qHi (100206971/134217728:ℚ) (6292878130900,6292878130923) (by decide +kernel)

private def pw956 := cornerPower qLo qHi (75953797/134217728:ℚ) (4056033642222,4056033642250) (by decide +kernel)

private def pw957 := cornerPower qLo qHi (109508229/134217728:ℚ) (7243488192927,7243488192945) (by decide +kernel)

private def pw958 := cornerPower qLo qHi (134674053/134217728:ℚ) (10053940481331,10053940481334) (by decide +kernel)

private def pt239 : CornerPoint qLo qHi := ⟨pw163,pw921,![pw955,pw956,pw957,pw958]⟩

private def pw959 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def gap65Cap : ℚ := cornerSeparatedError qHi (17/32:ℚ) (9/16:ℚ) pw959.cert.values.hi

private theorem gap65 : MomentGapBound criticalQ ((17/32:ℚ):ℝ) ((9/16:ℚ):ℝ) (gap65Cap:ℝ) :=
  momentGapBound_rational_separated pw959 (B:=(17/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11110010011 : CornerCheck form profiles criticalQ box_11110010011 :=
  cornerCheck_leaf box_11110010011 qloPos qBounds.1 qBounds.2 qOne.le
    pt237 pt236 pt238 pt239 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap53Cap) (ey:=gap65Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap53) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap65) hp (by decide +kernel)

private theorem check_1111001001 : CornerCheck form profiles criticalQ box_1111001001 :=
  cornerCheck_split box_1111001001 true check_11110010010 check_11110010011

private theorem check_111100100 : CornerCheck form profiles criticalQ box_111100100 :=
  cornerCheck_split box_111100100 false check_1111001000 check_1111001001

private def box_111100101 : RayRectangle := box_11110010.half true true

private def box_1111001010 : RayRectangle := box_111100101.half false false

private def pw960 := cornerPower qLo qHi (101437015/134217728:ℚ) (6415747836367,6415747836389) (by decide +kernel)

private def pw961 := cornerPower qLo qHi (74723753/134217728:ℚ) (3952418062388,3952418062416) (by decide +kernel)

private def pw962 := cornerPower qLo qHi (116666793/134217728:ℚ) (8008202101540,8008202101555) (by decide +kernel)

private def pw963 := cornerPower qLo qHi (125055401/134217728:ℚ) (8939842659506,8939842659516) (by decide +kernel)

private def pt240 : CornerPoint qLo qHi := ⟨pw732,pw696,![pw960,pw961,pw962,pw963]⟩

private theorem check_1111001010 : CornerCheck form profiles criticalQ box_1111001010 :=
  cornerCheck_leaf box_1111001010 qloPos qBounds.1 qBounds.2 qOne.le
    pt235 pt233 pt236 pt240 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap52Cap) (ey:=gap63Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap52) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap63) hp (by decide +kernel)

private def box_1111001011 : RayRectangle := box_111100101.half false true

private def pw964 := cornerPower qLo qHi (52081645/67108864:ℚ) (6691188204532,6691188204553) (by decide +kernel)

private def pw965 := cornerPower qLo qHi (40193043/67108864:ℚ) (4437530837867,4437530837894) (by decide +kernel)

private def pw966 := cornerPower qLo qHi (56970259/67108864:ℚ) (7713632311471,7713632311487) (by decide +kernel)

private def pw967 := cornerPower qLo qHi (65358867/67108864:ℚ) (9589853338667,9589853338672) (by decide +kernel)

private def pt241 : CornerPoint qLo qHi := ⟨pw163,pw696,![pw964,pw965,pw966,pw967]⟩

private theorem check_1111001011 : CornerCheck form profiles criticalQ box_1111001011 :=
  cornerCheck_leaf box_1111001011 qloPos qBounds.1 qBounds.2 qOne.le
    pt236 pt240 pt239 pt241 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap53Cap) (ey:=gap63Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap53) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap63) hp (by decide +kernel)

private theorem check_111100101 : CornerCheck form profiles criticalQ box_111100101 :=
  cornerCheck_split box_111100101 false check_1111001010 check_1111001011

private theorem check_11110010 : CornerCheck form profiles criticalQ box_11110010 :=
  cornerCheck_split box_11110010 true check_111100100 check_111100101

private def box_11110011 : RayRectangle := box_1111001.half true true

private def box_111100110 : RayRectangle := box_11110011.half false false

private def pw968 := cornerPower qLo qHi (109349653/134217728:ℚ) (7226870396406,7226870396425) (by decide +kernel)

private def pw969 := cornerPower qLo qHi (83588331/134217728:ℚ) (4720955525340,4720955525366) (by decide +kernel)

private def pw970 := cornerPower qLo qHi (125531371/134217728:ℚ) (8993832112831,8993832112840) (by decide +kernel)

private def pw971 := cornerPower qLo qHi (117142763/134217728:ℚ) (8060046752709,8060046752724) (by decide +kernel)

private def pt242 : CornerPoint qLo qHi := ⟨pw732,pw163,![pw968,pw969,pw970,pw971]⟩

private theorem check_111100110 : CornerCheck form profiles criticalQ box_111100110 :=
  cornerCheck_leaf box_111100110 qloPos qBounds.1 qBounds.2 qOne.le
    pt233 pt234 pt240 pt242 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap52Cap) (ey:=gap49Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap52) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel)

private def box_111100111 : RayRectangle := box_11110011.half false true

private def pw972 := cornerPower qLo qHi (14009491/16777216:ℚ) (7514521583669,7514521583687) (by decide +kernel)

private def pw973 := cornerPower qLo qHi (11156333/16777216:ℚ) (5237778611249,5237778611275) (by decide +kernel)

private def pw974 := cornerPower qLo qHi (15350637/16777216:ℚ) (8686218690321,8686218690332) (by decide +kernel)

private def pt243 : CornerPoint qLo qHi := ⟨pw163,pw163,![pw972,pw973,pw974,pw974]⟩

private theorem check_111100111 : CornerCheck form profiles criticalQ box_111100111 :=
  cornerCheck_leaf box_111100111 qloPos qBounds.1 qBounds.2 qOne.le
    pt240 pt242 pt241 pt243 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap53Cap) (ey:=gap49Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap53) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel)

private theorem check_11110011 : CornerCheck form profiles criticalQ box_11110011 :=
  cornerCheck_split box_11110011 false check_111100110 check_111100111

private theorem check_1111001 : CornerCheck form profiles criticalQ box_1111001 :=
  cornerCheck_split box_1111001 true check_11110010 check_11110011

private theorem check_111100 : CornerCheck form profiles criticalQ box_111100 :=
  cornerCheck_split box_111100 false check_1111000 check_1111001

private def box_111101 : RayRectangle := box_11110.half false true

private def box_1111010 : RayRectangle := box_111101.half true false

private def box_11110100 : RayRectangle := box_1111010.half false false

private def box_111101000 : RayRectangle := box_11110100.half true false

private def box_1111010000 : RayRectangle := box_111101000.half false false

private def pw975 := cornerPower qLo qHi (51466623/67108864:ℚ) (6566385746268,6566385746290) (by decide +kernel)

private def pw976 := cornerPower qLo qHi (40808065/67108864:ℚ) (4545633252955,4545633252982) (by decide +kernel)

private def pw977 := cornerPower qLo qHi (53390977/67108864:ℚ) (6959758558220,6959758558240) (by decide +kernel)

private def pw978 := cornerPower qLo qHi (70168193/67108864:ℚ) (10732119909195,10732119909203) (by decide +kernel)

private def pt244 : CornerPoint qLo qHi := ⟨pw777,pw921,![pw975,pw976,pw977,pw978]⟩

private theorem check_1111010000 : CornerCheck form profiles criticalQ box_1111010000 :=
  cornerCheck_leaf box_1111010000 qloPos qBounds.1 qBounds.2 qOne.le
    pt190 pt239 pt198 pt244 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap58Cap) (ey:=gap62Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap58) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap62) hp (by decide +kernel)

private def box_1111010001 : RayRectangle := box_111101000.half false true

private def pw979 := cornerPower qLo qHi (105659521/134217728:ℚ) (6844164231201,6844164231222) (by decide +kernel)

private def pw980 := cornerPower qLo qHi (87278463/134217728:ℚ) (5055522892187,5055522892213) (by decide +kernel)

private def pw981 := cornerPower qLo qHi (104055679/134217728:ℚ) (6680235208012,6680235208033) (by decide +kernel)

private def pw982 := cornerPower qLo qHi (145998719/134217728:ℚ) (11426499425575,11426499425588) (by decide +kernel)

private def pt245 : CornerPoint qLo qHi := ⟨pw764,pw921,![pw979,pw980,pw981,pw982]⟩

private theorem check_1111010001 : CornerCheck form profiles criticalQ box_1111010001 :=
  cornerCheck_leaf box_1111010001 qloPos qBounds.1 qBounds.2 qOne.le
    pt198 pt244 pt199 pt245 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap59Cap) (ey:=gap62Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap59) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap62) hp (by decide +kernel)

private theorem check_111101000 : CornerCheck form profiles criticalQ box_111101000 :=
  cornerCheck_split box_111101000 false check_1111010000 check_1111010001

private def box_111101001 : RayRectangle := box_11110100.half true true

private def box_1111010010 : RayRectangle := box_111101001.half false false

private def pw983 := cornerPower qLo qHi (106889565/134217728:ℚ) (6970878434139,6970878434159) (by decide +kernel)

private def pw984 := cornerPower qLo qHi (86048419/134217728:ℚ) (4943062075970,4943062075996) (by decide +kernel)

private def pw985 := cornerPower qLo qHi (111214243/134217728:ℚ) (7423157023186,7423157023204) (by decide +kernel)

private def pw986 := cornerPower qLo qHi (136380067/134217728:ℚ) (10256548805174,10256548805179) (by decide +kernel)

private def pt246 : CornerPoint qLo qHi := ⟨pw777,pw696,![pw983,pw984,pw985,pw986]⟩

private theorem check_1111010010 : CornerCheck form profiles criticalQ box_1111010010 :=
  cornerCheck_leaf box_1111010010 qloPos qBounds.1 qBounds.2 qOne.le
    pt239 pt241 pt244 pt246 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap58Cap) (ey:=gap63Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap58) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap63) hp (by decide +kernel)

private def box_1111010011 : RayRectangle := box_111101001.half false true

private def pw987 := cornerPower qLo qHi (3425495/4194304:ℚ) (7254773189907,7254773189926) (by decide +kernel)

private def pw988 := cornerPower qLo qHi (2865961/4194304:ℚ) (5468442387666,5468442387691) (by decide +kernel)

private def pw989 := cornerPower qLo qHi (3390249/4194304:ℚ) (7136817605494,7136817605513) (by decide +kernel)

private def pw990 := cornerPower qLo qHi (4438825/4194304:ℚ) (10939637856723,10939637856732) (by decide +kernel)

private def pt247 : CornerPoint qLo qHi := ⟨pw764,pw696,![pw987,pw988,pw989,pw990]⟩

private theorem check_1111010011 : CornerCheck form profiles criticalQ box_1111010011 :=
  cornerCheck_leaf box_1111010011 qloPos qBounds.1 qBounds.2 qOne.le
    pt244 pt246 pt245 pt247 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap59Cap) (ey:=gap63Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap59) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap63) hp (by decide +kernel)

private theorem check_111101001 : CornerCheck form profiles criticalQ box_111101001 :=
  cornerCheck_split box_111101001 false check_1111010010 check_1111010011

private theorem check_11110100 : CornerCheck form profiles criticalQ box_11110100 :=
  cornerCheck_split box_11110100 true check_111101000 check_111101001

private def box_11110101 : RayRectangle := box_1111010.half false true

private def box_111101010 : RayRectangle := box_11110101.half true false

private def box_1111010100 : RayRectangle := box_111101010.half false false

private def pw991 := cornerPower qLo qHi (104429477/134217728:ℚ) (6718310020121,6718310020142) (by decide +kernel)

private def pw992 := cornerPower qLo qHi (88508507/134217728:ℚ) (5168914697160,5168914697186) (by decide +kernel)

private def pw993 := cornerPower qLo qHi (96897115/134217728:ℚ) (5966633107267,5966633107291) (by decide +kernel)

private def pw994 := cornerPower qLo qHi (155617371/134217728:ℚ) (12642442110971,12642442110994) (by decide +kernel)

private def pt248 : CornerPoint qLo qHi := ⟨pw901,pw3,![pw991,pw992,pw993,pw994]⟩

private def pw995 := cornerPower qLo qHi (27096449/33554432:ℚ) (7126167491678,7126167491697) (by decide +kernel)

private def pw996 := cornerPower qLo qHi (23235199/33554432:ℚ) (5585144903164,5585144903189) (by decide +kernel)

private def pw997 := cornerPower qLo qHi (25332351/33554432:ℚ) (6404963543107,6404963543129) (by decide +kernel)

private def pw998 := cornerPower qLo qHi (37915263/33554432:ℚ) (12136815147590,12136815147609) (by decide +kernel)

private def pt249 : CornerPoint qLo qHi := ⟨pw901,pw921,![pw995,pw996,pw997,pw998]⟩

private theorem check_1111010100 : CornerCheck form profiles criticalQ box_1111010100 :=
  cornerCheck_leaf box_1111010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt199 pt245 pt248 pt249 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap60Cap) (ey:=gap62Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap60) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap62) hp (by decide +kernel)

private def box_1111010101 : RayRectangle := box_111101010.half false true

private def pw999 := cornerPower qLo qHi (111112071/134217728:ℚ) (7412351087024,7412351087042) (by decide +kernel)

private def pw1000 := cornerPower qLo qHi (98603129/134217728:ℚ) (6133990679928,6133990679951) (by decide +kernel)

private def pw1001 := cornerPower qLo qHi (157323385/134217728:ℚ) (12862817298246,12862817298270) (by decide +kernel)

private def pt250 : CornerPoint qLo qHi := ⟨pw0,pw921,![pw999,pw1000,pw1000,pw1001]⟩

private theorem check_1111010101 : CornerCheck form profiles criticalQ box_1111010101 :=
  cornerCheck_leaf box_1111010101 qloPos qBounds.1 qBounds.2 qOne.le
    pt248 pt249 pt201 pt250 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap61Cap) (ey:=gap62Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap61) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap62) hp (by decide +kernel)

private theorem check_111101010 : CornerCheck form profiles criticalQ box_111101010 :=
  cornerCheck_split box_111101010 false check_1111010100 check_1111010101

private def box_111101011 : RayRectangle := box_11110101.half true true

private def box_1111010110 : RayRectangle := box_111101011.half false false

private def pw1002 := cornerPower qLo qHi (112342115/134217728:ℚ) (7542828744295,7542828744313) (by decide +kernel)

private def pw1003 := cornerPower qLo qHi (97373085/134217728:ℚ) (6013153153772,6013153153796) (by decide +kernel)

private def pw1004 := cornerPower qLo qHi (105761693/134217728:ℚ) (6854656887991,6854656888011) (by decide +kernel)

private def pw1005 := cornerPower qLo qHi (147704733/134217728:ℚ) (11638845925622,11638845925637) (by decide +kernel)

private def pt251 : CornerPoint qLo qHi := ⟨pw901,pw696,![pw1002,pw1003,pw1004,pw1005]⟩

private theorem check_1111010110 : CornerCheck form profiles criticalQ box_1111010110 :=
  cornerCheck_leaf box_1111010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt245 pt247 pt249 pt251 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap60Cap) (ey:=gap63Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap60) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap63) hp (by decide +kernel)

private def box_1111010111 : RayRectangle := box_111101011.half false true

private def pw1006 := cornerPower qLo qHi (57534195/67108864:ℚ) (7835002882560,7835002882576) (by decide +kernel)

private def pw1007 := cornerPower qLo qHi (51517709/67108864:ℚ) (6576719251359,6576719251381) (by decide +kernel)

private def pw1008 := cornerPower qLo qHi (76683533/67108864:ℚ) (12353913519451,12353913519471) (by decide +kernel)

private def pt252 : CornerPoint qLo qHi := ⟨pw0,pw696,![pw1006,pw1007,pw1007,pw1008]⟩

private theorem check_1111010111 : CornerCheck form profiles criticalQ box_1111010111 :=
  cornerCheck_leaf box_1111010111 qloPos qBounds.1 qBounds.2 qOne.le
    pt249 pt251 pt250 pt252 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap61Cap) (ey:=gap63Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap61) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap63) hp (by decide +kernel)

private theorem check_111101011 : CornerCheck form profiles criticalQ box_111101011 :=
  cornerCheck_split box_111101011 false check_1111010110 check_1111010111

private theorem check_11110101 : CornerCheck form profiles criticalQ box_11110101 :=
  cornerCheck_split box_11110101 true check_111101010 check_111101011

private theorem check_1111010 : CornerCheck form profiles criticalQ box_1111010 :=
  cornerCheck_split box_1111010 false check_11110100 check_11110101

private def box_1111011 : RayRectangle := box_111101.half true true

private def box_11110110 : RayRectangle := box_1111011.half false false

private def box_111101100 : RayRectangle := box_11110110.half true false

private def pw1009 := cornerPower qLo qHi (108119609/134217728:ℚ) (7098448507496,7098448507515) (by decide +kernel)

private def pw1010 := cornerPower qLo qHi (84818375/134217728:ℚ) (4831537749288,4831537749315) (by decide +kernel)

private def pw1011 := cornerPower qLo qHi (118372807/134217728:ℚ) (8194599186521,8194599186535) (by decide +kernel)

private def pw1012 := cornerPower qLo qHi (126761415/134217728:ℚ) (9133911213843,9133911213852) (by decide +kernel)

private def pt253 : CornerPoint qLo qHi := ⟨pw163,pw732,![pw1009,pw1010,pw1011,pw1012]⟩

private def pw1013 := cornerPower qLo qHi (113572159/134217728:ℚ) (7674144779648,7674144779665) (by decide +kernel)

private def pw1014 := cornerPower qLo qHi (96143041/134217728:ℚ) (5893205271321,5893205271345) (by decide +kernel)

private def pw1015 := cornerPower qLo qHi (112920257/134217728:ℚ) (7604445368645,7604445368662) (by decide +kernel)

private def pw1016 := cornerPower qLo qHi (138086081/134217728:ℚ) (10460645170291,10460645170297) (by decide +kernel)

private def pt254 : CornerPoint qLo qHi := ⟨pw764,pw732,![pw1013,pw1014,pw1015,pw1016]⟩

private theorem check_111101100 : CornerCheck form profiles criticalQ box_111101100 :=
  cornerCheck_leaf box_111101100 qloPos qBounds.1 qBounds.2 qOne.le
    pt241 pt253 pt247 pt254 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap56Cap) (ey:=gap52Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap56) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap52) hp (by decide +kernel)

private def box_111101101 : RayRectangle := box_11110110.half true true

private def pw1017 := cornerPower qLo qHi (58764239/67108864:ℚ) (8102150957918,8102150957933) (by decide +kernel)

private def pw1018 := cornerPower qLo qHi (50287665/67108864:ℚ) (6329581684124,6329581684147) (by decide +kernel)

private def pw1019 := cornerPower qLo qHi (58676273/67108864:ℚ) (8082936381091,8082936381106) (by decide +kernel)

private def pw1020 := cornerPower qLo qHi (67064881/67108864:ℚ) (9989614182505,9989614182508) (by decide +kernel)

private def pt255 : CornerPoint qLo qHi := ⟨pw764,pw163,![pw1017,pw1018,pw1019,pw1020]⟩

private theorem check_111101101 : CornerCheck form profiles criticalQ box_111101101 :=
  cornerCheck_leaf box_111101101 qloPos qBounds.1 qBounds.2 qOne.le
    pt253 pt243 pt254 pt255 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap56Cap) (ey:=gap53Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap56) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap53) hp (by decide +kernel)

private theorem check_11110110 : CornerCheck form profiles criticalQ box_11110110 :=
  cornerCheck_split box_11110110 true check_111101100 check_111101101

private def box_11110111 : RayRectangle := box_1111011.half false true

private def box_111101110 : RayRectangle := box_11110111.half true false

private def pw1021 := cornerPower qLo qHi (119024709/134217728:ℚ) (8266242476529,8266242476543) (by decide +kernel)

private def pw1022 := cornerPower qLo qHi (107467707/134217728:ℚ) (7030732229650,7030732229669) (by decide +kernel)

private def pw1023 := cornerPower qLo qHi (149410747/134217728:ℚ) (11852632006749,11852632006766) (by decide +kernel)

private def pt256 : CornerPoint qLo qHi := ⟨pw0,pw732,![pw1021,pw1022,pw1022,pw1023]⟩

private theorem check_111101110 : CornerCheck form profiles criticalQ box_111101110 :=
  cornerCheck_leaf box_111101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt247 pt254 pt252 pt256 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap57Cap) (ey:=gap52Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap57) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap52) hp (by decide +kernel)

private def box_111101111 : RayRectangle := box_11110111.half true true

private def pw1024 := cornerPower qLo qHi (30745257/33554432:ℚ) (8705950190333,8705950190344) (by decide +kernel)

private def pw1025 := cornerPower qLo qHi (27974999/33554432:ℚ) (7495833991849,7495833991866) (by decide +kernel)

private def pw1026 := cornerPower qLo qHi (36363607/33554432:ℚ) (11359055902302,11359055902315) (by decide +kernel)

private def pt257 : CornerPoint qLo qHi := ⟨pw0,pw163,![pw1024,pw1025,pw1025,pw1026]⟩

private theorem check_111101111 : CornerCheck form profiles criticalQ box_111101111 :=
  cornerCheck_leaf box_111101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt254 pt255 pt256 pt257 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap57Cap) (ey:=gap53Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap57) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap53) hp (by decide +kernel)

private theorem check_11110111 : CornerCheck form profiles criticalQ box_11110111 :=
  cornerCheck_split box_11110111 true check_111101110 check_111101111

private theorem check_1111011 : CornerCheck form profiles criticalQ box_1111011 :=
  cornerCheck_split box_1111011 false check_11110110 check_11110111

private theorem check_111101 : CornerCheck form profiles criticalQ box_111101 :=
  cornerCheck_split box_111101 true check_1111010 check_1111011

private theorem check_11110 : CornerCheck form profiles criticalQ box_11110 :=
  cornerCheck_split box_11110 false check_111100 check_111101

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half false false

private def box_1111100 : RayRectangle := box_111110.half true false

private def box_11111000 : RayRectangle := box_1111100.half false false

private def box_111110000 : RayRectangle := box_11111000.half true false

private def pw1027 := cornerPower qLo qHi (110579697/134217728:ℚ) (7356140110767,7356140110786) (by decide +kernel)

private def pw1028 := cornerPower qLo qHi (82358287/134217728:ℚ) (4611321133716,4611321133743) (by decide +kernel)

private def pw1029 := cornerPower qLo qHi (132689935/134217728:ℚ) (9820186198524,9820186198528) (by decide +kernel)

private def pw1030 := cornerPower qLo qHi (107524111/134217728:ℚ) (7036581721339,7036581721358) (by decide +kernel)

private def pt258 : CornerPoint qLo qHi := ⟨pw696,pw777,![pw1027,pw1028,pw1029,pw1030]⟩

private theorem check_111110000 : CornerCheck form profiles criticalQ box_111110000 :=
  cornerCheck_leaf box_111110000 qloPos qBounds.1 qBounds.2 qOne.le
    pt214 pt224 pt234 pt258 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap48Cap) (ey:=gap58Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap48) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap58) hp (by decide +kernel)

private def box_111110001 : RayRectangle := box_11111000.half true true

private def pw1031 := cornerPower qLo qHi (7158501/8388608:ℚ) (7777626852620,7777626852636) (by decide +kernel)

private def pw1032 := cornerPower qLo qHi (5424411/8388608:ℚ) (5010804514652,5010804514678) (by decide +kernel)

private def pw1033 := cornerPower qLo qHi (8570139/8388608:ℚ) (10345153207486,10345153207491) (by decide +kernel)

private def pw1034 := cornerPower qLo qHi (6472987/8388608:ℚ) (6630659624569,6630659624590) (by decide +kernel)

private def pt259 : CornerPoint qLo qHi := ⟨pw696,pw764,![pw1031,pw1032,pw1033,pw1034]⟩

private theorem check_111110001 : CornerCheck form profiles criticalQ box_111110001 :=
  cornerCheck_leaf box_111110001 qloPos qBounds.1 qBounds.2 qOne.le
    pt224 pt225 pt258 pt259 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap48Cap) (ey:=gap59Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap48) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap59) hp (by decide +kernel)

private theorem check_11111000 : CornerCheck form profiles criticalQ box_11111000 :=
  cornerCheck_split box_11111000 true check_111110000 check_111110001

private def box_11111001 : RayRectangle := box_1111100.half false true

private def pw1035 := cornerPower qLo qHi (59994283/67108864:ℚ) (8372590365511,8372590365524) (by decide +kernel)

private def pw1036 := cornerPower qLo qHi (49057621/67108864:ℚ) (6085955296922,6085955296945) (by decide +kernel)

private def pw1037 := cornerPower qLo qHi (65834837/67108864:ℚ) (9700778263793,9700778263798) (by decide +kernel)

private def pw1038 := cornerPower qLo qHi (57446229/67108864:ℚ) (7816024785610,7816024785626) (by decide +kernel)

private def pt260 : CornerPoint qLo qHi := ⟨pw163,pw764,![pw1035,pw1036,pw1037,pw1038]⟩

private theorem check_11111001 : CornerCheck form profiles criticalQ box_11111001 :=
  cornerCheck_leaf box_11111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt234 pt259 pt243 pt260 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap49Cap) (ey:=gap56Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap49) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap56) hp (by decide +kernel)

private theorem check_1111100 : CornerCheck form profiles criticalQ box_1111100 :=
  cornerCheck_split box_1111100 false check_11111000 check_11111001

private def box_1111101 : RayRectangle := box_111110.half true true

private def box_11111010 : RayRectangle := box_1111101.half false false

private def box_111110100 : RayRectangle := box_11111010.half true false

private def box_1111101000 : RayRectangle := box_111110100.half false false

private def pw1039 := cornerPower qLo qHi (111809741/134217728:ℚ) (7486253723489,7486253723506) (by decide +kernel)

private def pw1040 := cornerPower qLo qHi (81128243/134217728:ℚ) (4502640424587,4502640424615) (by decide +kernel)

private def pw1041 := cornerPower qLo qHi (139848499/134217728:ℚ) (10673043862359,10673043862367) (by decide +kernel)

private def pw1042 := cornerPower qLo qHi (97905459/134217728:ℚ) (6065343787128,6065343787152) (by decide +kernel)

private def pt261 : CornerPoint qLo qHi := ⟨pw921,pw764,![pw1039,pw1040,pw1041,pw1042]⟩

private def pw1043 := cornerPower qLo qHi (28941515/33554432:ℚ) (7910428867554,7910428867569) (by decide +kernel)

private def pw1044 := cornerPower qLo qHi (21390133/33554432:ℚ) (4898714485040,4898714485067) (by decide +kernel)

private def pw1045 := cornerPower qLo qHi (36070197/33554432:ℚ) (11214131371788,11214131371799) (by decide +kernel)

private def pw1046 := cornerPower qLo qHi (23487285/33554432:ℚ) (5681490005830,5681490005854) (by decide +kernel)

private def pt262 : CornerPoint qLo qHi := ⟨pw921,pw901,![pw1043,pw1044,pw1045,pw1046]⟩

private theorem check_1111101000 : CornerCheck form profiles criticalQ box_1111101000 :=
  cornerCheck_leaf box_1111101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt225 pt229 pt261 pt262 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap62Cap) (ey:=gap60Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap62) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap60) hp (by decide +kernel)

private def box_1111101001 : RayRectangle := box_111110100.half false true

private def pw1047 := cornerPower qLo qHi (118492335/134217728:ℚ) (8207717942082,8207717942096) (by decide +kernel)

private def pw1048 := cornerPower qLo qHi (91222865/134217728:ℚ) (5422405616507,5422405616533) (by decide +kernel)

private def pw1049 := cornerPower qLo qHi (141554513/134217728:ℚ) (10880142036512,10880142036521) (by decide +kernel)

private def pw1050 := cornerPower qLo qHi (99611473/134217728:ℚ) (6233709087443,6233709087466) (by decide +kernel)

private def pt263 : CornerPoint qLo qHi := ⟨pw696,pw901,![pw1047,pw1048,pw1049,pw1050]⟩

private theorem check_1111101001 : CornerCheck form profiles criticalQ box_1111101001 :=
  cornerCheck_leaf box_1111101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt261 pt262 pt259 pt263 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap63Cap) (ey:=gap60Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap63) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap60) hp (by decide +kernel)

private theorem check_111110100 : CornerCheck form profiles criticalQ box_111110100 :=
  cornerCheck_split box_111110100 false check_1111101000 check_1111101001

private def box_111110101 : RayRectangle := box_11111010.half true true

private def box_1111101010 : RayRectangle := box_111110101.half false false

private def pw1051 := cornerPower qLo qHi (119722379/134217728:ℚ) (8343170285926,8343170285939) (by decide +kernel)

private def pw1052 := cornerPower qLo qHi (89992821/134217728:ℚ) (5306978312656,5306978312681) (by decide +kernel)

private def pw1053 := cornerPower qLo qHi (148713077/134217728:ℚ) (11765031204528,11765031204544) (by decide +kernel)

private def pt264 : CornerPoint qLo qHi := ⟨pw921,pw0,![pw1051,pw1052,pw1053,pw1052]⟩

private theorem check_1111101010 : CornerCheck form profiles criticalQ box_1111101010 :=
  cornerCheck_leaf box_1111101010 qloPos qBounds.1 qBounds.2 qOne.le
    pt229 pt230 pt262 pt264 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap62Cap) (ey:=gap61Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap62) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap61) hp (by decide +kernel)

private def box_1111101011 : RayRectangle := box_111110101.half false true

private def pw1054 := cornerPower qLo qHi (61224327/67108864:ℚ) (8646292925495,8646292925506) (by decide +kernel)

private def pw1055 := cornerPower qLo qHi (47827577/67108864:ℚ) (5845876369390,5845876369414) (by decide +kernel)

private def pw1056 := cornerPower qLo qHi (72993401/67108864:ℚ) (11425021203378,11425021203391) (by decide +kernel)

private def pt265 : CornerPoint qLo qHi := ⟨pw696,pw0,![pw1054,pw1055,pw1056,pw1055]⟩

private theorem check_1111101011 : CornerCheck form profiles criticalQ box_1111101011 :=
  cornerCheck_leaf box_1111101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt262 pt264 pt263 pt265 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap63Cap) (ey:=gap61Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap63) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap61) hp (by decide +kernel)

private theorem check_111110101 : CornerCheck form profiles criticalQ box_111110101 :=
  cornerCheck_split box_111110101 false check_1111101010 check_1111101011

private theorem check_11111010 : CornerCheck form profiles criticalQ box_11111010 :=
  cornerCheck_split box_11111010 true check_111110100 check_111110101

private def box_11111011 : RayRectangle := box_1111101.half false true

private def box_111110110 : RayRectangle := box_11111011.half true false

private def pw1057 := cornerPower qLo qHi (123944885/134217728:ℚ) (8814343625190,8814343625200) (by decide +kernel)

private def pw1058 := cornerPower qLo qHi (102547531/134217728:ℚ) (6527429262515,6527429262537) (by decide +kernel)

private def pw1059 := cornerPower qLo qHi (136101963/134217728:ℚ) (10223419112686,10223419112691) (by decide +kernel)

private def pw1060 := cornerPower qLo qHi (110936139/134217728:ℚ) (7393757749426,7393757749444) (by decide +kernel)

private def pt266 : CornerPoint qLo qHi := ⟨pw163,pw901,![pw1057,pw1058,pw1059,pw1060]⟩

private theorem check_111110110 : CornerCheck form profiles criticalQ box_111110110 :=
  cornerCheck_leaf box_111110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt259 pt263 pt260 pt266 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap49Cap) (ey:=gap60Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap49) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap60) hp (by decide +kernel)

private def box_111110111 : RayRectangle := box_11111011.half true true

private def pw1061 := cornerPower qLo qHi (31975301/33554432:ℚ) (9264423798168,9264423798175) (by decide +kernel)

private def pw1062 := cornerPower qLo qHi (26744955/33554432:ℚ) (6980209896119,6980209896139) (by decide +kernel)

private def pw1063 := cornerPower qLo qHi (35133563/33554432:ℚ) (10756112901629,10756112901637) (by decide +kernel)

private def pt267 : CornerPoint qLo qHi := ⟨pw163,pw0,![pw1061,pw1062,pw1063,pw1062]⟩

private theorem check_111110111 : CornerCheck form profiles criticalQ box_111110111 :=
  cornerCheck_leaf box_111110111 qloPos qBounds.1 qBounds.2 qOne.le
    pt263 pt265 pt266 pt267 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap49Cap) (ey:=gap61Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap49) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap61) hp (by decide +kernel)

private theorem check_11111011 : CornerCheck form profiles criticalQ box_11111011 :=
  cornerCheck_split box_11111011 true check_111110110 check_111110111

private theorem check_1111101 : CornerCheck form profiles criticalQ box_1111101 :=
  cornerCheck_split box_1111101 false check_11111010 check_11111011

private theorem check_111110 : CornerCheck form profiles criticalQ box_111110 :=
  cornerCheck_split box_111110 true check_1111100 check_1111101

private def box_111111 : RayRectangle := box_11111.half false true

private def box_1111110 : RayRectangle := box_111111.half true false

private def box_11111100 : RayRectangle := box_1111110.half false false

private def box_111111000 : RayRectangle := box_11111100.half true false

private def pw1064 := cornerPower qLo qHi (116032247/134217728:ℚ) (7939276919394,7939276919409) (by decide +kernel)

private def pw1065 := cornerPower qLo qHi (93682953/134217728:ℚ) (5655997349850,5655997349875) (by decide +kernel)

private def pw1066 := cornerPower qLo qHi (127237385/134217728:ℚ) (9188329482764,9188329482773) (by decide +kernel)

private def pw1067 := cornerPower qLo qHi (118848777/134217728:ℚ) (8246885077170,8246885077183) (by decide +kernel)

private def pt268 : CornerPoint qLo qHi := ⟨pw163,pw777,![pw1064,pw1065,pw1066,pw1067]⟩

private def pw1068 := cornerPower qLo qHi (121484797/134217728:ℚ) (8538669845825,8538669845837) (by decide +kernel)

private def pw1069 := cornerPower qLo qHi (105007619/134217728:ℚ) (6777356303769,6777356303790) (by decide +kernel)

private def pw1070 := cornerPower qLo qHi (121784835/134217728:ℚ) (8572118375999,8572118376011) (by decide +kernel)

private def pw1071 := cornerPower qLo qHi (130173443/134217728:ℚ) (9526641552114,9526641552120) (by decide +kernel)

private def pt269 : CornerPoint qLo qHi := ⟨pw764,pw777,![pw1068,pw1069,pw1070,pw1071]⟩

private theorem check_111111000 : CornerCheck form profiles criticalQ box_111111000 :=
  cornerCheck_leaf box_111111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt243 pt268 pt255 pt269 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap56Cap) (ey:=gap58Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap56) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap58) hp (by decide +kernel)

private def box_111111001 : RayRectangle := box_11111100.half true true

private def pw1072 := cornerPower qLo qHi (31360279/33554432:ℚ) (8983585238257,8983585238267) (by decide +kernel)

private def pw1073 := cornerPower qLo qHi (27359977/33554432:ℚ) (7236326842186,7236326842205) (by decide +kernel)

private def pw1074 := cornerPower qLo qHi (31554281/33554432:ℚ) (9071828060133,9071828060142) (by decide +kernel)

private def pt270 : CornerPoint qLo qHi := ⟨pw764,pw764,![pw1072,pw1073,pw1074,pw1074]⟩

private theorem check_111111001 : CornerCheck form profiles criticalQ box_111111001 :=
  cornerCheck_leaf box_111111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt268 pt260 pt269 pt270 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap56Cap) (ey:=gap59Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap56) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap59) hp (by decide +kernel)

private theorem check_11111100 : CornerCheck form profiles criticalQ box_11111100 :=
  cornerCheck_split box_11111100 true check_111111000 check_111111001

private def box_11111101 : RayRectangle := box_1111110.half false true

private def box_111111010 : RayRectangle := box_11111101.half true false

private def pw1075 := cornerPower qLo qHi (126937347/134217728:ℚ) (9154011848224,9154011848232) (by decide +kernel)

private def pw1076 := cornerPower qLo qHi (116332285/134217728:ℚ) (7971840017501,7971840017516) (by decide +kernel)

private def pw1077 := cornerPower qLo qHi (141498109/134217728:ℚ) (10873271524220,10873271524229) (by decide +kernel)

private def pt271 : CornerPoint qLo qHi := ⟨pw0,pw777,![pw1075,pw1076,pw1076,pw1077]⟩

private theorem check_111111010 : CornerCheck form profiles criticalQ box_111111010 :=
  cornerCheck_leaf box_111111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt255 pt269 pt257 pt271 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap57Cap) (ey:=gap58Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap57) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap58) hp (by decide +kernel)

private def box_111111011 : RayRectangle := box_11111101.half true true

private def pw1078 := cornerPower qLo qHi (65446833/67108864:ℚ) (9610318358968,9610318358974) (by decide +kernel)

private def pw1079 := cornerPower qLo qHi (60382287/67108864:ℚ) (8458575854365,8458575854377) (by decide +kernel)

private def pw1080 := cornerPower qLo qHi (68770895/67108864:ℚ) (10395368579401,10395368579407) (by decide +kernel)

private def pt272 : CornerPoint qLo qHi := ⟨pw0,pw764,![pw1078,pw1079,pw1079,pw1080]⟩

private theorem check_111111011 : CornerCheck form profiles criticalQ box_111111011 :=
  cornerCheck_leaf box_111111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt269 pt270 pt271 pt272 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap57Cap) (ey:=gap59Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap57) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap59) hp (by decide +kernel)

private theorem check_11111101 : CornerCheck form profiles criticalQ box_11111101 :=
  cornerCheck_split box_11111101 true check_111111010 check_111111011

private theorem check_1111110 : CornerCheck form profiles criticalQ box_1111110 :=
  cornerCheck_split box_1111110 false check_11111100 check_11111101

private def box_1111111 : RayRectangle := box_111111.half true true

private def box_11111110 : RayRectangle := box_1111111.half false false

private def box_111111100 : RayRectangle := box_11111110.half true false

private def box_1111111000 : RayRectangle := box_111111100.half false false

private def pw1081 := cornerPower qLo qHi (122714841/134217728:ℚ) (8676102633549,8676102633561) (by decide +kernel)

private def pw1082 := cornerPower qLo qHi (103777575/134217728:ℚ) (6651959567762,6651959567783) (by decide +kernel)

private def pw1083 := cornerPower qLo qHi (128943399/134217728:ℚ) (9384358374245,9384358374252) (by decide +kernel)

private def pw1084 := cornerPower qLo qHi (120554791/134217728:ℚ) (8435298896843,8435298896855) (by decide +kernel)

private def pt273 : CornerPoint qLo qHi := ⟨pw777,pw764,![pw1081,pw1082,pw1083,pw1084]⟩

private def pw1085 := cornerPower qLo qHi (15833895/16777216:ℚ) (9123605703352,9123605703360) (by decide +kernel)

private def pw1086 := cornerPower qLo qHi (13526233/16777216:ℚ) (7107842608853,7107842608873) (by decide +kernel)

private def pw1087 := cornerPower qLo qHi (16671961/16777216:ℚ) (9900747032072,9900747032076) (by decide +kernel)

private def pw1088 := cornerPower qLo qHi (14574809/16777216:ℚ) (8000770428871,8000770428886) (by decide +kernel)

private def pt274 : CornerPoint qLo qHi := ⟨pw777,pw901,![pw1085,pw1086,pw1087,pw1088]⟩

private theorem check_1111111000 : CornerCheck form profiles criticalQ box_1111111000 :=
  cornerCheck_leaf box_1111111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt260 pt266 pt273 pt274 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap58Cap) (ey:=gap60Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap58) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap60) hp (by decide +kernel)

private def box_1111111001 : RayRectangle := box_111111100.half false true

private def pw1089 := cornerPower qLo qHi (129397435/134217728:ℚ) (9436786167364,9436786167371) (by decide +kernel)

private def pw1090 := cornerPower qLo qHi (113872197/134217728:ℚ) (7706302753717,7706302753734) (by decide +kernel)

private def pw1091 := cornerPower qLo qHi (130649413/134217728:ℚ) (9581910344185,9581910344191) (by decide +kernel)

private def pw1092 := cornerPower qLo qHi (122260805/134217728:ℚ) (8625278919269,8625278919281) (by decide +kernel)

private def pt275 : CornerPoint qLo qHi := ⟨pw764,pw901,![pw1089,pw1090,pw1091,pw1092]⟩

private theorem check_1111111001 : CornerCheck form profiles criticalQ box_1111111001 :=
  cornerCheck_leaf box_1111111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt273 pt274 pt270 pt275 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap59Cap) (ey:=gap60Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap59) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap60) hp (by decide +kernel)

private theorem check_111111100 : CornerCheck form profiles criticalQ box_111111100 :=
  cornerCheck_split box_111111100 false check_1111111000 check_1111111001

private def box_111111101 : RayRectangle := box_11111110.half true true

private def box_1111111010 : RayRectangle := box_111111101.half false false

private def pw1093 := cornerPower qLo qHi (130627479/134217728:ℚ) (9579360814080,9579360814086) (by decide +kernel)

private def pw1094 := cornerPower qLo qHi (112642153/134217728:ℚ) (7574782793118,7574782793135) (by decide +kernel)

private def pw1095 := cornerPower qLo qHi (137807977/134217728:ℚ) (10427273432400,10427273432406) (by decide +kernel)

private def pt276 : CornerPoint qLo qHi := ⟨pw777,pw0,![pw1093,pw1094,pw1095,pw1094]⟩

private theorem check_1111111010 : CornerCheck form profiles criticalQ box_1111111010 :=
  cornerCheck_leaf box_1111111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt266 pt267 pt274 pt276 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap58Cap) (ey:=gap61Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap58) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap61) hp (by decide +kernel)

private def box_1111111011 : RayRectangle := box_111111101.half false true

private def pw1096 := cornerPower qLo qHi (66676877/67108864:ℚ) (9898166512057,9898166512061) (by decide +kernel)

private def pw1097 := cornerPower qLo qHi (59152243/67108864:ℚ) (8187104117263,8187104117277) (by decide +kernel)

private def pw1098 := cornerPower qLo qHi (67540851/67108864:ℚ) (10102217663275,10102217663279) (by decide +kernel)

private def pt277 : CornerPoint qLo qHi := ⟨pw764,pw0,![pw1096,pw1097,pw1098,pw1097]⟩

private theorem check_1111111011 : CornerCheck form profiles criticalQ box_1111111011 :=
  cornerCheck_leaf box_1111111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt274 pt276 pt275 pt277 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap59Cap) (ey:=gap61Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap59) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap61) hp (by decide +kernel)

private theorem check_111111101 : CornerCheck form profiles criticalQ box_111111101 :=
  cornerCheck_split box_111111101 false check_1111111010 check_1111111011

private theorem check_11111110 : CornerCheck form profiles criticalQ box_11111110 :=
  cornerCheck_split box_11111110 true check_111111100 check_111111101

private def box_11111111 : RayRectangle := box_1111111.half false true

private def box_111111110 : RayRectangle := box_11111111.half true false

private def box_1111111100 : RayRectangle := box_111111110.half false false

private def pw1099 := cornerPower qLo qHi (128167391/134217728:ℚ) (9295002131937,9295002131945) (by decide +kernel)

private def pw1100 := cornerPower qLo qHi (115102241/134217728:ℚ) (7838656398303,7838656398318) (by decide +kernel)

private def pw1101 := cornerPower qLo qHi (123490849/134217728:ℚ) (8763221976513,8763221976524) (by decide +kernel)

private def pw1102 := cornerPower qLo qHi (131879457/134217728:ℚ) (9725286518700,9725286518704) (by decide +kernel)

private def pt278 : CornerPoint qLo qHi := ⟨pw901,pw764,![pw1099,pw1100,pw1101,pw1102]⟩

private def pw1103 := cornerPower qLo qHi (66061855/67108864:ℚ) (9753850535990,9753850535995) (by decide +kernel)

private def pw1104 := cornerPower qLo qHi (59767265/67108864:ℚ) (8322431455736,8322431455749) (by decide +kernel)

private def pw1105 := cornerPower qLo qHi (63961569/67108864:ℚ) (9266942068759,9266942068767) (by decide +kernel)

private def pt279 : CornerPoint qLo qHi := ⟨pw901,pw901,![pw1103,pw1104,pw1105,pw1105]⟩

private theorem check_1111111100 : CornerCheck form profiles criticalQ box_1111111100 :=
  cornerCheck_leaf box_1111111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt270 pt275 pt278 pt279 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap60Cap) (ey:=gap60Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap60) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap60) hp (by decide +kernel)

private def box_1111111101 : RayRectangle := box_111111110.half false true

private def pw1106 := cornerPower qLo qHi (134849985/134217728:ℚ) (10074765341128,10074765341132) (by decide +kernel)

private def pw1107 := cornerPower qLo qHi (125196863/134217728:ℚ) (8955876215361,8955876215371) (by decide +kernel)

private def pw1108 := cornerPower qLo qHi (133585471/134217728:ℚ) (9925440397106,9925440397110) (by decide +kernel)

private def pt280 : CornerPoint qLo qHi := ⟨pw0,pw901,![pw1106,pw1107,pw1107,pw1108]⟩

private theorem check_1111111101 : CornerCheck form profiles criticalQ box_1111111101 :=
  cornerCheck_leaf box_1111111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt278 pt279 pt272 pt280 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap61Cap) (ey:=gap60Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap61) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap60) hp (by decide +kernel)

private theorem check_111111110 : CornerCheck form profiles criticalQ box_111111110 :=
  cornerCheck_split box_111111110 false check_1111111100 check_1111111101

private def box_111111111 : RayRectangle := box_11111111.half true true

private def box_1111111110 : RayRectangle := box_111111111.half false false

private def pw1109 := cornerPower qLo qHi (136080029/134217728:ℚ) (10220807864598,10220807864603) (by decide +kernel)

private def pw1110 := cornerPower qLo qHi (123966819/134217728:ℚ) (8816816036244,8816816036255) (by decide +kernel)

private def pw1111 := cornerPower qLo qHi (132355427/134217728:ℚ) (9780977106120,9780977106125) (by decide +kernel)

private def pt281 : CornerPoint qLo qHi := ⟨pw901,pw0,![pw1109,pw1110,pw1111,pw1110]⟩

private theorem check_1111111110 : CornerCheck form profiles criticalQ box_1111111110 :=
  cornerCheck_leaf box_1111111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt275 pt277 pt279 pt281 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap60Cap) (ey:=gap61Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap60) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap61) hp (by decide +kernel)

private def box_1111111111 : RayRectangle := box_111111111.half false true

private def pw1112 := cornerPower qLo qHi (4337697/4194304:ℚ) (10547252786234,10547252786241) (by decide +kernel)

private def pw1113 := cornerPower qLo qHi (4050911/4194304:ℚ) (9463584185983,9463584185990) (by decide +kernel)

private def pt282 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1112,pw1113,pw1113,pw1113]⟩

private theorem check_1111111111 : CornerCheck form profiles criticalQ box_1111111111 :=
  cornerCheck_leaf box_1111111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt279 pt281 pt280 pt282 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap61Cap) (ey:=gap61Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap61) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap61) hp (by decide +kernel)

private theorem check_111111111 : CornerCheck form profiles criticalQ box_111111111 :=
  cornerCheck_split box_111111111 false check_1111111110 check_1111111111

private theorem check_11111111 : CornerCheck form profiles criticalQ box_11111111 :=
  cornerCheck_split box_11111111 true check_111111110 check_111111111

private theorem check_1111111 : CornerCheck form profiles criticalQ box_1111111 :=
  cornerCheck_split box_1111111 false check_11111110 check_11111111

private theorem check_111111 : CornerCheck form profiles criticalQ box_111111 :=
  cornerCheck_split box_111111 true check_1111110 check_1111111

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

def weights : Fin 10 → Fin 4 → ℚ := ![![(39/100:ℚ), (61/300:ℚ), (61/300:ℚ), (61/300:ℚ)], ![(39/100:ℚ), (6/25:ℚ), (37/200:ℚ), (37/200:ℚ)], ![(39/100:ℚ), (13/50:ℚ), (13/50:ℚ), (9/100:ℚ)], ![(39/100:ℚ), (29/100:ℚ), (37/200:ℚ), (27/200:ℚ)], ![(39/100:ℚ), (29/100:ℚ), (23/100:ℚ), (9/100:ℚ)], ![(87/200:ℚ), (29/100:ℚ), (37/200:ℚ), (9/100:ℚ)], ![(89/200:ℚ), (37/200:ℚ), (37/200:ℚ), (37/200:ℚ)], ![(49/100:ℚ), (37/200:ℚ), (37/200:ℚ), (7/50:ℚ)], ![(49/100:ℚ), (21/100:ℚ), (21/100:ℚ), (9/100:ℚ)], ![(49/100:ℚ), (47/200:ℚ), (37/200:ℚ), (9/100:ℚ)]]

def coeffs : Fin 10 → Fin 3 → ℚ := ![![(336134501/1000000000:ℚ), (8331529/25000000:ℚ), (330604339/1000000000:ℚ)], ![(66436929/200000000:ℚ), (83647757/250000000:ℚ), (333224327/1000000000:ℚ)], ![(303527387/1000000000:ℚ), (152535893/500000000:ℚ), (391400827/1000000000:ℚ)], ![(8819931/31250000:ℚ), (359474803/1000000000:ℚ), (71657481/200000000:ℚ)], ![(56564403/200000000:ℚ), (8133297/25000000:ℚ), (78369221/200000000:ℚ)], ![(51205157/200000000:ℚ), (170100191/500000000:ℚ), (403773833/1000000000:ℚ)], ![(333333333/1000000000:ℚ), (333333333/1000000000:ℚ), (166666667/500000000:ℚ)], ![(318197563/1000000000:ℚ), (79636201/250000000:ℚ), (363257633/1000000000:ℚ)], ![(293731539/1000000000:ℚ), (294038577/1000000000:ℚ), (103057471/250000000:ℚ)], ![(269265289/1000000000:ℚ), (318043921/1000000000:ℚ), (41269079/100000000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) (j : Fin 10) :
    RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 0 x y) (cornerShift 0 center x y) := by
  have hX : box_root.horizontal.Contains x := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hx
  have hY : box_root.vertical.Contains y := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hy
  have H := check_root x y hX hY
  have Hv := List.forall_iff_forall_mem.mp H (profiles.get j) (List.get_mem _ _)
  apply rayBudget_of_corner
  fin_cases j <;> exact Hv

end HlawkaCompactBox011Chart0
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 10 → Fin 4 → ℚ := ![![(39/100:ℚ), (61/300:ℚ), (61/300:ℚ), (61/300:ℚ)], ![(39/100:ℚ), (6/25:ℚ), (37/200:ℚ), (37/200:ℚ)], ![(39/100:ℚ), (13/50:ℚ), (13/50:ℚ), (9/100:ℚ)], ![(39/100:ℚ), (29/100:ℚ), (37/200:ℚ), (27/200:ℚ)], ![(39/100:ℚ), (29/100:ℚ), (23/100:ℚ), (9/100:ℚ)], ![(87/200:ℚ), (29/100:ℚ), (37/200:ℚ), (9/100:ℚ)], ![(89/200:ℚ), (37/200:ℚ), (37/200:ℚ), (37/200:ℚ)], ![(49/100:ℚ), (37/200:ℚ), (37/200:ℚ), (7/50:ℚ)], ![(49/100:ℚ), (21/100:ℚ), (21/100:ℚ), (9/100:ℚ)], ![(49/100:ℚ), (47/200:ℚ), (37/200:ℚ), (9/100:ℚ)]]
      let A : Fin 10 → Fin 3 → ℚ := ![![(336134501/1000000000:ℚ), (8331529/25000000:ℚ), (330604339/1000000000:ℚ)], ![(66436929/200000000:ℚ), (83647757/250000000:ℚ), (333224327/1000000000:ℚ)], ![(303527387/1000000000:ℚ), (152535893/500000000:ℚ), (391400827/1000000000:ℚ)], ![(8819931/31250000:ℚ), (359474803/1000000000:ℚ), (71657481/200000000:ℚ)], ![(56564403/200000000:ℚ), (8133297/25000000:ℚ), (78369221/200000000:ℚ)], ![(51205157/200000000:ℚ), (170100191/500000000:ℚ), (403773833/1000000000:ℚ)], ![(333333333/1000000000:ℚ), (333333333/1000000000:ℚ), (166666667/500000000:ℚ)], ![(318197563/1000000000:ℚ), (79636201/250000000:ℚ), (363257633/1000000000:ℚ)], ![(293731539/1000000000:ℚ), (294038577/1000000000:ℚ), (103057471/250000000:ℚ)], ![(269265289/1000000000:ℚ), (318043921/1000000000:ℚ), (41269079/100000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 10,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  refine ⟨cornerShift 0 HlawkaCompactBox011Chart0.center x y,?_⟩
  intro j
  have H := HlawkaCompactBox011Chart0.verified x y hx hy j
  fin_cases j <;> exact H


#print axioms solution

