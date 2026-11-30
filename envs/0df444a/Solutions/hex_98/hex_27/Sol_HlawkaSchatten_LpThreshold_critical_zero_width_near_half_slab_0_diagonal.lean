-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_zero_width_near_half_slab_0_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:09:45.458053+00:00
-- url     : https://prove2.me/submissions/c45af2ac-8bfd-410e-ba57-ccab6f2fa371

import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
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
set_option maxRecDepth 16000
set_option maxHeartbeats 65000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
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


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def lowerLogSumFrom (b : ℕ) (a j : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 2*a/(2*j+1)+lowerLogSumFrom b (a*b/logScale) (j+1) n

def upperLogSumFrom (b : ℕ) (a j : ℕ) : ℕ → ℕ
  | 0 => ceilDiv (9*a) 4
  | n+1 => ceilDiv (2*a) (2*j+1)+upperLogSumFrom b (ceilDiv (a*b) logScale) (j+1) n

private theorem lowerLogSumFrom_eq (a b : ℕ) (n j : ℕ) :
    lowerLogSumFrom b (lowerLogPower a b j) j n =
      ∑ k ∈ Finset.range n, 2*lowerLogPower a b (j+k)/(2*(j+k)+1) := by
  induction n generalizing j with
  | zero => simp [lowerLogSumFrom]
  | succ n ih =>
    rw [Finset.sum_range_succ',lowerLogSumFrom,
      show lowerLogPower a b j*b/logScale=lowerLogPower a b (j+1) from rfl,ih]
    simp only [add_zero]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [show j+1+k=j+(k+1) by omega]

private theorem upperLogSumFrom_eq (a b : ℕ) (n j : ℕ) :
    upperLogSumFrom b (upperLogPower a b j) j n =
      (∑ k ∈ Finset.range n, ceilDiv (2*upperLogPower a b (j+k)) (2*(j+k)+1))+
        ceilDiv (9*upperLogPower a b (j+n)) 4 := by
  induction n generalizing j with
  | zero => simp [upperLogSumFrom]
  | succ n ih =>
    rw [Finset.sum_range_succ',upperLogSumFrom,
      show ceilDiv (upperLogPower a b j*b) logScale=upperLogPower a b (j+1) from rfl,ih]
    simp only [add_zero]
    rw [show j+1+n=j+(n+1) by omega,←add_assoc,add_comm (ceilDiv _ _)]
    congr 1
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [show j+1+k=j+(k+1) by omega]

def normalizedLogBoundsLinear (n a b : ℕ) : ℕ × ℕ :=
  let lo := (a-b)*logScale/(a+b)
  let hi := ceilDiv ((a-b)*logScale) (a+b)
  let loSq := lo*lo/logScale
  let hiSq := ceilDiv (hi*hi) logScale
  (lowerLogSumFrom loSq lo 0 n, upperLogSumFrom hiSq hi 0 n)

theorem normalizedLogBoundsLinear_eq (n a b : ℕ) :
    normalizedLogBoundsLinear n a b=normalizedLogBoundsWithTerms n a b := by
  unfold normalizedLogBoundsLinear normalizedLogBoundsWithTerms
  apply Prod.ext
  · simpa only [Nat.zero_add,lowerLogPower] using lowerLogSumFrom_eq _ _ n 0
  · simpa only [Nat.zero_add,upperLogPower,ceilDiv] using upperLogSumFrom_eq _ _ n 0


end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold

def normalizedLogBounds : ℕ → ℕ → ℕ × ℕ := normalizedLogBoundsLinear 22

theorem normalizedLogBounds_sound (a b : ℕ) (hb : 0<b) (hba : b≤a) (hab : a≤2*b) :
    logScaled (normalizedLogBounds a b).1≤Real.log ((a:ℝ)/b) ∧
      Real.log ((a:ℝ)/b)≤logScaled (normalizedLogBounds a b).2 := by
  unfold normalizedLogBounds
  rw [normalizedLogBoundsLinear_eq]
  exact normalizedLogBoundsWithTerms_sound 22 a b hb hba hab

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


end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold
open Set
theorem rayPoint_mem_same_interval {a b x y : ℝ} {main : Fin 3}
    (hA : a≤1) (hB : 1≤b) (hx : a≤x ∧ x≤b) (hy : a≤y ∧ y≤b) (i : Fin 3) :
    a≤rayPoint main x y i ∧ rayPoint main x y i≤b := by
  fin_cases main <;> fin_cases i <;> first
    | exact ⟨hA,hB⟩
    | exact hx
    | exact hy

end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold
open Set
local notation "qC" => criticalQ
theorem criticalQ_between_one_two : 1<qC ∧ qC<2 := by
  obtain ⟨ha,hb⟩ := criticalQ_rational_bounds
  constructor
  · exact (by norm_num : (1:ℝ)<((39624/25000:ℚ):ℝ)).trans_le ha
  · exact hb.trans_lt (by norm_num)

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

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

theorem taylor_lower_of_derivatives {f df ddf : ℝ → ℝ} {m : ℝ}
    (h₁ : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (df t) t)
    (h₂ : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt df (ddf t) t)
    (hm : ∀ t ∈ Icc (0:ℝ) 1, m≤ddf t) :
    f 0+df 0+m/2≤f 1 := by
  let g := fun t : ℝ => f t-(f 0+df 0*t+(m/2)*t^2)
  let dg := fun t : ℝ => df t-df 0-m*t
  have hZero : (0:ℝ)∈Icc 0 1 := by norm_num
  have hOne : (1:ℝ)∈Icc 0 1 := by norm_num
  have step₁ (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt dg (ddf t-m) t := by
    have H := (((h₂ t ht).sub_const (df 0)).sub ((hasDerivAt_id t).const_mul m))
    convert H using 1 <;> first | rfl | (funext x; rfl) | simp
  have mono₁ : MonotoneOn dg (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => (step₁ t ht).continuousAt.continuousWithinAt)
      (fun t ht => (step₁ t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [(step₁ t (interior_subset ht)).deriv]
    exact sub_nonneg.mpr (hm t (interior_subset ht))
  have step₂ (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt g (dg t) t := by
    have linear := ((hasDerivAt_id t).const_mul (df 0)).const_add (f 0)
    have quadratic := ((hasDerivAt_id t).pow 2).const_mul (m/2)
    convert (h₁ t ht).sub (linear.add quadratic) using 1 <;>
      first | rfl | simp [dg]; ring
  have mono₂ : MonotoneOn g (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => (step₂ t ht).continuousAt.continuousWithinAt)
      (fun t ht => (step₂ t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht' := interior_subset ht
    rw [(step₂ t ht').deriv]
    have H := mono₁ hZero ht' ht'.1
    simpa only [dg,sub_self,mul_zero,sub_zero] using H
  have H := mono₂ hZero hOne zero_le_one
  simpa only [g,mul_zero,zero_pow (by decide : (2:ℕ)≠0),add_zero,sub_self,
    mul_one,one_pow,sub_nonneg] using H

theorem taylor_lower_of_linear_curvature {f df ddf : ℝ → ℝ} {m c : ℝ}
    (h₁ : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (df t) t)
    (h₂ : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt df (ddf t) t)
    (hm : ∀ t ∈ Icc (0:ℝ) 1, m-c*t≤ddf t) :
    f 0+df 0+m/2-c/6≤f 1 := by
  let g := fun t : ℝ => f t+(c/6)*t^3
  let dg := fun t : ℝ => df t+(c/2)*t^2
  have step₁ (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt g (dg t) t := by
    have H := (h₁ t ht).add (((hasDerivAt_id t).pow 3).const_mul (c/6))
    convert H using 1 <;> first | rfl | (norm_num [dg]; ring)
  have step₂ (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt dg (ddf t+c*t) t := by
    have H := (h₂ t ht).add (((hasDerivAt_id t).pow 2).const_mul (c/2))
    convert H using 1 <;> first | rfl | (norm_num; ring)
  have bound (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : m≤ddf t+c*t := by
    linarith only [hm t ht]
  have H := taylor_lower_of_derivatives step₁ step₂ bound
  norm_num [g,dg] at H
  linarith only [H]


end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold
open Set
theorem hasDerivAt_signedMoment_away (q : ℝ) {x : ℝ} (hx : x≠0) :
    HasDerivAt (signedMoment q) ((q-1)*|x|^(q-2)) x := by
  rcases lt_or_gt_of_ne hx with h | h
  · have H := ((Real.hasDerivAt_rpow_const (p:=q-1) (Or.inl (neg_ne_zero.mpr hx))).comp x
      (hasDerivAt_id x).neg).neg
    simp only [Function.comp_apply,id_eq,neg_mul,one_mul,mul_neg,mul_one,neg_neg,
      show q-1-1=q-2 by ring] at H
    rw [abs_of_neg h]
    refine H.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with y hy
    exact if_neg (not_le.mpr hy)
  · have H := Real.hasDerivAt_rpow_const (p:=q-1) (Or.inl hx)
    rw [show q-1-1=q-2 by ring] at H
    rw [abs_of_pos h]
    refine H.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with y hy
    exact if_pos (show (0:ℝ)≤y from hy.le)

noncomputable def momentRayValue {ι : Type*} [Fintype ι] (q : ℝ)
    (w x y : ι → ℝ) (t : ℝ) : ℝ := ∑ i,w i*moment q (x i+t*y i)

noncomputable def momentRaySlope {ι : Type*} [Fintype ι] (q : ℝ)
    (w x y : ι → ℝ) (t : ℝ) : ℝ := ∑ i,w i*(q*signedMoment q (x i+t*y i)*y i)

noncomputable def momentRayCurvature {ι : Type*} [Fintype ι] (q : ℝ)
    (w x y : ι → ℝ) (t : ℝ) : ℝ := ∑ i,w i*|x i+t*y i|^(q-2)*(y i)^2

theorem hasDerivAt_momentRayValue {ι : Type*} [Fintype ι] {q : ℝ} (hq : 1<q)
    (w x y : ι → ℝ) (t : ℝ) :
    HasDerivAt (momentRayValue q w x y) (momentRaySlope q w x y t) t := by
  apply HasDerivAt.fun_sum (u:=Finset.univ)
  intro i _
  have ha : HasDerivAt (fun d : ℝ => x i+d*y i) (y i) t := by
    simpa only [id_eq,one_mul] using (((hasDerivAt_id t).mul_const (y i)).const_add (x i))
  exact ((hasDerivAt_moment hq _).comp t ha).const_mul (w i)

end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold
open Set
theorem signedMoment_lipschitz_separated {q B x y : ℝ} (hq : 1<q) (hq₂ : q≤2) (hB : 0<B)
    (hs : (B≤x ∧ B≤y) ∨ (x≤ -B ∧ y≤ -B)) :
    |signedMoment q y-signedMoment q x|≤(q-1)*B^(q-2)*|y-x| := by
  have positive {x y : ℝ} (hx : B≤x) (hy : B≤y) :
      |y^(q-1)-x^(q-1)|≤(q-1)*B^(q-2)*|y-x| := by
    have he := sub_nonneg.mpr hq.le
    rcases le_total x y with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (hB.le.trans hx) h he)),
        abs_of_nonneg (sub_nonneg.mpr h)]
      exact rpow_sub_upper hq hq₂ hB hx h
    · rw [abs_sub_comm (y^(q-1)),abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (hB.le.trans hy) h he)),
        abs_sub_comm y x,abs_of_nonneg (sub_nonneg.mpr h)]
      exact rpow_sub_upper hq hq₂ hB hy h
  unfold signedMoment
  rcases hs with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · rw [if_pos (hB.le.trans hy),if_pos (hB.le.trans hx)]
    exact positive hx hy
  · have hx₀ : ¬0≤x := not_le.mpr (hx.trans_lt (neg_lt_zero.mpr hB))
    have hy₀ : ¬0≤y := not_le.mpr (hy.trans_lt (neg_lt_zero.mpr hB))
    rw [if_neg hx₀,if_neg hy₀,neg_sub_neg]
    have H := positive (x:= -y) (y:= -x) (le_neg.mp hy) (le_neg.mp hx)
    convert H using 1 <;> first | rfl | ring

end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold
open Set
structure SeamJet where
  value : ℝ
  first : ℝ
  second : ℝ

namespace SeamJet

def const (c : ℝ) : SeamJet := ⟨c,0,0⟩
def affine (a b t : ℝ) : SeamJet := ⟨a+b*t,b,0⟩
def plus (x y : SeamJet) : SeamJet := ⟨x.value+y.value,x.first+y.first,x.second+y.second⟩
def minus (x y : SeamJet) : SeamJet := ⟨x.value-y.value,x.first-y.first,x.second-y.second⟩
def times (x y : SeamJet) : SeamJet :=
  ⟨x.value*y.value,x.first*y.value+x.value*y.first,x.second*y.value+2*x.first*y.first+x.value*y.second⟩

noncomputable def affinePower (q b t : ℝ) : SeamJet :=
  ⟨(1+b*t)^q,q*b*(1+b*t)^(q-1),q*(q-1)*b^2*(1+b*t)^(q-2)⟩

def Correct (f : ℝ → SeamJet) (t : ℝ) : Prop :=
  HasDerivAt (fun s => (f s).value) (f t).first t ∧
    HasDerivAt (fun s => (f s).first) (f t).second t

theorem correct_const (c t : ℝ) : Correct (fun _ => const c) t :=
  ⟨hasDerivAt_const _ _,hasDerivAt_const _ _⟩

theorem correct_affine (a b t : ℝ) : Correct (affine a b) t := by
  refine ⟨?_,hasDerivAt_const _ _⟩
  simpa only [affine,id_eq,mul_one] using ((hasDerivAt_id t).const_mul b).const_add a

theorem Correct.add {f g : ℝ → SeamJet} {t : ℝ} (hf : Correct f t) (hg : Correct g t) :
    Correct (fun s => (f s).plus (g s)) t :=
  ⟨hf.1.add hg.1,hf.2.add hg.2⟩

theorem Correct.sub {f g : ℝ → SeamJet} {t : ℝ} (hf : Correct f t) (hg : Correct g t) :
    Correct (fun s => (f s).minus (g s)) t :=
  ⟨hf.1.sub hg.1,hf.2.sub hg.2⟩

theorem Correct.mul {f g : ℝ → SeamJet} {t : ℝ} (hf : Correct f t) (hg : Correct g t) :
    Correct (fun s => (f s).times (g s)) t := by
  refine ⟨?_,?_⟩
  · exact hf.1.fun_mul hg.1
  · convert (hf.2.fun_mul hg.1).add (hf.1.fun_mul hg.2) using 1 <;> first | rfl | simp only [times]; ring

theorem correct_affinePower {q b t : ℝ} (h : 0<1+b*t) : Correct (affinePower q b) t := by
  have H := (correct_affine 1 b t).1
  refine ⟨?_,?_⟩
  · convert H.rpow_const (Or.inl h.ne') using 1 <;> first | rfl | simp only [affine,affinePower]; ring
  · convert (H.rpow_const (p:=q-1) (Or.inl h.ne')).const_mul (q*b) using 1 <;>
      first | rfl | simp only [affine,affinePower,show q-1-1=q-2 by ring]; ring
end SeamJet
end HlawkaSchatten.Threshold
end

section
open Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

theorem moment_taylor_upper_smooth {q B x d : ℝ} (hq : 1<q) (hq₂ : q≤2) (hB : 0<B)
    (hs : (B≤x ∧ B≤x+d) ∨ (x≤ -B ∧ x+d≤ -B)) :
    moment q (x+d)≤moment q x+q*signedMoment q x*d+
      q*(q-1)/2*B^(q-2)*d^2 := by
  let C := (q-1)*B^(q-2)
  let α := q*signedMoment q x*d
  let β := q*C*d^2/2
  let f := fun t : ℝ => moment q x+α*t+β*t^2-moment q (x+d*t)
  have hC : 0≤C := mul_nonneg (sub_nonneg.mpr hq.le) (Real.rpow_nonneg hB.le _)
  have hq₀ := zero_lt_one.trans hq
  have hder (t : ℝ) : HasDerivAt f
      (q*C*d^2*t-q*d*(signedMoment q (x+d*t)-signedMoment q x)) t := by
    have H := ((hasDerivAt_id t).const_mul α).const_add (moment q x)
    have G := ((hasDerivAt_id t).pow 2).const_mul β
    have J : HasDerivAt (fun t : ℝ => x+d*t) d t := by
      simpa only [id_eq,mul_one] using ((hasDerivAt_id t).const_mul d).const_add x
    have K := (hasDerivAt_moment hq (x+d*t)).comp t J
    convert (H.add G).sub K using 1 <;> first | rfl |
      simp only [id_eq,show 2-1=1 by decide,pow_one,Nat.cast_ofNat,mul_one] <;>
      dsimp [α,β] <;> ring
  have hm : MonotoneOn f (Icc (0:ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t _ => (hder t).continuousAt.continuousWithinAt)
      (fun t _ => (hder t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    obtain ⟨ht₀,ht₁⟩ : t∈Icc (0:ℝ) 1 := interior_subset ht
    have hRepr : x+d*t=(1-t)*x+t*(x+d) := by ring
    have hSep : (B≤x ∧ B≤x+d*t) ∨ (x≤ -B ∧ x+d*t≤ -B) := by
      rcases hs with ⟨hx,hy⟩ | ⟨hx,hy⟩
      · left
        refine ⟨hx,?_⟩
        rw [hRepr]
        have A := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht₁)
        have B := mul_le_mul_of_nonneg_left hy ht₀
        linarith only [A,B]
      · right
        refine ⟨hx,?_⟩
        rw [hRepr]
        have A := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht₁)
        have B := mul_le_mul_of_nonneg_left hy ht₀
        linarith only [A,B]
    have H := signedMoment_lipschitz_separated hq hq₂ hB hSep
    rw [add_sub_cancel_left,abs_mul,abs_of_nonneg ht₀] at H
    let J := signedMoment q (x+d*t)-signedMoment q x
    have E : q*d*J≤q*C*d^2*t := by
      calc
        _ = q*(d*J) := by ring
        _ ≤ q*(|d| * |J|) := mul_le_mul_of_nonneg_left (by rw [←abs_mul]; exact le_abs_self _) hq₀.le
        _ ≤ q*(|d| * (C*(|d| * t))) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left H (abs_nonneg _)) hq₀.le
        _ = q*C*|d|^2*t := by ring
        _ = _ := by rw [sq_abs]
    rw [(hder t).deriv]
    exact sub_nonneg.mpr E
  have H := hm (show (0:ℝ)∈Icc 0 1 by norm_num) (show (1:ℝ)∈Icc 0 1 by norm_num) zero_le_one
  have HH : moment q (x+d)≤moment q x+α+β := by
    simpa only [f,zero_pow (by decide : (2:ℕ)≠0),mul_zero,add_zero,sub_self,
      mul_one,one_pow,sub_nonneg] using H
  dsimp [α,β,C] at HH
  linarith only [HH]


end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold
open Set
noncomputable def seamWeights (ε τ d : ℝ) : Fin 4 → ℝ :=
  ![1/2-d,(1/2+d-ε)*(1-τ),(1/2+d-ε)*τ,ε]

noncomputable def seamCoefficients (D ε τ d : ℝ) : Fin 3 → ℝ :=
  let w := seamWeights ε τ d
  ![w 2+ε-ε*(D*d)*τ,w 1+ε-ε*(D*d)*(1-τ),w 0-ε+ε*(D*d)]

def seamArguments (x : Fin 3 → ℝ) : Fin 4 → ℝ :=
  ![x 2,-x 1,-x 0,x 2-x 0-x 1]

noncomputable def seamGrad (q : ℝ) (w : Fin 4 → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  ∑ i,w i*signedMoment q (seamArguments x i)

noncomputable def seamDefect (q D τ d : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  moment q (x 2-x 0-x 1)+moment q (x 2)-moment q (x 0)-moment q (x 1)-
    D*d*(moment q (x 2)-τ*moment q (x 0)-(1-τ)*moment q (x 1))

noncomputable def shiftedMoment (q : ℝ) (w : Fin 4 → ℝ) (x : Fin 3 → ℝ) (s : ℝ) : ℝ :=
  ∑ i,w i*moment q (seamArguments x i-s)

theorem seamWeights_sum (ε τ d : ℝ) : (∑ i,seamWeights ε τ d i)=1 := by
  rw [Fin.sum_univ_four]
  change 1/2-d+(1/2+d-ε)*(1-τ)+(1/2+d-ε)*τ+ε=1
  ring

theorem seamWeights_nonneg {ε τ d : ℝ} (hε : 0≤ε) (hε₁ : ε≤1/8)
    (hτ : 0≤τ) (hτ₁ : τ≤1) (hd : 0≤d) (hd₁ : d≤1/8) :
    ∀ i,0≤seamWeights ε τ d i := by
  have hm : 0≤1/2+d-ε := by linarith only [hd,hε₁]
  intro i
  fin_cases i
  · change 0≤1/2-d
    linarith only [hd₁]
  · exact mul_nonneg hm (sub_nonneg.mpr hτ₁)
  · exact mul_nonneg hm hτ
  · exact hε

theorem seamCoefficients_sum (D ε τ d : ℝ) : (∑ i,seamCoefficients D ε τ d i)=1 := by
  rw [Fin.sum_univ_three]
  change (1/2+d-ε)*τ+ε-ε*(D*d)*τ+
    ((1/2+d-ε)*(1-τ)+ε-ε*(D*d)*(1-τ))+(1/2-d-ε+ε*(D*d))=1
  ring

theorem seamCoefficients_nonneg {D ε τ d : ℝ} (hD : 0≤D) (hε : 0≤ε) (hε₁ : ε≤1/8)
    (hτ : 0≤τ) (hτ₁ : τ≤1) (hd : 0≤d) (hd₁ : d≤1/8) (hc : D*d≤1) :
    ∀ i,0≤seamCoefficients D ε τ d i := by
  have hw := seamWeights_nonneg hε hε₁ hτ hτ₁ hd hd₁
  have hκ : 0≤D*d := mul_nonneg hD hd
  have h0 : ε*(D*d)≤ε := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hc hε
  have h1 : ε*(D*d)*τ≤ε := mul_le_of_le_one_right (mul_nonneg hε hκ) hτ₁ |>.trans h0
  have h2 : ε*(D*d)*(1-τ)≤ε := mul_le_of_le_one_right (mul_nonneg hε hκ) (by linarith only [hτ]) |>.trans h0
  have h3 : 0≤ε*(D*d) := mul_nonneg hε hκ
  intro i
  fin_cases i
  · change 0≤seamWeights ε τ d 2+ε-ε*(D*d)*τ
    linarith only [hw 2,h1]
  · change 0≤seamWeights ε τ d 1+ε-ε*(D*d)*(1-τ)
    linarith only [hw 1,h2]
  · change 0≤1/2-d-ε+ε*(D*d)
    linarith only [hd₁,hε₁,h3]

theorem seam_shiftedMoment_identity {q : ℝ} (w : Fin 4 → ℝ) (x : Fin 3 → ℝ) (s : ℝ) :
    (∑ i,w i*moment q ((signCenters (x 0) (x 1) (x 2) i-(x 0+x 1-x 2+2*s))/2)) =
      shiftedMoment q w x s := by
  have he (i : Fin 4) :
      (signCenters (x 0) (x 1) (x 2) i-(x 0+x 1-x 2+2*s))/2=seamArguments x i-s := by
    fin_cases i
    · change (x 0+x 1+x 2-(x 0+x 1-x 2+2*s))/2=x 2-s
      ring
    · change (x 0-x 1-x 2-(x 0+x 1-x 2+2*s))/2= -x 1-s
      ring
    · change (-x 0+x 1-x 2-(x 0+x 1-x 2+2*s))/2= -x 0-s
      ring
    · change (-x 0-x 1+x 2-(x 0+x 1-x 2+2*s))/2=x 2-x 0-x 1-s
      ring
  simp_rw [he,shiftedMoment]

theorem seam_unshifted_defect (q D ε τ d : ℝ) (x : Fin 3 → ℝ) :
    shiftedMoment q (seamWeights ε τ d) x 0 -
      (∑ i,seamCoefficients D ε τ d i*moment q (x i))=ε*seamDefect q D τ d x := by
  rw [shiftedMoment,Fin.sum_univ_four,Fin.sum_univ_three]
  simp only [sub_zero]
  change (1/2-d)*moment q (x 2)+(1/2+d-ε)*(1-τ)*moment q (-x 1)+
    (1/2+d-ε)*τ*moment q (-x 0)+ε*moment q (x 2-x 0-x 1)-
    (((1/2+d-ε)*τ+ε-ε*(D*d)*τ)*moment q (x 0)+
    ((1/2+d-ε)*(1-τ)+ε-ε*(D*d)*(1-τ))*moment q (x 1)+
    (1/2-d-ε+ε*(D*d))*moment q (x 2))=_
  simp only [moment_even,seamDefect]
  ring

end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold
open Set
theorem seam_budget_of_shift {q D ε τ d : ℝ} {x : Fin 3 → ℝ} {s : ℝ}
    (h : shiftedMoment q (seamWeights ε τ d) x s≤
      ∑ i,seamCoefficients D ε τ d i*moment q (x i)) :
    RayBudget q (seamWeights ε τ d) (seamCoefficients D ε τ d) x (x 0+x 1-x 2+2*s) := by
  unfold RayBudget
  rw [seam_shiftedMoment_identity]
  exact h

end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold
open Set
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

end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

noncomputable def seamDescentGain (q B : ℝ) : ℝ := q/(q-1)*(1-(1/2)*B^(q-2))

theorem seam_shift_scaled {q B t : ℝ} (hq : 1<q) (hq₂ : q≤2) (hB : 0<B)
    (w : Fin 4 → ℝ) (hw : ∀ i,0≤w i) (hsum : ∑ i,w i=1) (x : Fin 3 → ℝ)
    (hsep : ∀ i,B+|t*seamGrad q w x|≤|seamArguments x i|) :
    ∃ s,shiftedMoment q w x s≤shiftedMoment q w x 0-
      q*t*(1-(q-1)/2*B^(q-2)*t)*seamGrad q w x^2 := by
  let g := seamGrad q w x
  let s := t*g
  let C := q*(q-1)/2*B^(q-2)
  have hRow (i : Fin 4) :
      moment q (seamArguments x i-s)≤moment q (seamArguments x i)-q*signedMoment q (seamArguments x i)*s+C*s^2 := by
    have h : (B≤seamArguments x i ∧ B≤seamArguments x i+(-s)) ∨
        (seamArguments x i≤ -B ∧ seamArguments x i+(-s)≤ -B) := by
      have H : B+|s|≤|seamArguments x i| := hsep i
      rcases le_total (0:ℝ) (seamArguments x i) with hi | hi
      · rw [abs_of_nonneg hi] at H
        exact Or.inl ⟨by linarith only [H,abs_nonneg s],by linarith only [H,le_abs_self s]⟩
      · rw [abs_of_nonpos hi] at H
        exact Or.inr ⟨by linarith only [H,abs_nonneg s],by linarith only [H,neg_le_abs s]⟩
    have H := moment_taylor_upper_smooth hq hq₂ hB h
    simpa only [C,sub_eq_add_neg,mul_neg,neg_sq] using H
  have H := Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (hRow i) (hw i))
  have hId (i : Fin 4) :
      w i*(moment q (seamArguments x i)-q*signedMoment q (seamArguments x i)*s+C*s^2)=
        w i*moment q (seamArguments x i)-(q*s)*(w i*signedMoment q (seamArguments x i))+(C*s^2)*w i := by ring
  simp_rw [hId,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,hsum,mul_one] at H
  have he : -(q*s)*g+C*s^2= -(q*t*(1-(q-1)/2*B^(q-2)*t))*g^2 := by
    dsimp [s,C]
    ring
  refine ⟨s,?_⟩
  rw [show shiftedMoment q w x 0=(∑ i,w i*moment q (seamArguments x i)) by simp [shiftedMoment]]
  change shiftedMoment q w x s≤(∑ i,w i*moment q (seamArguments x i))-(q*s)*g+C*s^2 at H
  change shiftedMoment q w x s≤(∑ i,w i*moment q (seamArguments x i))-q*t*(1-(q-1)/2*B^(q-2)*t)*g^2
  linarith only [H,he]

theorem seam_shift_with_separation {q B : ℝ} (hq : 1<q) (hq₂ : q≤2) (hB : 0<B)
    (w : Fin 4 → ℝ) (hw : ∀ i,0≤w i) (hsum : ∑ i,w i=1) (x : Fin 3 → ℝ)
    (hsep : ∀ i,B+|seamGrad q w x/(q-1)|≤|seamArguments x i|) :
    ∃ s,shiftedMoment q w x s≤shiftedMoment q w x 0-seamDescentGain q B*seamGrad q w x^2 := by
  obtain ⟨s,H⟩ := seam_shift_scaled (t:=1/(q-1)) hq hq₂ hB w hw hsum x (fun i => by
    simpa only [div_eq_mul_inv,one_mul,mul_comm] using hsep i)
  have hg : q*(1/(q-1))*(1-(q-1)/2*B^(q-2)*(1/(q-1)))=seamDescentGain q B := by
    unfold seamDescentGain
    field_simp [sub_ne_zero.mpr hq.ne']
  exact ⟨s,by rwa [hg] at H⟩

theorem seam_budget_paid_by_shift {q D e τ d gain : ℝ} {x : Fin 3 → ℝ}
    (hRaw : e*seamDefect q D τ d x≤gain)
    (h : ∃ s,shiftedMoment q (seamWeights e τ d) x s≤shiftedMoment q (seamWeights e τ d) x 0-gain) :
    ∃ h,RayBudget q (seamWeights e τ d) (seamCoefficients D e τ d) x h := by
  obtain ⟨s,hs⟩ := h
  have h0 := seam_unshifted_defect q D e τ d x
  exact ⟨x 0+x 1-x 2+2*s,seam_budget_of_shift (by linarith only [hs,h0,hRaw])⟩

theorem seam_budget_of_quantitative_defect {q D M e τ d B : ℝ} (hq : 1<q) (hq₂ : q≤2)
    (he : 0≤e) (hB : 0<B) (hW : ∀ i,0≤seamWeights e τ d i)
    (hPay : e*M≤seamDescentGain q B) (x : Fin 3 → ℝ)
    (hSep : ∀ i,B+|seamGrad q (seamWeights e τ d) x/(q-1)|≤|seamArguments x i|)
    (hE : seamDefect q D τ d x≤M*seamGrad q (seamWeights e τ d) x^2) :
    ∃ h,RayBudget q (seamWeights e τ d) (seamCoefficients D e τ d) x h := by
  have H := seam_shift_with_separation hq hq₂ hB _ hW (seamWeights_sum e τ d) x hSep
  have h1 := mul_le_mul_of_nonneg_left hE he
  have h2 := mul_le_mul_of_nonneg_right hPay (sq_nonneg (seamGrad q (seamWeights e τ d) x))
  exact seam_budget_paid_by_shift (by nlinarith only [h1,h2]) H


end HlawkaSchatten.Threshold
end

section
open Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 3000000

private theorem affine_power_base_lower {a R t : ℝ} (ha : |a|≤R) (ht : t∈Icc (0:ℝ) 1) : 1-R≤1+a*t := by
  have H := (mul_le_mul_of_nonneg_right (neg_le.mp (abs_le.mp ha).1) ht.1).trans
    (mul_le_of_le_one_right ((abs_nonneg _).trans ha) ht.2)
  nlinarith only [H]

theorem affine_power_second_remainder {p a R : ℝ} (hp : 0≤p) (hp₁ : p≤1) (ha : |a|≤R) (hR : R<1) :
    |(1+a)^p-(1+p*a)|≤ (p*(1-p)/2)*(1-R)^(p-2)*a^2 := by
  let f (t : ℝ) := (1+a*t)^p
  let df (t : ℝ) := p*a*(1+a*t)^(p-1)
  let ddf (t : ℝ) := p*(p-1)*a^2*(1+a*t)^(p-2)
  let C := p*(1-p)*a^2*(1-R)^(p-2)
  have hB : 0<1-R := sub_pos.mpr hR
  have hJ (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : SeamJet.Correct (SeamJet.affinePower p a) t :=
    SeamJet.correct_affinePower (hB.trans_le (affine_power_base_lower ha ht))
  have hd (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt f (df t) t := (hJ t ht).1
  have hdd (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt df (ddf t) t := (hJ t ht).2
  have hLo (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : -C≤ddf t := by
    have H := Real.rpow_le_rpow_of_nonpos hB (affine_power_base_lower ha ht) (by linarith only [hp₁] : p-2≤0)
    have G := mul_le_mul_of_nonneg_left H (by positivity : 0≤p*(1-p)*a^2)
    dsimp [C,ddf]
    nlinarith only [G]
  have hHi (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : -C≤ -(ddf t) := by
    have hd₀ : ddf t≤0 := by
      dsimp [ddf]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hp (sub_nonpos.mpr hp₁)) (sq_nonneg a))
        (Real.rpow_nonneg (hB.le.trans (affine_power_base_lower ha ht)) _)
    have hC : 0≤C := by dsimp [C]; positivity
    linarith only [hd₀,hC]
  have h₁ := taylor_lower_of_derivatives hd hdd hLo
  have h₂ := taylor_lower_of_derivatives (fun t ht => (hd t ht).neg) (fun t ht => (hdd t ht).neg) hHi
  simp only [f,df,C,Pi.neg_apply,mul_zero,add_zero,Real.one_rpow,mul_one] at h₁ h₂
  exact abs_le.mpr ⟨by nlinarith only [h₁],by nlinarith only [h₂]⟩

theorem affine_power_third_remainder {p a R : ℝ} (hp : 1≤p) (hp₂ : p≤2) (ha : |a|≤R) (hR : R<1) :
    |(1+a)^p-(1+p*a+(p*(p-1)/2)*a^2)|≤
      (p*(p-1)*(2-p)/6)*(1-R)^(p-3)*|a|^3 := by
  let f (t : ℝ) := (1+a*t)^p
  let df (t : ℝ) := p*a*(1+a*t)^(p-1)
  let ddf (t : ℝ) := p*(p-1)*a^2*(1+a*t)^(p-2)
  let dddf (t : ℝ) := p*(p-1)*(p-2)*a^3*(1+a*t)^(p-3)
  let C := p*(p-1)*(2-p)*|a|^3*(1-R)^(p-3)
  have hB : 0<1-R := sub_pos.mpr hR
  have hBase (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : 0<1+a*t := hB.trans_le (affine_power_base_lower ha ht)
  have hJ (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : SeamJet.Correct (SeamJet.affinePower p a) t :=
    SeamJet.correct_affinePower (hBase t ht)
  have hd (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt f (df t) t := (hJ t ht).1
  have hdd (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt df (ddf t) t := (hJ t ht).2
  have hddd (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt ddf (dddf t) t := by
    have H := ((SeamJet.correct_affinePower (q:=p-2) (hBase t ht)).1).const_mul (p*(p-1)*a^2)
    convert H using 1 <;> first | rfl | (simp only [dddf,SeamJet.affinePower,show p-2-1=p-3 by ring]; ring)
  have hBound (t : ℝ) (ht : t∈Ico (0:ℝ) 1) : ‖dddf t‖≤C := by
    have hQ : 0≤p := zero_le_one.trans hp
    have h₁ : 0≤p-1 := sub_nonneg.mpr hp
    have h₂ : p-2≤0 := sub_nonpos.mpr hp₂
    have h₃ : p-3≤0 := by linarith only [hp₂]
    rw [Real.norm_eq_abs]
    dsimp [dddf,C]
    rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg hQ,abs_of_nonneg h₁,abs_of_nonpos h₂,
      abs_pow,abs_of_nonneg (Real.rpow_nonneg (hBase t (Ico_subset_Icc_self ht)).le _),neg_sub]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hB (affine_power_base_lower ha (Ico_subset_Icc_self ht)) h₃) (by positivity)
  have hDD (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : |ddf t-ddf 0|≤C*t := by
    simpa only [Real.norm_eq_abs,sub_zero] using
      norm_image_sub_le_of_norm_deriv_le_segment' (fun t ht => (hddd t ht).hasDerivWithinAt) hBound t ht
  have H₁ := taylor_lower_of_linear_curvature hd hdd (m:=ddf 0) (c:=C)
    (fun t ht => by linarith only [(abs_le.mp (hDD t ht)).1])
  have H₂ := taylor_lower_of_linear_curvature (fun t ht => (hd t ht).neg) (fun t ht => (hdd t ht).neg)
    (m:= -(ddf 0)) (c:=C) (fun t ht => by linarith only [(abs_le.mp (hDD t ht)).2])
  simp only [f,df,ddf,C,Pi.neg_apply,mul_zero,add_zero,Real.one_rpow,mul_one] at H₁ H₂
  exact abs_le.mpr ⟨by nlinarith only [H₁],by nlinarith only [H₂]⟩


end HlawkaSchatten.Threshold
end

section
open Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 7000000

def seamQuantRay (τ k v : ℝ) : Fin 3 → ℝ := ![1+(1-τ)*k,1-τ*k,1+v]

noncomputable def seamCubicCap (q A : ℝ) : ℝ := q*(q-1)*(2-q)/(6*(1-A)^(3-q))
noncomputable def seamQuadraticCap (q s : ℝ) : ℝ := q*(q-1)/(2*(1-s)^(2-q))

private theorem affine_power_tangent {p a : ℝ} (hp : 1≤p) (ha : -1<a) : 1+p*a≤(1+a)^p := by
  have h (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : 0<1+a*t := by
    by_cases hA : 0≤a
    · have hProd := mul_nonneg hA ht.1
      linarith only [hProd]
    · have hProd := mul_le_mul_of_nonpos_left ht.2 (le_of_not_ge hA)
      linarith only [hProd,ha]
  have J (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :=
    SeamJet.correct_affinePower (q:=p) (b:=a) (h t ht)
  have H := taylor_lower_of_derivatives (fun t ht => (J t ht).1) (fun t ht => (J t ht).2)
    (m:=0) (by
      intro t ht
      exact mul_nonneg (mul_nonneg (mul_nonneg (zero_le_one.trans hp) (sub_nonneg.mpr hp)) (sq_nonneg a))
        (Real.rpow_nonneg (h t ht).le _))
  simpa only [SeamJet.affinePower,Real.one_rpow,mul_zero,add_zero,mul_one,zero_div] using H

private theorem seam_cubic_remainder {q a A : ℝ} (hq : 1≤q) (hq₂ : q≤2) (ha : |a|≤A) (hA : A<1) :
    |(1+a)^q-(1+q*a+(q*(q-1)/2)*a^2)|≤seamCubicCap q A*|a|^3 := by
  have H := affine_power_third_remainder hq hq₂ ha hA
  rw [show q-3 = -(3-q) by ring,Real.rpow_neg (sub_nonneg.mpr hA.le)] at H
  convert H using 1 <;> unfold seamCubicCap <;> ring

theorem seam_raw_defect_bound {q s Z T P D d δ τ k v : ℝ} (hq : 1<q) (hq₂ : q≤2)
    (hτ₀ : 0≤τ) (hτ₁ : τ≤1) (hZ : |1-2*τ|≤Z) (hT : 0<T) (hT' : T≤τ*(1-τ)) (hP : τ*(1-τ)≤P)
    (hD : 0≤D) (hd : 0≤d) (hdδ : d≤δ) (hk : |k|≤s) (hv : |v|≤s) (hA : (1+Z)*s<1) :
    let cubic := seamCubicCap q ((1+Z)*s)
    let C := q*(q-1)*(1+Z^2/(2*T))+cubic*s*(2*(1+Z)+1)
    let K := q*(q-1)*T/2-cubic*s*(2*(1+Z)*Z^2+1)-D*δ*seamQuadraticCap q s*P
    seamDefect q D τ d (seamQuantRay τ k v)≤C*v^2-K*k^2-(D*q)*d*v := by
  let z := 1-2*τ
  let a := (1-τ)*k
  let b := -τ*k
  let c := z*k-v
  let A := (1+Z)*s
  let Cub := seamCubicCap q A
  let Qd := seamQuadraticCap q s
  change A<1 at hA
  have hs : 0≤s := (abs_nonneg _).trans hk
  have hZ₀ : 0≤Z := (abs_nonneg _).trans hZ
  have hsa : s≤A := le_mul_of_one_le_left hs (by linarith only [hZ₀])
  have hs₁ := hsa.trans_lt hA
  have hsA : |a|≤s := by
    dsimp only [a]
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hτ₁)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [hτ₀])).trans hk
  have hsB : |b|≤s := by
    dsimp only [b]
    rw [abs_mul,abs_neg,abs_of_nonneg hτ₀]
    exact (mul_le_of_le_one_left (abs_nonneg _) hτ₁).trans hk
  have hsC : |c|≤A := by
    have h := abs_sub_le (z*k) 0 v
    simp only [sub_zero,zero_sub,abs_neg] at h
    apply h.trans
    rw [abs_mul]
    have H := mul_le_mul hZ hk (abs_nonneg _) hZ₀
    dsimp [A]
    linarith only [H,hv]
  have hp {u : ℝ} (hu : |u|≤A) : 0<1+u := by linarith only [(abs_le.mp hu).1,hA]
  have Hq : 0≤Cub := by dsimp [Cub,seamCubicCap]; positivity
  have HQ : 0≤Qd := by dsimp [Qd,seamQuadraticCap]; positivity
  have hP₀ : 0≤P := (mul_nonneg hτ₀ (sub_nonneg.mpr hτ₁)).trans hP
  have hΔ : 0≤δ := hd.trans hdδ
  have hexp := fun a ha => abs_le.mp (seam_cubic_remainder (a:=a) hq.le hq₂ ha hA)
  have hqA := (hexp a (hsA.trans hsa)).1
  have hqB := (hexp b (hsB.trans hsa)).1
  have hqV := (hexp v (hv.trans hsa)).2
  have hqC := (hexp c hsC).2
  have cubic (x B : ℝ) (hx : |x|≤B) : |x|^3≤B*x^2 := by
    calc
      _ = |x| * x^2 := by rw [←sq_abs x]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hx (sq_nonneg _)
  have c₂ : c^2≤2*(Z^2*k^2+v^2) := by
    have hZsq : z^2≤Z^2 := sq_le_sq.mpr (by simpa only [abs_of_nonneg hZ₀,z] using hZ)
    have hsq := mul_le_mul_of_nonneg_right hZsq (sq_nonneg k)
    dsimp [c]
    nlinarith only [hsq,sq_nonneg (z*k+v)]
  have c₃ := (cubic c A hsC).trans (mul_le_mul_of_nonneg_left c₂ (hs.trans hsa))
  have tails : |a|^3+|b|^3≤s*k^2 := by
    have h := (add_le_add (cubic a s hsA) (cubic b s hsB)).trans_eq (by ring : _=s*(a^2+b^2))
    have H := mul_nonneg (mul_nonneg hτ₀ (sub_nonneg.mpr hτ₁)) (sq_nonneg k)
    have H₂ := mul_nonneg hs H
    dsimp [a,b] at h H₂
    nlinarith only [h,H₂]
  have cubicSum : |c|^3+|v|^3+|a|^3+|b|^3≤
      s*(2*(1+Z)+1)*v^2+s*(2*(1+Z)*Z^2+1)*k^2 := by
    dsimp [A] at c₃
    nlinarith only [c₃,cubic v s hv,tails]
  have cross : -z*v*k≤(Z^2/(2*T))*v^2+(T/2)*k^2 := by
    have hX : z^2≤Z^2 := sq_le_sq.mpr (by simpa only [abs_of_nonneg hZ₀,z] using hZ)
    have hTerm := mul_le_mul_of_nonneg_right hX (sq_nonneg v)
    refine le_of_mul_le_mul_left ?_ (show 0<2*T by positivity)
    rw [show 2*T*((Z^2/(2*T))*v^2+(T/2)*k^2)=Z^2*v^2+T^2*k^2 by field_simp [hT.ne'] <;> ring]
    nlinarith only [hTerm,sq_nonneg (z*v+T*k)]
  have hpairs : (1+c)^q+(1+v)^q-(1+a)^q-(1+b)^q≤
      (q*(q-1)*(1+Z^2/(2*T))+Cub*s*(2*(1+Z)+1))*v^2-
      (q*(q-1)*T/2-Cub*s*(2*(1+Z)*Z^2+1))*k^2 := by
    have hquadratic : (q*(q-1)/2)*(c^2+v^2-a^2-b^2)=q*(q-1)*(v^2-z*v*k-τ*(1-τ)*k^2) := by
      dsimp [a,b,c,z]
      ring
    have hlinear : c+v-a-b=0 := by dsimp [a,b,c,z]; ring
    have hlin : q*(c+v-a-b)=0 := by rw [hlinear,mul_zero]
    have H := mul_le_mul_of_nonneg_left cubicSum Hq
    have G := mul_le_mul_of_nonneg_left cross (by positivity : 0≤q*(q-1))
    have J := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hT' (sq_nonneg k)) (by positivity : 0≤q*(q-1))
    change -(Cub*|a|^3)≤_ at hqA
    change -(Cub*|b|^3)≤_ at hqB
    change _≤Cub*|v|^3 at hqV
    change _≤Cub*|c|^3 at hqC
    nlinarith only [hqA,hqB,hqV,hqC,H,G,J,hquadratic,hlin]
  have tailQuadratic (x : ℝ) (hx : |x|≤s) : (1+x)^q≤1+q*x+Qd*x^2 := by
    have H := moment_taylor_upper_smooth (x:=1) (d:=x) hq hq₂ (sub_pos.mpr hs₁)
      (Or.inl ⟨by linarith only [hs],by linarith only [(abs_le.mp hx).1]⟩)
    simp only [signedMoment,if_pos zero_le_one,Real.one_rpow,mul_one,moment,abs_one,
      abs_of_pos (hp (hx.trans hsa))] at H
    rw [show q-2 = -(2-q) by ring,Real.rpow_neg (sub_nonneg.mpr hs₁.le)] at H
    convert H using 1 <;> unfold Qd seamQuadraticCap <;> simp only [div_eq_mul_inv,mul_inv_rev] <;> ring
  have hBracket : q*v-Qd*(τ*(1-τ))*k^2 ≤ (1+v)^q-τ*(1+a)^q-(1-τ)*(1+b)^q := by
    have hV := affine_power_tangent hq.le (show -1<v by linarith only [hp (hv.trans hsa)])
    have hA' := mul_le_mul_of_nonneg_left (tailQuadratic a hsA) hτ₀
    have hB' := mul_le_mul_of_nonneg_left (tailQuadratic b hsB) (sub_nonneg.mpr hτ₁)
    dsimp [a,b] at hA' hB' ⊢
    nlinarith only [hA',hB',hV]
  have hCorr := mul_le_mul_of_nonneg_left hBracket (mul_nonneg hD hd)
  have hSmall := mul_le_mul (mul_le_mul_of_nonneg_left hdδ hD) hP (mul_nonneg hτ₀ (sub_nonneg.mpr hτ₁)) (mul_nonneg hD hΔ)
  have hErr := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hSmall HQ) (sq_nonneg k)
  dsimp only [seamDefect,seamQuantRay]
  change moment q ((1+v)-(1+a)-(1-τ*k))+moment q (1+v)-moment q (1+a)-moment q (1-τ*k)-
      D*d*(moment q (1+v)-τ*moment q (1+a)-(1-τ)*moment q (1-τ*k))≤_
  rw [show 1-τ*k=1+b by dsimp [b]; ring]
  rw [show (1+v)-(1+a)-(1+b)= -(1+c) by dsimp [a,b,c,z]; ring,moment_even]
  simp only [moment,abs_of_pos (hp hsC),abs_of_pos (hp (hv.trans hsa)),abs_of_pos (hp (hsA.trans hsa)),
    abs_of_pos (hp (hsB.trans hsa))]
  change _≤(q*(q-1)*(1+Z^2/(2*T))+Cub*s*(2*(1+Z)+1))*v^2-
    (q*(q-1)*T/2-Cub*s*(2*(1+Z)*Z^2+1)-D*δ*Qd*P)*k^2-(D*q)*d*v
  nlinarith only [hpairs,hCorr,hErr]


end HlawkaSchatten.Threshold
end

section
open Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 6000000

private theorem seam_rpow_secant {q l u x y : ℝ} (hq : 1<q) (hq₂ : q≤2) (hl : 0<l)
    (hx : x∈Icc l u) (hy : y∈Icc l u) :
    ∃ A∈Icc ((q-1)*u^(q-2)) ((q-1)*l^(q-2)), y^(q-1)-x^(q-1)=A*(y-x) := by
  have bound {a b : ℝ} (ha : a∈Icc l u) (hb : b∈Icc l u) (hab : a<b) :
      ∃ A∈Icc ((q-1)*u^(q-2)) ((q-1)*l^(q-2)), b^(q-1)-a^(q-1)=A*(b-a) := by
    let A := (b^(q-1)-a^(q-1))/(b-a)
    have hAB := sub_pos.mpr hab
    have hU : 0<u := hl.trans_le (ha.1.trans ha.2)
    refine ⟨A,⟨?_,?_⟩,(div_mul_cancel₀ _ hAB.ne').symm⟩
    · apply (le_div_iff₀ hAB).2
      have H := signedMoment_sub_lower hq hq₂ hU
        (show -u≤a by linarith only [hU,hl,ha.1]) hb.2 hab.le
      simpa only [signedMoment,if_pos (hl.le.trans ha.1),if_pos (hl.le.trans hb.1)] using H
    · exact (div_le_iff₀ hAB).2 (rpow_sub_upper hq hq₂ hl ha.1 hab.le)
  rcases lt_trichotomy x y with h | h | h
  · exact bound hx hy h
  · subst y
    have h := Real.rpow_le_rpow_of_nonpos hl (hx.1.trans hx.2) (sub_nonpos.mpr hq₂)
    exact ⟨_,⟨le_rfl,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hq.le)⟩,by ring⟩
  · obtain ⟨A,hA,hAB⟩ := bound hy hx h
    exact ⟨A,hA,by linarith only [hAB]⟩

noncomputable def seamNoiseCap (q s Z P δ E : ℝ) : ℝ :=
  E*(q-1)*Z + (q-1)*(2-q)/(2*(1-s)^(3-q))*((1/2+δ)*P+E*Z^2)*s

private theorem seam_grad_quantRay_formula {q e τ d k v : ℝ}
    (ha : 0<1+(1-τ)*k) (hb : 0<1-τ*k) (hc : 0<1+v) (hr : 0<1+((1-2*τ)*k-v)) :
    seamGrad q (seamWeights e τ d) (seamQuantRay τ k v) =
      (1/2-d)*(1+v)^(q-1)-(1/2+d-e)*(τ*(1+(1-τ)*k)^(q-1)+(1-τ)*(1-τ*k)^(q-1))-
        e*(1+((1-2*τ)*k-v))^(q-1) := by
  rw [seamGrad,Fin.sum_univ_four]
  change (1/2-d)*signedMoment q (1+v)+(1/2+d-e)*(1-τ)*signedMoment q (-(1-τ*k))+
      (1/2+d-e)*τ*signedMoment q (-(1+(1-τ)*k))+
      e*signedMoment q ((1+v)-(1+(1-τ)*k)-(1-τ*k))=_
  rw [show (1+v)-(1+(1-τ)*k)-(1-τ*k)= -(1+((1-2*τ)*k-v)) by ring]
  have neg (x : ℝ) (hx : 0<x) : signedMoment q (-x)= -(x^(q-1)) := by
    rw [signedMoment,if_neg (not_le.mpr (neg_neg_of_pos hx)),neg_neg]
  rw [neg _ ha,neg _ hb,neg _ hr]
  simp only [signedMoment,if_pos hc.le]
  ring

theorem seam_grad_quantRay_secant {q s Z P δ E e τ d k v : ℝ} (hq : 1<q) (hq₂ : q≤2)
    (hτ₀ : 0≤τ) (hτ₁ : τ≤1) (hZ : |1-2*τ|≤Z) (hZ₁ : Z≤1) (hP : τ*(1-τ)≤P)
    (hd : 0≤d) (hdδ : d≤δ) (hδ : δ≤1/2) (he : 0≤e) (heE : e≤E) (hE : E≤1/2)
    (hk : |k|≤s) (hv : |v|≤s) (hR : (1+Z)*s<1) :
    let A := (1+Z)*s
    ∃ L n : ℝ,
      (1/2-δ)*(q-1)*(1+A)^(q-2)≤L ∧ L≤(1/2+E)*(q-1)*(1-A)^(q-2) ∧
      |n|≤seamNoiseCap q s Z P δ E*|k| ∧
      seamGrad q (seamWeights e τ d) (seamQuantRay τ k v)= -2*d+L*v+n := by
  let z := 1-2*τ
  let a := (1-τ)*k
  let b := -τ*k
  let c := z*k
  let A := (1+Z)*s
  let r := q-1
  let B := r*(2-q)/(2*(1-s)^(3-q))
  let m := 1/2+d-e
  change A<1 at hR
  have hr : 0≤r := sub_nonneg.mpr hq.le
  have hm : 0≤m := by dsimp [m]; linarith only [hd,heE,hE]
  have hm' : m≤1/2+δ := by dsimp [m]; linarith only [hdδ,he]
  have hs : 0≤s := (abs_nonneg _).trans hk
  have hZ₀ : 0≤Z := (abs_nonneg _).trans hZ
  have hsa : s≤A := le_mul_of_one_le_left hs (by linarith only [hZ₀])
  have hs₁ := hsa.trans_lt hR
  have ha : |a|≤s := by
    dsimp only [a]
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hτ₁)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [hτ₀])).trans hk
  have hb : |b|≤s := by
    dsimp only [b]
    rw [abs_mul,abs_neg,abs_of_nonneg hτ₀]
    exact (mul_le_of_le_one_left (abs_nonneg _) hτ₁).trans hk
  have hc : |c|≤Z*|k| := by
    dsimp only [c]
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hZ (abs_nonneg _)
  have hcS : |c|≤s := hc.trans ((mul_le_of_le_one_left (abs_nonneg _) hZ₁).trans hk)
  have hcv : |c-v|≤A := by
    have H := abs_sub_le c 0 v
    simp only [sub_zero,zero_sub,abs_neg] at H
    apply H.trans
    have h := hc.trans (mul_le_mul_of_nonneg_left hk hZ₀)
    dsimp [A]
    linarith only [h,hv]
  have interval {x : ℝ} (hx : |x|≤A) : 1+x∈Icc (1-A) (1+A) := by
    obtain ⟨l,u⟩ := abs_le.mp hx
    exact ⟨by linarith only [l],by linarith only [u]⟩
  have hB : 0<1-A := sub_pos.mpr hR
  have positive {x : ℝ} (hx : |x|≤A) : 0<1+x := hB.trans_le (interval hx).1
  have h0 : |(0:ℝ)|≤A := by rw [abs_zero]; exact hs.trans hsa
  obtain ⟨L₁,hL₁,hsec₁⟩ := seam_rpow_secant hq hq₂ hB (interval h0)
    (interval (hv.trans hsa))
  obtain ⟨L₂,hL₂,hsec₂⟩ := seam_rpow_secant hq hq₂ hB (interval hcv) (interval (hcS.trans hsa))
  let L := (1/2-d)*L₁+e*L₂
  have hlower := Real.rpow_nonneg (by linarith only [hs,hsa] : 0≤1+A) (q-2)
  have hupper := Real.rpow_nonneg hB.le (q-2)
  have hL₂₀ : 0≤L₂ := (mul_nonneg hr hlower).trans hL₂.1
  have hD : 0≤1/2-d := sub_nonneg.mpr (hdδ.trans hδ)
  have hAlo : (1/2-δ)*(q-1)*(1+A)^(q-2)≤L := by
    have H := mul_le_mul (show 1/2-δ≤1/2-d by linarith only [hdδ]) hL₁.1 (mul_nonneg hr hlower) hD
    have J := mul_nonneg he hL₂₀
    dsimp [L]
    nlinarith only [H,J]
  have hAhi : L≤(1/2+E)*(q-1)*(1-A)^(q-2) := by
    have H := add_le_add (mul_le_mul_of_nonneg_left hL₁.2 hD) (mul_le_mul_of_nonneg_left hL₂.2 he)
    have J := mul_le_mul_of_nonneg_right (show 1/2-d+e≤1/2+E by linarith only [hd,heE]) (mul_nonneg hr hupper)
    dsimp [L]
    nlinarith only [H,J]
  let err (x : ℝ) := (1+x)^r-(1+r*x)
  have herr (x : ℝ) (hx : |x|≤s) : |err x|≤B*x^2 := by
    have H := affine_power_second_remainder hr (show r≤1 by dsimp [r]; linarith only [hq₂]) hx hs₁
    rw [show r-2 = -(3-q) by dsimp [r]; ring,Real.rpow_neg (sub_nonneg.mpr hs₁.le)] at H
    convert H using 1 <;> dsimp [err,B,r] <;> simp only [div_eq_mul_inv,mul_inv_rev] <;> ring
  let n := -m*(τ*err a+(1-τ)*err b)-e*(r*c+err c)
  have hB₀ : 0≤B := by dsimp [B]; positivity
  have hTail : |τ*err a+(1-τ)*err b|≤B*(τ*(1-τ))*k^2 := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg hτ₀,abs_of_nonneg (sub_nonneg.mpr hτ₁)]
    have H := add_le_add (mul_le_mul_of_nonneg_left (herr a ha) hτ₀)
      (mul_le_mul_of_nonneg_left (herr b hb) (sub_nonneg.mpr hτ₁))
    exact H.trans_eq (by dsimp [a,b]; ring)
  have hMoment : |r*c+err c|≤r*Z*|k|+B*Z^2*k^2 := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg hr]
    have J : c^2≤Z^2*k^2 := by rw [←mul_pow]; exact sq_le_sq.mpr (by simpa [abs_mul,abs_of_nonneg hZ₀] using hc)
    have H := add_le_add (mul_le_mul_of_nonneg_left hc hr)
      ((herr c hcS).trans (mul_le_mul_of_nonneg_left J hB₀))
    exact H.trans_eq (by ring)
  have hN : |n|≤seamNoiseCap q s Z P δ E*|k| := by
    dsimp only [n]
    have H₀ := abs_sub_le (-m*(τ*err a+(1-τ)*err b)) 0 (e*(r*c+err c))
    simp only [sub_zero,zero_sub,abs_neg] at H₀
    apply H₀.trans
    rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg hm,abs_of_nonneg he]
    have hp : 0≤τ*(1-τ) := mul_nonneg hτ₀ (sub_nonneg.mpr hτ₁)
    have pTail : 0≤B*(τ*(1-τ))*k^2 := by positivity
    have pMoment : 0≤r*Z*|k|+B*Z^2*k^2 := by positivity
    have hM := mul_le_mul hm' hTail (abs_nonneg _) (hm.trans hm')
    have hE' := mul_le_mul heE hMoment (abs_nonneg _) (he.trans heE)
    have hP' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP hB₀) (sq_nonneg k)
    have H := add_le_add (hM.trans (mul_le_mul_of_nonneg_left hP' (hm.trans hm')))
      hE'
    refine H.trans ?_
    have hK : k^2≤s*|k| := by rw [←sq_abs k,pow_two]; exact mul_le_mul_of_nonneg_right hk (abs_nonneg _)
    have hcoeff : 0≤B*((1/2+δ)*P+E*Z^2) := by
      have hP₀ := hp.trans hP
      have hδ₀ := hd.trans hdδ
      have hE₀ := he.trans heE
      positivity
    have J := mul_le_mul_of_nonneg_left hK hcoeff
    dsimp [seamNoiseCap,B,r] at J ⊢
    nlinarith only [J]
  refine ⟨L,n,hAlo,hAhi,hN,?_⟩
  have hb' : 1-τ*k=1+b := by dsimp [b]; ring
  rw [seam_grad_quantRay_formula (positive (ha.trans hsa)) (by rw [hb']; exact positive (hb.trans hsa))
    (positive (hv.trans hsa)) (positive hcv),hb']
  change (1+v)^r-(1+0)^r=L₁*((1+v)-(1+0)) at hsec₁
  change (1+c)^r-(1+(c-v))^r=L₂*((1+c)-(1+(c-v))) at hsec₂
  simp only [add_zero,Real.one_rpow] at hsec₁
  rw [show (1+c)-(1+(c-v))=v by ring] at hsec₂
  have H₁ := congrArg (fun z : ℝ => (1/2-d)*z) hsec₁
  have H₂ := congrArg (fun z : ℝ => e*z) hsec₂
  dsimp [L,n,err,m,a,b,c,z,r] at H₁ H₂ ⊢
  nlinarith only [H₁,H₂]


end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold

set_option autoImplicit false

theorem seam_quadratic_defect_le_gradient {A A₀ T C K U L X N M d v k n g defect : ℝ}
    (hA₀ : 0<A₀) (hA : A₀≤A) (hL : 0<L) (hN : 0≤N) (hM : 0≤M)
    (hg : g= -2*d+A*v+n) (hn : |n|≤N*|k|)
    (hdef : defect≤C*v^2-K*k^2-T*d*v)
    (hDrop : C*(2/A)^2-T*(2/A)≤ -L) (hCross : |2*C*(2/A)-T|≤X)
    (hU : C+X^2/(2*L)≤U) (hGain : 2*U≤M*A₀^2) (hTail : M*N^2≤K) :
    defect≤M*g^2 := by
  let r := 2/A
  let u := v-r*d
  let B := 2*C*r-T
  have hA' : 0<A := hA₀.trans_le hA
  have hr : A*r=2 := by dsimp [r]; field_simp [hA'.ne']
  have hu : A*u=g-n := by
    calc
      A*u = A*v-(A*r)*d := by dsimp [u]; ring
      _ = _ := by rw [hr,hg]; ring
  have hIdentity : C*v^2-T*d*v = C*u^2+B*d*u+(C*r^2-T*r)*d^2 := by
    unfold u B
    ring
  have hYoung : B*d*u≤(L/2)*d^2+B^2/(2*L)*u^2 := by
    apply le_of_mul_le_mul_left (a:=2*L) ?_ (mul_pos (by norm_num) hL)
    rw [show 2*L*((L/2)*d^2+B^2/(2*L)*u^2)=L^2*d^2+B^2*u^2 by field_simp [hL.ne'] <;> ring]
    nlinarith only [sq_nonneg (L*d-B*u)]
  have hB : B^2≤X^2 := by
    have hX : 0≤X := (abs_nonneg _).trans hCross
    exact sq_le_sq.mpr (by simpa only [abs_of_nonneg hX,B,r] using hCross)
  have hC : C*v^2-T*d*v≤U*u^2 := by
    have hBDiv := div_le_div_of_nonneg_right hB (by positivity : 0≤2*L)
    have hB' : C+B^2/(2*L)≤C+X^2/(2*L) := by gcongr
    have hx := mul_le_mul_of_nonneg_right (hB'.trans hU) (sq_nonneg u)
    have hy := mul_le_mul_of_nonneg_right hDrop (sq_nonneg d)
    have hz := mul_nonneg hL.le (sq_nonneg d)
    change (C*r^2-T*r)*d^2≤_ at hy
    rw [hIdentity]
    nlinarith only [hYoung,hx,hy,hz]
  have hA2 := pow_le_pow_left₀ hA₀.le hA 2
  have hG : A₀^2*u^2≤(g-n)^2 := by
    calc
      _ ≤ A^2*u^2 := mul_le_mul_of_nonneg_right hA2 (sq_nonneg u)
      _ = _ := by rw [←mul_pow,hu]
  have hG' : (g-n)^2≤2*(g^2+n^2) := by nlinarith only [sq_nonneg (g+n)]
  have hU' : U*u^2≤M*(g^2+n^2) := by
    have H₁ := mul_le_mul_of_nonneg_right hGain (sq_nonneg u)
    have H₂ := mul_le_mul_of_nonneg_left (hG.trans hG') hM
    nlinarith only [H₁,H₂]
  have hn' : n^2≤N^2*k^2 := by
    rw [←mul_pow]
    exact sq_le_sq.mpr (by simpa only [abs_mul,abs_of_nonneg hN] using hn)
  have hTail' : M*n^2≤K*k^2 := by
    calc
      _ ≤ M*(N^2*k^2) := mul_le_mul_of_nonneg_left hn' hM
      _ = (M*N^2)*k^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hTail (sq_nonneg k)
  nlinarith only [hdef,hC,hU',hTail']


end HlawkaSchatten.Threshold
end

section
open Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 8000000

structure SeamDiagonalCaps where
  defectAbove : ℝ
  defectBelow : ℝ
  slopeLo : ℝ
  slopeHi : ℝ
  noise : ℝ
  separation : ℝ
  loss : ℝ
  cross : ℝ
  enlarged : ℝ
  gain : ℝ

structure SeamDiagonalCaps.Valid (C : SeamDiagonalCaps) (q D δ E s Z T P : ℝ) : Prop where
  aboveNonneg : 0≤C.defectAbove
  slopePos : 0<C.slopeLo
  slopeOrder : C.slopeLo≤C.slopeHi
  noiseNonneg : 0≤C.noise
  gainNonneg : 0≤C.gain
  lossPos : 0<C.loss
  sepPos : 0<C.separation
  shape : (1+Z)*s<1
  rawAbove : q*(q-1)*(1+Z^2/(2*T))+seamCubicCap q ((1+Z)*s)*s*(2*(1+Z)+1)≤C.defectAbove
  rawBelow : C.defectBelow≤q*(q-1)*T/2-seamCubicCap q ((1+Z)*s)*s*(2*(1+Z)*Z^2+1)-
    D*δ*seamQuadraticCap q s*P
  slopeBelow : C.slopeLo≤(1/2-δ)*(q-1)*(1+(1+Z)*s)^(q-2)
  slopeAbove : (1/2+E)*(q-1)*(1-(1+Z)*s)^(q-2)≤C.slopeHi
  noiseAbove : seamNoiseCap q s Z P δ E≤C.noise
  lossLo : C.defectAbove*(2/C.slopeHi)^2-(D*q)*(2/C.slopeHi)≤ -C.loss
  lossHi : C.defectAbove*(2/C.slopeLo)^2-(D*q)*(2/C.slopeLo)≤ -C.loss
  crossLo : |2*C.defectAbove*(2/C.slopeHi)-(D*q)|≤C.cross
  crossHi : |2*C.defectAbove*(2/C.slopeLo)-(D*q)|≤C.cross
  completeSq : C.defectAbove+C.cross^2/(2*C.loss)≤C.enlarged
  gradientSq : 2*C.enlarged≤C.gain*C.slopeLo^2
  noiseSq : C.gain*C.noise^2≤C.defectBelow
  moveSpace : C.separation+(2*δ+C.slopeHi*s+C.noise*s)/(q-1)≤1-(1+Z)*s
  moveGain : E*C.gain≤seamDescentGain q C.separation

private theorem seam_diag_interpolate {C T a b x L X : ℝ} (hC : 0≤C) (ha : a≤x) (hb : x≤b)
    (ha' : C*a^2-T*a≤ -L) (hb' : C*b^2-T*b≤ -L)
    (ha'' : |2*C*a-T|≤X) (hb'' : |2*C*b-T|≤X) :
    C*x^2-T*x≤ -L ∧ |2*C*x-T|≤X := by
  obtain ⟨θ,hθ,hθ',rfl⟩ := exists_blend ha hb
  have hθc := sub_nonneg.mpr hθ'
  constructor
  · have H := add_le_add (mul_le_mul_of_nonneg_left ha' hθ) (mul_le_mul_of_nonneg_left hb' hθc)
    have G := mul_nonneg (mul_nonneg (mul_nonneg hC hθ) hθc) (sq_nonneg (b-a))
    nlinarith only [H,G]
  · rw [show 2*C*(θ*a+(1-θ)*b)-T=θ*(2*C*a-T)+(1-θ)*(2*C*b-T) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg hθ,abs_of_nonneg hθc]
    have H := add_le_add (mul_le_mul_of_nonneg_left ha'' hθ) (mul_le_mul_of_nonneg_left hb'' hθc)
    linarith only [H]

private theorem seam_quantRay_arguments_lower {τ k v Z s : ℝ} (hτ₀ : 0≤τ) (hτ₁ : τ≤1)
    (hk : |k|≤s) (hv : |v|≤s) (hZ : |1-2*τ|≤Z) (i : Fin 4) :
    1-(1+Z)*s≤|seamArguments (seamQuantRay τ k v) i| := by
  have hs := (abs_nonneg _).trans hk
  have hz : 0≤Z := (abs_nonneg _).trans hZ
  have hS : s≤(1+Z)*s := le_mul_of_one_le_left hs (by linarith only [hz])
  have lower {u : ℝ} (h : |u|≤(1+Z)*s) : 1-(1+Z)*s≤|1+u| := by
    exact (show 1-(1+Z)*s≤1+u by linarith only [(abs_le.mp h).1]).trans (le_abs_self _)
  fin_cases i
  · exact lower (hv.trans hS)
  · change 1-(1+Z)*s≤|-(1-τ*k)|
    rw [abs_neg,sub_eq_add_neg]
    apply lower
    rw [abs_neg,abs_mul,abs_of_nonneg hτ₀]
    exact ((mul_le_of_le_one_left (abs_nonneg _) hτ₁).trans hk).trans hS
  · change 1-(1+Z)*s≤|-(1+(1-τ)*k)|
    rw [abs_neg]
    apply lower
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hτ₁)]
    exact ((mul_le_of_le_one_left (abs_nonneg _) (by linarith only [hτ₀])).trans hk).trans hS
  · change 1-(1+Z)*s≤|(1+v)-(1+(1-τ)*k)-(1-τ*k)|
    rw [show (1+v)-(1+(1-τ)*k)-(1-τ*k)= -(1+((1-2*τ)*k-v)) by ring,abs_neg]
    apply lower
    have H := abs_sub_le ((1-2*τ)*k) 0 v
    simp only [sub_zero,zero_sub,abs_neg] at H
    refine H.trans ?_
    rw [abs_mul]
    have G := mul_le_mul hZ hk (abs_nonneg _) hz
    linarith only [G,hv]

theorem seam_quantitative_diagonal {q D δ E s Z T P e τ d k v : ℝ} {C : SeamDiagonalCaps}
    (hq : 1<q) (hq₂ : q≤2) (Cgood : C.Valid q D δ E s Z T P)
    (hD : 0≤D) (hδ : δ≤1/8) (hE : E≤1/8) (hτ₀ : 0≤τ) (hτ₁ : τ≤1)
    (hZ : |1-2*τ|≤Z) (hZ₁ : Z≤1) (hT : 0<T) (hT' : T≤τ*(1-τ)) (hP : τ*(1-τ)≤P)
    (he : 0≤e) (heE : e≤E) (hd : 0≤d) (hdδ : d≤δ) (hk : |k|≤s) (hv : |v|≤s) :
    ∃ h,RayBudget q (seamWeights e τ d) (seamCoefficients D e τ d) (seamQuantRay τ k v) h := by
  let x := seamQuantRay τ k v
  let g := seamGrad q (seamWeights e τ d) x
  obtain ⟨L,n,hL₀,hL₁,hn,hg⟩ := seam_grad_quantRay_secant hq hq₂ hτ₀ hτ₁ hZ hZ₁ hP
    hd hdδ (hδ.trans (by norm_num)) he heE (hE.trans (by norm_num)) hk hv Cgood.shape
  have hLlo := Cgood.slopeBelow.trans hL₀
  have hLhi := hL₁.trans Cgood.slopeAbove
  have hLpos := Cgood.slopePos.trans_le hLlo
  have hLhiPos := hLpos.trans_le hLhi
  have hn' : |n|≤C.noise*|k| := hn.trans (mul_le_mul_of_nonneg_right Cgood.noiseAbove (abs_nonneg _))
  have hRaw := seam_raw_defect_bound hq hq₂ hτ₀ hτ₁ hZ hT hT' hP hD hd hdδ hk hv Cgood.shape
  dsimp only at hRaw
  have hdUpper : seamDefect q D τ d x≤C.defectAbove*v^2-C.defectBelow*k^2-(D*q)*d*v := by
    have H := mul_le_mul_of_nonneg_right Cgood.rawAbove (sq_nonneg v)
    have K := mul_le_mul_of_nonneg_right Cgood.rawBelow (sq_nonneg k)
    exact hRaw.trans (by linarith only [H,K])
  have m₀ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤2) hLpos hLhi
  have m₁ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤2) Cgood.slopePos hLlo
  have ⟨hDrop,hCross⟩ := seam_diag_interpolate Cgood.aboveNonneg m₀ m₁
    Cgood.lossLo Cgood.lossHi Cgood.crossLo Cgood.crossHi
  have hdef := seam_quadratic_defect_le_gradient Cgood.slopePos hLlo Cgood.lossPos Cgood.noiseNonneg
    Cgood.gainNonneg hg hn' hdUpper hDrop hCross Cgood.completeSq Cgood.gradientSq Cgood.noiseSq
  have hW := seamWeights_nonneg he (heE.trans hE) hτ₀ hτ₁ hd (hdδ.trans hδ)
  have hPay : e*C.gain≤seamDescentGain q C.separation :=
    (mul_le_mul_of_nonneg_right heE Cgood.gainNonneg).trans Cgood.moveGain
  have hG : |g|≤2*δ+C.slopeHi*s+C.noise*s := by
    change g= -2*d+L*v+n at hg
    rw [hg]
    refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
    have hV := mul_le_mul hLhi hv (abs_nonneg _) hLhiPos.le
    have hN := hn'.trans (mul_le_mul_of_nonneg_left hk Cgood.noiseNonneg)
    rw [abs_mul,abs_mul,abs_of_nonneg hLpos.le,abs_of_nonneg hd,show |(-2:ℝ)|=2 by norm_num]
    linarith only [hV,hN,hdδ]
  refine seam_budget_of_quantitative_defect hq hq₂ he Cgood.sepPos hW hPay x ?_ hdef
  intro i
  change C.separation+|g/(q-1)|≤|seamArguments x i|
  rw [abs_div,abs_of_pos (sub_pos.mpr hq)]
  have H := div_le_div_of_nonneg_right hG (sub_nonneg.mpr hq.le)
  exact (add_le_add_right H C.separation).trans
    (Cgood.moveSpace.trans (seam_quantRay_arguments_lower hτ₀ hτ₁ hk hv hZ i))

theorem seam_quantitative_diagonal_interval {q D δ E s a b e τ d k v : ℝ} {C : SeamDiagonalCaps}
    (hq : 1<q) (hq₂ : q≤2) (Cgood : C.Valid q D δ E s (1-2*a) (a*(1-a)) (b*(1-b)))
    (hD : 0≤D) (hδ : δ≤1/8) (hE : E≤1/8) (ha : 0<a) (hb : b≤1/2) (hτ : τ∈Icc a b)
    (he : 0≤e) (heE : e≤E) (hd : 0≤d) (hdδ : d≤δ) (hk : |k|≤s) (hv : |v|≤s) :
    ∃ h,RayBudget q (seamWeights e τ d) (seamCoefficients D e τ d) (seamQuantRay τ k v) h := by
  have hτ₀ : 0≤τ := ha.le.trans hτ.1
  have hτ₁ : τ≤1/2 := hτ.2.trans hb
  have hT : a*(1-a)≤τ*(1-τ) := by
    have h := mul_nonneg (sub_nonneg.mpr hτ.1) (show 0≤1-τ-a by linarith only [hτ.1,hτ₁])
    nlinarith only [h]
  have hP : τ*(1-τ)≤b*(1-b) := by
    have h := mul_nonneg (sub_nonneg.mpr hτ.2) (show 0≤1-b-τ by linarith only [hτ₁,hb])
    nlinarith only [h]
  have hZ : |1-2*τ|≤1-2*a := by
    rw [abs_of_nonneg (by linarith only [hτ₁])]
    linarith only [hτ.1]
  exact seam_quantitative_diagonal hq hq₂ Cgood hD hδ hE hτ₀ (by linarith only [hτ₁]) hZ
    (by linarith only [ha]) (mul_pos ha (show 0<1-a by linarith only [hτ.1,hτ₁])) hT hP he heE hd hdδ hk hv

theorem seam_quantitative_diagonal_normalized {q D δ E s a b e τ d R : ℝ} {C : SeamDiagonalCaps}
    (hq : 1<q) (hq₂ : q≤2) (Cgood : C.Valid q D δ E s (1-2*a) (a*(1-a)) (b*(1-b)))
    (hD : 0≤D) (hδ : δ≤1/8) (hE : E≤1/8) (ha : 0<a) (hb : b≤1/2) (hτ : τ∈Icc a b)
    (he : 0≤e) (heE : e≤E) (hd : 0≤d) (hdδ : d≤δ)
    (hR : R<1) (hS : R/(1-R)≤s) (x : Fin 3 → ℝ)
    (hx : ∀ i, x i∈Icc (1-R) 1) :
    ∃ h,RayBudget q (seamWeights e τ d) (seamCoefficients D e τ d) x h := by
  have ht := ha.le.trans hτ.1
  have ht' : τ≤1 := hτ.2.trans (hb.trans (by norm_num))
  let m := τ*x 0+(1-τ)*x 1
  have hm₀ : 1-R≤m := by
    have H := add_le_add (mul_le_mul_of_nonneg_left (hx 0).1 ht)
      (mul_le_mul_of_nonneg_left (hx 1).1 (sub_nonneg.mpr ht'))
    dsimp [m]
    nlinarith only [H]
  have hm₁ : m≤1 := by
    have H := add_le_add (mul_le_mul_of_nonneg_left (hx 0).2 ht)
      (mul_le_mul_of_nonneg_left (hx 1).2 (sub_nonneg.mpr ht'))
    dsimp [m]
    nlinarith only [H]
  have hm : 0<m := (sub_pos.mpr hR).trans_le hm₀
  let y (i : Fin 3) := x i/m
  let k := y 0-y 1
  let v := y 2-1
  have hMean : τ*y 0+(1-τ)*y 1=1 := by
    unfold y
    rw [←mul_div_assoc,←mul_div_assoc,←add_div]
    exact div_self hm.ne'
  have hEq : y=seamQuantRay τ k v := by
    funext i
    fin_cases i
    · change y 0=1+(1-τ)*(y 0-y 1)
      linear_combination hMean
    · change y 1=1-τ*(y 0-y 1)
      linear_combination hMean
    · change y 2=1+(y 2-1)
      ring
  have hDiv {u : ℝ} (hu : |u|≤R) : |u/m|≤s := by
    rw [abs_div,abs_of_pos hm]
    exact ((div_le_div_of_nonneg_right hu hm.le).trans
      (div_le_div_of_nonneg_left ((abs_nonneg _).trans hu) (sub_pos.mpr hR) hm₀)).trans hS
  have hk : |k|≤s := by
    unfold k y
    rw [←sub_div]
    exact hDiv (abs_le.mpr ⟨by linarith only [(hx 0).1,(hx 1).2],by linarith only [(hx 0).2,(hx 1).1]⟩)
  have hv : |v|≤s := by
    unfold v y
    rw [show x 2/m-1=(x 2-m)/m by rw [sub_div,div_self hm.ne']]
    exact hDiv (abs_le.mpr ⟨by linarith only [(hx 2).1,hm₁],by linarith only [(hx 2).2,hm₀]⟩)
  obtain ⟨h,H⟩ := seam_quantitative_diagonal_interval hq hq₂ Cgood hD hδ hE ha hb hτ he heE hd hdδ hk hv
  rw [←hEq] at H
  exact ⟨m*h,(show (fun i => m*y i)=x from funext fun i => mul_div_cancel₀ _ hm.ne') ▸ H.scale m⟩


end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

private def box_0 : RatInterval := ⟨(780239/492276:ℚ), (301994/190537:ℚ)⟩

private theorem bounded_0 : box_0.Contains criticalQ := criticalQ_tight_rational_bounds

private def box_1 : RatInterval := ⟨(0:ℚ), (0:ℚ)⟩

private theorem bounded_1 : box_1.Contains (((0:ℚ)):ℝ) := RatInterval.point_contains (0:ℚ)

private def box_2 : RatInterval := ⟨(1:ℚ), (1:ℚ)⟩

private theorem bounded_2 : box_2.Contains (((1:ℚ)):ℝ) := RatInterval.point_contains (1:ℚ)

private def box_3 : RatInterval := ⟨(2:ℚ), (2:ℚ)⟩

private theorem bounded_3 : box_3.Contains (((2:ℚ)):ℝ) := RatInterval.point_contains (2:ℚ)

private def box_4 : RatInterval := ⟨(3:ℚ), (3:ℚ)⟩

private theorem bounded_4 : box_4.Contains (((3:ℚ)):ℝ) := RatInterval.point_contains (3:ℚ)

private def box_5 : RatInterval := ⟨(6:ℚ), (6:ℚ)⟩

private theorem bounded_5 : box_5.Contains (((6:ℚ)):ℝ) := RatInterval.point_contains (6:ℚ)

private def box_6 : RatInterval := ⟨(1/2:ℚ), (1/2:ℚ)⟩

private theorem bounded_6 : box_6.Contains (((1/2:ℚ)):ℝ) := RatInterval.point_contains (1/2:ℚ)

private def box_7 : RatInterval := ⟨(1/100:ℚ), (1/100:ℚ)⟩

private theorem bounded_7 : box_7.Contains (((1/100:ℚ)):ℝ) := RatInterval.point_contains (1/100:ℚ)

private def box_8 : RatInterval := ⟨(79080/190537:ℚ), (204313/492276:ℚ)⟩

private theorem bounded_8 : box_8.Contains ((((2:ℚ)):ℝ) - criticalQ) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_3 bounded_0) (by decide +kernel) (by decide +kernel)

private def box_9 : RatInterval := ⟨(287963/492276:ℚ), (111457/190537:ℚ)⟩

private theorem bounded_9 : box_9.Contains (criticalQ - (((1:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_0 bounded_2) (by decide +kernel) (by decide +kernel)

private def box_10 : RatInterval := ⟨(24:ℚ), (24:ℚ)⟩

private theorem bounded_10 : box_10.Contains (((24:ℚ)):ℝ) := RatInterval.point_contains (24:ℚ)

private def box_11 : RatInterval := ⟨(1/7:ℚ), (1/7:ℚ)⟩

private theorem bounded_11 : box_11.Contains (((1/7:ℚ)):ℝ) := RatInterval.point_contains (1/7:ℚ)

private def box_12 : RatInterval := ⟨(173/250:ℚ), (173/250:ℚ)⟩

private theorem bounded_12 : box_12.Contains (((173/250:ℚ)):ℝ) := RatInterval.point_contains (173/250:ℚ)

private def box_13 : RatInterval := ⟨(32571/250000:ℚ), (32571/250000:ℚ)⟩

private theorem bounded_13 : box_13.Contains (((32571/250000:ℚ)):ℝ) := RatInterval.point_contains (32571/250000:ℚ)

private def box_14 : RatInterval := ⟨(84/625:ℚ), (84/625:ℚ)⟩

private theorem bounded_14 : box_14.Contains (((84/625:ℚ)):ℝ) := RatInterval.point_contains (84/625:ℚ)

private def box_15 : RatInterval := ⟨(423/250:ℚ), (423/250:ℚ)⟩

private theorem bounded_15 : box_15.Contains ((((1:ℚ)):ℝ) + (((173/250:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_add bounded_2 bounded_12) (by decide +kernel) (by decide +kernel)

private def box_16 : RatInterval := ⟨(1208571428571/5000000000000:ℚ), (2417142857143/10000000000000:ℚ)⟩

private theorem bounded_16 : box_16.Contains (((((1:ℚ)):ℝ) + (((173/250:ℚ)):ℝ)) * (((1/7:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_15 bounded_11 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_17 : RatInterval := ⟨(927143627949/1000000000000:ℚ), (4635718139861/5000000000000:ℚ)⟩

private theorem bounded_17 : box_17.Contains (criticalQ * (criticalQ - (((1:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_0 bounded_9 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_18 : RatInterval := ⟨(1923996864079/5000000000000:ℚ), (1923996864177/5000000000000:ℚ)⟩

private theorem bounded_18 : box_18.Contains ((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) * ((((2:ℚ)):ℝ) - criticalQ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_17 bounded_8 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_19 : RatInterval := ⟨(7582857142857/10000000000000:ℚ), (3791428571429/5000000000000:ℚ)⟩

private theorem bounded_19 : box_19.Contains ((((1:ℚ)):ℝ) - (((((1:ℚ)):ℝ) + (((173/250:ℚ)):ℝ)) * (((1/7:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_2 bounded_16) (by decide +kernel) (by decide +kernel)

private def box_20 : RatInterval := ⟨(269617/190537:ℚ), (696589/492276:ℚ)⟩

private theorem bounded_20 : box_20.Contains ((((3:ℚ)):ℝ) - criticalQ) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_4 bounded_0) (by decide +kernel) (by decide +kernel)

private def lower_21 : PowerIntervalCertificate := ⟨⟨(845023961129/1250000000000:ℚ), (1352038337811/2000000000000:ℚ)⟩, ⟨7582857142857, 5000000000000, -1⟩, ⟨845023961129, 625000000000, -1⟩, ⟨1352038337811, 1000000000000, -1⟩⟩
private def upper_21 : PowerIntervalCertificate := ⟨⟨(6760191689033/10000000000000:ℚ), (211255990283/312500000000:ℚ)⟩, ⟨3791428571429, 2500000000000, -1⟩, ⟨6760191689033, 5000000000000, -1⟩, ⟨211255990283, 156250000000, -1⟩⟩

private def box_21 : RatInterval := ⟨(845023961129/1250000000000:ℚ), (211255990283/312500000000:ℚ)⟩

private theorem bounded_21 : box_21.Contains (((((1:ℚ)):ℝ) - (((((1:ℚ)):ℝ) + (((173/250:ℚ)):ℝ)) * (((1/7:ℚ)):ℝ))) ^ ((((3:ℚ)):ℝ) - criticalQ)) := RatInterval.contains_rpow_of_certificates (left:=lower_21) (right:=upper_21) bounded_19 bounded_20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def box_22 : RatInterval := ⟨(2535071883387/625000000000:ℚ), (633767970849/156250000000:ℚ)⟩

private theorem bounded_22 : box_22.Contains ((((6:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - (((((1:ℚ)):ℝ) + (((173/250:ℚ)):ℝ)) * (((1/7:ℚ)):ℝ))) ^ ((((3:ℚ)):ℝ) - criticalQ))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_5 bounded_21 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_23 : RatInterval := ⟨(118586187627/1250000000000:ℚ), (237172375267/2500000000000:ℚ)⟩

private theorem bounded_23 : box_23.Contains (((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) * ((((2:ℚ)):ℝ) - criticalQ)) / ((((6:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - (((((1:ℚ)):ℝ) + (((173/250:ℚ)):ℝ)) * (((1/7:ℚ)):ℝ))) ^ ((((3:ℚ)):ℝ) - criticalQ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_18 bounded_22 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_24 : RatInterval := ⟨(927143627949/1000000000000:ℚ), (4635718139861/5000000000000:ℚ)⟩

private theorem bounded_24 : box_24.Contains (criticalQ * (criticalQ - (((1:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_0 bounded_9 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_25 : RatInterval := ⟨(6/7:ℚ), (6/7:ℚ)⟩

private theorem bounded_25 : box_25.Contains ((((1:ℚ)):ℝ) - (((1/7:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_2 bounded_11) (by decide +kernel) (by decide +kernel)

private def lower_26 : PowerIntervalCertificate := ⟨⟨(9380253425759/10000000000000:ℚ), (9380253425777/10000000000000:ℚ)⟩, ⟨12, 7, -1⟩, ⟨9380253425759, 5000000000000, -1⟩, ⟨9380253425777, 5000000000000, -1⟩⟩
private def upper_26 : PowerIntervalCertificate := ⟨⟨(9380253425759/10000000000000:ℚ), (9380253425777/10000000000000:ℚ)⟩, ⟨12, 7, -1⟩, ⟨9380253425759, 5000000000000, -1⟩, ⟨9380253425777, 5000000000000, -1⟩⟩

private def box_26 : RatInterval := ⟨(9380253425759/10000000000000:ℚ), (9380253425777/10000000000000:ℚ)⟩

private theorem bounded_26 : box_26.Contains (((((1:ℚ)):ℝ) - (((1/7:ℚ)):ℝ)) ^ ((((2:ℚ)):ℝ) - criticalQ)) := RatInterval.contains_rpow_of_certificates (left:=lower_26) (right:=upper_26) bounded_25 bounded_8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def box_27 : RatInterval := ⟨(9380253425759/5000000000000:ℚ), (9380253425777/5000000000000:ℚ)⟩

private theorem bounded_27 : box_27.Contains ((((2:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - (((1/7:ℚ)):ℝ)) ^ ((((2:ℚ)):ℝ) - criticalQ))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_3 bounded_26 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_28 : RatInterval := ⟨(2470998345847/5000000000000:ℚ), (4941996691829/10000000000000:ℚ)⟩

private theorem bounded_28 : box_28.Contains ((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / ((((2:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - (((1/7:ℚ)):ℝ)) ^ ((((2:ℚ)):ℝ) - criticalQ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_24 bounded_27 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_29 : RatInterval := ⟨(1213906867333/5000000000000:ℚ), (1213906867387/5000000000000:ℚ)⟩

private theorem bounded_29 : box_29.Contains ((criticalQ - (((1:ℚ)):ℝ)) * ((((2:ℚ)):ℝ) - criticalQ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_9 bounded_8 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_30 : RatInterval := ⟨(6/7:ℚ), (6/7:ℚ)⟩

private theorem bounded_30 : box_30.Contains ((((1:ℚ)):ℝ) - (((1/7:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_2 bounded_11) (by decide +kernel) (by decide +kernel)

private def box_31 : RatInterval := ⟨(269617/190537:ℚ), (696589/492276:ℚ)⟩

private theorem bounded_31 : box_31.Contains ((((3:ℚ)):ℝ) - criticalQ) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_4 bounded_0) (by decide +kernel) (by decide +kernel)

private def lower_32 : PowerIntervalCertificate := ⟨⟨(8040217222079/10000000000000:ℚ), (1608043444419/2000000000000:ℚ)⟩, ⟨12, 7, -1⟩, ⟨8040217222079, 5000000000000, -1⟩, ⟨1608043444419, 1000000000000, -1⟩⟩
private def upper_32 : PowerIntervalCertificate := ⟨⟨(8040217222079/10000000000000:ℚ), (1608043444419/2000000000000:ℚ)⟩, ⟨12, 7, -1⟩, ⟨8040217222079, 5000000000000, -1⟩, ⟨1608043444419, 1000000000000, -1⟩⟩

private def box_32 : RatInterval := ⟨(8040217222079/10000000000000:ℚ), (1608043444419/2000000000000:ℚ)⟩

private theorem bounded_32 : box_32.Contains (((((1:ℚ)):ℝ) - (((1/7:ℚ)):ℝ)) ^ ((((3:ℚ)):ℝ) - criticalQ)) := RatInterval.contains_rpow_of_certificates (left:=lower_32) (right:=upper_32) bounded_30 bounded_31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def box_33 : RatInterval := ⟨(8040217222079/5000000000000:ℚ), (1608043444419/1000000000000:ℚ)⟩

private theorem bounded_33 : box_33.Contains ((((2:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - (((1/7:ℚ)):ℝ)) ^ ((((3:ℚ)):ℝ) - criticalQ))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_3 bounded_32 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_34 : RatInterval := ⟨(754896810497/5000000000000:ℚ), (301958724213/2000000000000:ℚ)⟩

private theorem bounded_34 : box_34.Contains (((criticalQ - (((1:ℚ)):ℝ)) * ((((2:ℚ)):ℝ) - criticalQ)) / ((((2:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - (((1/7:ℚ)):ℝ)) ^ ((((3:ℚ)):ℝ) - criticalQ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_29 bounded_33 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_35 : RatInterval := ⟨(927143627949/1000000000000:ℚ), (4635718139861/5000000000000:ℚ)⟩

private theorem bounded_35 : box_35.Contains (criticalQ * (criticalQ - (((1:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_0 bounded_9 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_36 : RatInterval := ⟨(29929/62500:ℚ), (29929/62500:ℚ)⟩

private theorem bounded_36 : box_36.Contains ((((173/250:ℚ)):ℝ) * (((173/250:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_12 bounded_12 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_37 : RatInterval := ⟨(32571/125000:ℚ), (32571/125000:ℚ)⟩

private theorem bounded_37 : box_37.Contains ((((2:ℚ)):ℝ) * (((32571/250000:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_3 bounded_13 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_38 : RatInterval := ⟨(9188848976083/5000000000000:ℚ), (18377697952167/10000000000000:ℚ)⟩

private theorem bounded_38 : box_38.Contains (((((173/250:ℚ)):ℝ) * (((173/250:ℚ)):ℝ)) / ((((2:ℚ)):ℝ) * (((32571/250000:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_36 bounded_37 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_39 : RatInterval := ⟨(14188848976083/5000000000000:ℚ), (28377697952167/10000000000000:ℚ)⟩

private theorem bounded_39 : box_39.Contains ((((1:ℚ)):ℝ) + (((((173/250:ℚ)):ℝ) * (((173/250:ℚ)):ℝ)) / ((((2:ℚ)):ℝ) * (((32571/250000:ℚ)):ℝ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_add bounded_2 bounded_38) (by decide +kernel) (by decide +kernel)

private def box_40 : RatInterval := ⟨(6577550458053/2500000000000:ℚ), (3288775229109/1250000000000:ℚ)⟩

private theorem bounded_40 : box_40.Contains ((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) * ((((1:ℚ)):ℝ) + (((((173/250:ℚ)):ℝ) * (((173/250:ℚ)):ℝ)) / ((((2:ℚ)):ℝ) * (((32571/250000:ℚ)):ℝ))))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_35 bounded_39 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_41 : RatInterval := ⟨(135527071573/10000000000000:ℚ), (67763535791/5000000000000:ℚ)⟩

private theorem bounded_41 : box_41.Contains ((((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) * ((((2:ℚ)):ℝ) - criticalQ)) / ((((6:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - (((((1:ℚ)):ℝ) + (((173/250:ℚ)):ℝ)) * (((1/7:ℚ)):ℝ))) ^ ((((3:ℚ)):ℝ) - criticalQ)))) * (((1/7:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_23 bounded_11 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_42 : RatInterval := ⟨(423/250:ℚ), (423/250:ℚ)⟩

private theorem bounded_42 : box_42.Contains ((((1:ℚ)):ℝ) + (((173/250:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_add bounded_2 bounded_12) (by decide +kernel) (by decide +kernel)

private def box_43 : RatInterval := ⟨(423/125:ℚ), (423/125:ℚ)⟩

private theorem bounded_43 : box_43.Contains ((((2:ℚ)):ℝ) * ((((1:ℚ)):ℝ) + (((173/250:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_3 bounded_42 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_44 : RatInterval := ⟨(548/125:ℚ), (548/125:ℚ)⟩

private theorem bounded_44 : box_44.Contains (((((2:ℚ)):ℝ) * ((((1:ℚ)):ℝ) + (((173/250:ℚ)):ℝ))) + (((1:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_add bounded_43 bounded_2) (by decide +kernel) (by decide +kernel)

private def box_45 : RatInterval := ⟨(37134417611/625000000000:ℚ), (74268835227/1250000000000:ℚ)⟩

private theorem bounded_45 : box_45.Contains (((((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) * ((((2:ℚ)):ℝ) - criticalQ)) / ((((6:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - (((((1:ℚ)):ℝ) + (((173/250:ℚ)):ℝ)) * (((1/7:ℚ)):ℝ))) ^ ((((3:ℚ)):ℝ) - criticalQ)))) * (((1/7:ℚ)):ℝ)) * (((((2:ℚ)):ℝ) * ((((1:ℚ)):ℝ) + (((173/250:ℚ)):ℝ))) + (((1:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_41 bounded_44 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_46 : RatInterval := ⟨(6726088128497/2500000000000:ℚ), (210190254021/78125000000:ℚ)⟩

private theorem bounded_46 : box_46.Contains (((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) * ((((1:ℚ)):ℝ) + (((((173/250:ℚ)):ℝ) * (((173/250:ℚ)):ℝ)) / ((((2:ℚ)):ℝ) * (((32571/250000:ℚ)):ℝ))))) + (((((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) * ((((2:ℚ)):ℝ) - criticalQ)) / ((((6:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - (((((1:ℚ)):ℝ) + (((173/250:ℚ)):ℝ)) * (((1/7:ℚ)):ℝ))) ^ ((((3:ℚ)):ℝ) - criticalQ)))) * (((1/7:ℚ)):ℝ)) * (((((2:ℚ)):ℝ) * ((((1:ℚ)):ℝ) + (((173/250:ℚ)):ℝ))) + (((1:ℚ)):ℝ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_add bounded_40 bounded_45) (by decide +kernel) (by decide +kernel)

private def box_47 : RatInterval := ⟨(927143627949/1000000000000:ℚ), (4635718139861/5000000000000:ℚ)⟩

private theorem bounded_47 : box_47.Contains (criticalQ * (criticalQ - (((1:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_0 bounded_9 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_48 : RatInterval := ⟨(1207919804237/10000000000000:ℚ), (301979951067/2500000000000:ℚ)⟩

private theorem bounded_48 : box_48.Contains ((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) * (((32571/250000:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_47 bounded_13 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_49 : RatInterval := ⟨(301979951059/5000000000000:ℚ), (301979951067/5000000000000:ℚ)⟩

private theorem bounded_49 : box_49.Contains (((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) * (((32571/250000:ℚ)):ℝ)) / (((2:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_48 bounded_3 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_50 : RatInterval := ⟨(135527071573/10000000000000:ℚ), (67763535791/5000000000000:ℚ)⟩

private theorem bounded_50 : box_50.Contains ((((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) * ((((2:ℚ)):ℝ) - criticalQ)) / ((((6:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - (((((1:ℚ)):ℝ) + (((173/250:ℚ)):ℝ)) * (((1/7:ℚ)):ℝ))) ^ ((((3:ℚ)):ℝ) - criticalQ)))) * (((1/7:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_23 bounded_11 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_51 : RatInterval := ⟨(423/250:ℚ), (423/250:ℚ)⟩

private theorem bounded_51 : box_51.Contains ((((1:ℚ)):ℝ) + (((173/250:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_add bounded_2 bounded_12) (by decide +kernel) (by decide +kernel)

private def box_52 : RatInterval := ⟨(423/125:ℚ), (423/125:ℚ)⟩

private theorem bounded_52 : box_52.Contains ((((2:ℚ)):ℝ) * ((((1:ℚ)):ℝ) + (((173/250:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_3 bounded_51 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_53 : RatInterval := ⟨(73179/31250:ℚ), (73179/31250:ℚ)⟩

private theorem bounded_53 : box_53.Contains (((((2:ℚ)):ℝ) * ((((1:ℚ)):ℝ) + (((173/250:ℚ)):ℝ))) * (((173/250:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_52 bounded_12 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_54 : RatInterval := ⟨(12659967/7812500:ℚ), (12659967/7812500:ℚ)⟩

private theorem bounded_54 : box_54.Contains ((((((2:ℚ)):ℝ) * ((((1:ℚ)):ℝ) + (((173/250:ℚ)):ℝ))) * (((173/250:ℚ)):ℝ)) * (((173/250:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_53 bounded_12 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_55 : RatInterval := ⟨(20472467/7812500:ℚ), (20472467/7812500:ℚ)⟩

private theorem bounded_55 : box_55.Contains (((((((2:ℚ)):ℝ) * ((((1:ℚ)):ℝ) + (((173/250:ℚ)):ℝ))) * (((173/250:ℚ)):ℝ)) * (((173/250:ℚ)):ℝ)) + (((1:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_add bounded_54 bounded_2) (by decide +kernel) (by decide +kernel)

private def box_56 : RatInterval := ⟨(355145408049/10000000000000:ℚ), (355145408073/10000000000000:ℚ)⟩

private theorem bounded_56 : box_56.Contains (((((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) * ((((2:ℚ)):ℝ) - criticalQ)) / ((((6:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - (((((1:ℚ)):ℝ) + (((173/250:ℚ)):ℝ)) * (((1/7:ℚ)):ℝ))) ^ ((((3:ℚ)):ℝ) - criticalQ)))) * (((1/7:ℚ)):ℝ)) * (((((((2:ℚ)):ℝ) * ((((1:ℚ)):ℝ) + (((173/250:ℚ)):ℝ))) * (((173/250:ℚ)):ℝ)) * (((173/250:ℚ)):ℝ)) + (((1:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_50 bounded_55 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_57 : RatInterval := ⟨(49762898809/2000000000000:ℚ), (49762898817/2000000000000:ℚ)⟩

private theorem bounded_57 : box_57.Contains ((((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) * (((32571/250000:ℚ)):ℝ)) / (((2:ℚ)):ℝ)) - (((((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) * ((((2:ℚ)):ℝ) - criticalQ)) / ((((6:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - (((((1:ℚ)):ℝ) + (((173/250:ℚ)):ℝ)) * (((1/7:ℚ)):ℝ))) ^ ((((3:ℚ)):ℝ) - criticalQ)))) * (((1/7:ℚ)):ℝ)) * (((((((2:ℚ)):ℝ) * ((((1:ℚ)):ℝ) + (((173/250:ℚ)):ℝ))) * (((173/250:ℚ)):ℝ)) * (((173/250:ℚ)):ℝ)) + (((1:ℚ)):ℝ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_49 bounded_56) (by decide +kernel) (by decide +kernel)

private def box_58 : RatInterval := ⟨(6/25:ℚ), (6/25:ℚ)⟩

private theorem bounded_58 : box_58.Contains ((((24:ℚ)):ℝ) * (((1/100:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_10 bounded_7 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_59 : RatInterval := ⟨(593039603003/5000000000000:ℚ), (1186079206039/10000000000000:ℚ)⟩

private theorem bounded_59 : box_59.Contains (((((24:ℚ)):ℝ) * (((1/100:ℚ)):ℝ)) * ((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / ((((2:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - (((1/7:ℚ)):ℝ)) ^ ((((2:ℚ)):ℝ) - criticalQ))))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_58 bounded_28 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_60 : RatInterval := ⟨(159409045287/10000000000000:ℚ), (39852261323/2500000000000:ℚ)⟩

private theorem bounded_60 : box_60.Contains ((((((24:ℚ)):ℝ) * (((1/100:ℚ)):ℝ)) * ((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / ((((2:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - (((1/7:ℚ)):ℝ)) ^ ((((2:ℚ)):ℝ) - criticalQ))))) * (((84/625:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_59 bounded_14 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_61 : RatInterval := ⟨(89405448753/10000000000000:ℚ), (44702724399/5000000000000:ℚ)⟩

private theorem bounded_61 : box_61.Contains (((((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) * (((32571/250000:ℚ)):ℝ)) / (((2:ℚ)):ℝ)) - (((((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) * ((((2:ℚ)):ℝ) - criticalQ)) / ((((6:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - (((((1:ℚ)):ℝ) + (((173/250:ℚ)):ℝ)) * (((1/7:ℚ)):ℝ))) ^ ((((3:ℚ)):ℝ) - criticalQ)))) * (((1/7:ℚ)):ℝ)) * (((((((2:ℚ)):ℝ) * ((((1:ℚ)):ℝ) + (((173/250:ℚ)):ℝ))) * (((173/250:ℚ)):ℝ)) * (((173/250:ℚ)):ℝ)) + (((1:ℚ)):ℝ)))) - ((((((24:ℚ)):ℝ) * (((1/100:ℚ)):ℝ)) * ((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / ((((2:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - (((1/7:ℚ)):ℝ)) ^ ((((2:ℚ)):ℝ) - criticalQ))))) * (((84/625:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_57 bounded_60) (by decide +kernel) (by decide +kernel)

private def box_62 : RatInterval := ⟨(49/100:ℚ), (49/100:ℚ)⟩

private theorem bounded_62 : box_62.Contains ((((1/2:ℚ)):ℝ) - (((1/100:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_6 bounded_7) (by decide +kernel) (by decide +kernel)

private def box_63 : RatInterval := ⟨(2866316253483/10000000000000:ℚ), (2866316253537/10000000000000:ℚ)⟩

private theorem bounded_63 : box_63.Contains (((((1/2:ℚ)):ℝ) - (((1/100:ℚ)):ℝ)) * (criticalQ - (((1:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_62 bounded_9 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_64 : RatInterval := ⟨(6208571428571/5000000000000:ℚ), (12417142857143/10000000000000:ℚ)⟩

private theorem bounded_64 : box_64.Contains ((((1:ℚ)):ℝ) + (((((1:ℚ)):ℝ) + (((173/250:ℚ)):ℝ)) * (((1/7:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_add bounded_2 bounded_16) (by decide +kernel) (by decide +kernel)

private def lower_65 : PowerIntervalCertificate := ⟨⟨(10940130989383/10000000000000:ℚ), (10940130989411/10000000000000:ℚ)⟩, ⟨6208571428571, 5000000000000, 0⟩, ⟨10940130989383, 10000000000000, 0⟩, ⟨10940130989411, 10000000000000, 0⟩⟩
private def upper_65 : PowerIntervalCertificate := ⟨⟨(10940130989383/10000000000000:ℚ), (2735032747353/2500000000000:ℚ)⟩, ⟨12417142857143, 10000000000000, 0⟩, ⟨10940130989383, 10000000000000, 0⟩, ⟨2735032747353, 2500000000000, 0⟩⟩

private def box_65 : RatInterval := ⟨(10940130989383/10000000000000:ℚ), (2735032747353/2500000000000:ℚ)⟩

private theorem bounded_65 : box_65.Contains (((((1:ℚ)):ℝ) + (((((1:ℚ)):ℝ) + (((173/250:ℚ)):ℝ)) * (((1/7:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ)) := RatInterval.contains_rpow_of_certificates (left:=lower_65) (right:=upper_65) bounded_64 bounded_8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def box_66 : RatInterval := ⟨(1310000884019/5000000000000:ℚ), (524000353619/2000000000000:ℚ)⟩

private theorem bounded_66 : box_66.Contains ((((((1/2:ℚ)):ℝ) - (((1/100:ℚ)):ℝ)) * (criticalQ - (((1:ℚ)):ℝ))) / (((((1:ℚ)):ℝ) + (((((1:ℚ)):ℝ) + (((173/250:ℚ)):ℝ)) * (((1/7:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ))) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_63 bounded_65 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_67 : RatInterval := ⟨(51/100:ℚ), (51/100:ℚ)⟩

private theorem bounded_67 : box_67.Contains ((((1/2:ℚ)):ℝ) + (((1/100:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_add bounded_6 bounded_7) (by decide +kernel) (by decide +kernel)

private def box_68 : RatInterval := ⟨(1491654376813/5000000000000:ℚ), (2983308753681/10000000000000:ℚ)⟩

private theorem bounded_68 : box_68.Contains (((((1/2:ℚ)):ℝ) + (((1/100:ℚ)):ℝ)) * (criticalQ - (((1:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_67 bounded_9 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_69 : RatInterval := ⟨(7582857142857/10000000000000:ℚ), (3791428571429/5000000000000:ℚ)⟩

private theorem bounded_69 : box_69.Contains ((((1:ℚ)):ℝ) - (((((1:ℚ)):ℝ) + (((173/250:ℚ)):ℝ)) * (((1/7:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_2 bounded_16) (by decide +kernel) (by decide +kernel)

private def lower_70 : PowerIntervalCertificate := ⟨⟨(4457549154411/5000000000000:ℚ), (8915098308851/10000000000000:ℚ)⟩, ⟨7582857142857, 5000000000000, -1⟩, ⟨4457549154411, 2500000000000, -1⟩, ⟨8915098308851, 5000000000000, -1⟩⟩
private def upper_70 : PowerIntervalCertificate := ⟨⟨(8915098308823/10000000000000:ℚ), (2228774577213/2500000000000:ℚ)⟩, ⟨3791428571429, 2500000000000, -1⟩, ⟨8915098308823, 5000000000000, -1⟩, ⟨2228774577213, 1250000000000, -1⟩⟩

private def box_70 : RatInterval := ⟨(4457549154411/5000000000000:ℚ), (2228774577213/2500000000000:ℚ)⟩

private theorem bounded_70 : box_70.Contains (((((1:ℚ)):ℝ) - (((((1:ℚ)):ℝ) + (((173/250:ℚ)):ℝ)) * (((1/7:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ)) := RatInterval.contains_rpow_of_certificates (left:=lower_70) (right:=upper_70) bounded_69 bounded_8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def box_71 : RatInterval := ⟨(669271083789/2000000000000:ℚ), (3346355419019/10000000000000:ℚ)⟩

private theorem bounded_71 : box_71.Contains ((((((1/2:ℚ)):ℝ) + (((1/100:ℚ)):ℝ)) * (criticalQ - (((1:ℚ)):ℝ))) / (((((1:ℚ)):ℝ) - (((((1:ℚ)):ℝ) + (((173/250:ℚ)):ℝ)) * (((1/7:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ))) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_68 bounded_70 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_72 : RatInterval := ⟨(58496250071/10000000000000:ℚ), (58496250073/10000000000000:ℚ)⟩

private theorem bounded_72 : box_72.Contains ((((1/100:ℚ)):ℝ) * (criticalQ - (((1:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_7 bounded_9 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_73 : RatInterval := ⟨(40479405049/10000000000000:ℚ), (40479405051/10000000000000:ℚ)⟩

private theorem bounded_73 : box_73.Contains (((((1/100:ℚ)):ℝ) * (criticalQ - (((1:ℚ)):ℝ))) * (((173/250:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_72 bounded_12 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_74 : RatInterval := ⟨(51/100:ℚ), (51/100:ℚ)⟩

private theorem bounded_74 : box_74.Contains ((((1/2:ℚ)):ℝ) + (((1/100:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_add bounded_6 bounded_7) (by decide +kernel) (by decide +kernel)

private def box_75 : RatInterval := ⟨(1071/15625:ℚ), (1071/15625:ℚ)⟩

private theorem bounded_75 : box_75.Contains (((((1/2:ℚ)):ℝ) + (((1/100:ℚ)):ℝ)) * (((84/625:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_74 bounded_14 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_76 : RatInterval := ⟨(173/25000:ℚ), (173/25000:ℚ)⟩

private theorem bounded_76 : box_76.Contains ((((1/100:ℚ)):ℝ) * (((173/250:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_7 bounded_12 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_77 : RatInterval := ⟨(29929/6250000:ℚ), (29929/6250000:ℚ)⟩

private theorem bounded_77 : box_77.Contains (((((1/100:ℚ)):ℝ) * (((173/250:ℚ)):ℝ)) * (((173/250:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_76 bounded_12 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_78 : RatInterval := ⟨(458329/6250000:ℚ), (458329/6250000:ℚ)⟩

private theorem bounded_78 : box_78.Contains ((((((1/2:ℚ)):ℝ) + (((1/100:ℚ)):ℝ)) * (((84/625:ℚ)):ℝ)) + (((((1/100:ℚ)):ℝ) * (((173/250:ℚ)):ℝ)) * (((173/250:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_add bounded_75 bounded_77) (by decide +kernel) (by decide +kernel)

private def box_79 : RatInterval := ⟨(55358576041/5000000000000:ℚ), (13839644011/1250000000000:ℚ)⟩

private theorem bounded_79 : box_79.Contains ((((criticalQ - (((1:ℚ)):ℝ)) * ((((2:ℚ)):ℝ) - criticalQ)) / ((((2:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - (((1/7:ℚ)):ℝ)) ^ ((((3:ℚ)):ℝ) - criticalQ)))) * ((((((1/2:ℚ)):ℝ) + (((1/100:ℚ)):ℝ)) * (((84/625:ℚ)):ℝ)) + (((((1/100:ℚ)):ℝ) * (((173/250:ℚ)):ℝ)) * (((173/250:ℚ)):ℝ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_34 bounded_78 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_80 : RatInterval := ⟨(15816736011/10000000000000:ℚ), (15816736013/10000000000000:ℚ)⟩

private theorem bounded_80 : box_80.Contains (((((criticalQ - (((1:ℚ)):ℝ)) * ((((2:ℚ)):ℝ) - criticalQ)) / ((((2:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - (((1/7:ℚ)):ℝ)) ^ ((((3:ℚ)):ℝ) - criticalQ)))) * ((((((1/2:ℚ)):ℝ) + (((1/100:ℚ)):ℝ)) * (((84/625:ℚ)):ℝ)) + (((((1/100:ℚ)):ℝ) * (((173/250:ℚ)):ℝ)) * (((173/250:ℚ)):ℝ)))) * (((1/7:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_79 bounded_11 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_81 : RatInterval := ⟨(2814807053/500000000000:ℚ), (7037017633/1250000000000:ℚ)⟩

private theorem bounded_81 : box_81.Contains ((((((1/100:ℚ)):ℝ) * (criticalQ - (((1:ℚ)):ℝ))) * (((173/250:ℚ)):ℝ)) + (((((criticalQ - (((1:ℚ)):ℝ)) * ((((2:ℚ)):ℝ) - criticalQ)) / ((((2:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - (((1/7:ℚ)):ℝ)) ^ ((((3:ℚ)):ℝ) - criticalQ)))) * ((((((1/2:ℚ)):ℝ) + (((1/100:ℚ)):ℝ)) * (((84/625:ℚ)):ℝ)) + (((((1/100:ℚ)):ℝ) * (((173/250:ℚ)):ℝ)) * (((173/250:ℚ)):ℝ)))) * (((1/7:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_add bounded_73 bounded_80) (by decide +kernel) (by decide +kernel)

private def box_82 : RatInterval := ⟨(269043527/100000000:ℚ), (269043527/100000000:ℚ)⟩

private theorem bounded_82 : box_82.Contains (((269043527/100000000:ℚ)):ℝ) := RatInterval.point_contains (269043527/100000000:ℚ)

private def box_83 : RatInterval := ⟨(894053/100000000:ℚ), (894053/100000000:ℚ)⟩

private theorem bounded_83 : box_83.Contains (((894053/100000000:ℚ)):ℝ) := RatInterval.point_contains (894053/100000000:ℚ)

private def box_84 : RatInterval := ⟨(1637501/6250000:ℚ), (1637501/6250000:ℚ)⟩

private theorem bounded_84 : box_84.Contains (((1637501/6250000:ℚ)):ℝ) := RatInterval.point_contains (1637501/6250000:ℚ)

private def box_85 : RatInterval := ⟨(8365889/25000000:ℚ), (8365889/25000000:ℚ)⟩

private theorem bounded_85 : box_85.Contains (((8365889/25000000:ℚ)):ℝ) := RatInterval.point_contains (8365889/25000000:ℚ)

private def box_86 : RatInterval := ⟨(562963/100000000:ℚ), (562963/100000000:ℚ)⟩

private theorem bounded_86 : box_86.Contains (((562963/100000000:ℚ)):ℝ) := RatInterval.point_contains (562963/100000000:ℚ)

private def box_87 : RatInterval := ⟨(59766511365379/10000000000000:ℚ), (2988325568269/500000000000:ℚ)⟩

private theorem bounded_87 : box_87.Contains ((((2:ℚ)):ℝ) / (((8365889/25000000:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_3 bounded_85 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_88 : RatInterval := ⟨(76335831245293/10000000000000:ℚ), (38167915622647/5000000000000:ℚ)⟩

private theorem bounded_88 : box_88.Contains ((((2:ℚ)):ℝ) / (((1637501/6250000:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_3 bounded_84 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_89 : RatInterval := ⟨(76078200034127/2000000000000:ℚ), (76078200034639/2000000000000:ℚ)⟩

private theorem bounded_89 : box_89.Contains ((((24:ℚ)):ℝ) * criticalQ) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_10 bounded_0 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_90 : RatInterval := ⟨(1136732151749307/5000000000000:ℚ), (2273464303513953/10000000000000:ℚ)⟩

private theorem bounded_90 : box_90.Contains (((((24:ℚ)):ℝ) * criticalQ) * ((((2:ℚ)):ℝ) / (((8365889/25000000:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_89 bounded_87 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_91 : RatInterval := ⟨(160797930142271/10000000000000:ℚ), (6431917205691/400000000000:ℚ)⟩

private theorem bounded_91 : box_91.Contains ((((269043527/100000000:ℚ)):ℝ) * ((((2:ℚ)):ℝ) / (((8365889/25000000:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_82 bounded_87 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_92 : RatInterval := ⟨(192206626387549/2000000000000:ℚ), (480516565968893/5000000000000:ℚ)⟩

private theorem bounded_92 : box_92.Contains (((((269043527/100000000:ℚ)):ℝ) * ((((2:ℚ)):ℝ) / (((8365889/25000000:ℚ)):ℝ))) * ((((2:ℚ)):ℝ) / (((8365889/25000000:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_91 bounded_87 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_93 : RatInterval := ⟨(328107792890207/2500000000000:ℚ), (82026948223513/625000000000:ℚ)⟩

private theorem bounded_93 : box_93.Contains ((((((24:ℚ)):ℝ) * criticalQ) * ((((2:ℚ)):ℝ) / (((8365889/25000000:ℚ)):ℝ))) - (((((269043527/100000000:ℚ)):ℝ) * ((((2:ℚ)):ℝ) / (((8365889/25000000:ℚ)):ℝ))) * ((((2:ℚ)):ℝ) / (((8365889/25000000:ℚ)):ℝ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_90 bounded_92) (by decide +kernel) (by decide +kernel)

private def box_94 : RatInterval := ⟨(76078200034127/2000000000000:ℚ), (76078200034639/2000000000000:ℚ)⟩

private theorem bounded_94 : box_94.Contains ((((24:ℚ)):ℝ) * criticalQ) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_10 bounded_0 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_95 : RatInterval := ⟨(2903746319625381/10000000000000:ℚ), (1451873159822481/5000000000000:ℚ)⟩

private theorem bounded_95 : box_95.Contains (((((24:ℚ)):ℝ) * criticalQ) * ((((2:ℚ)):ℝ) / (((1637501/6250000:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_94 bounded_88 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_96 : RatInterval := ⟨(6418019148347/312500000000:ℚ), (205376612747107/10000000000000:ℚ)⟩

private theorem bounded_96 : box_96.Contains ((((269043527/100000000:ℚ)):ℝ) * ((((2:ℚ)):ℝ) / (((1637501/6250000:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_82 bounded_88 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_97 : RatInterval := ⟨(783879722619641/5000000000000:ℚ), (783879722619663/5000000000000:ℚ)⟩

private theorem bounded_97 : box_97.Contains (((((269043527/100000000:ℚ)):ℝ) * ((((2:ℚ)):ℝ) / (((1637501/6250000:ℚ)):ℝ))) * ((((2:ℚ)):ℝ) / (((1637501/6250000:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_96 bounded_88 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_98 : RatInterval := ⟨(267197374877211/2000000000000:ℚ), (16699835930071/125000000000:ℚ)⟩

private theorem bounded_98 : box_98.Contains ((((((24:ℚ)):ℝ) * criticalQ) * ((((2:ℚ)):ℝ) / (((1637501/6250000:ℚ)):ℝ))) - (((((269043527/100000000:ℚ)):ℝ) * ((((2:ℚ)):ℝ) / (((1637501/6250000:ℚ)):ℝ))) * ((((2:ℚ)):ℝ) / (((1637501/6250000:ℚ)):ℝ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_95 bounded_97) (by decide +kernel) (by decide +kernel)

private def box_99 : RatInterval := ⟨(6562155857/50000000:ℚ), (6562155857/50000000:ℚ)⟩

private theorem bounded_99 : box_99.Contains (((6562155857/50000000:ℚ)):ℝ) := RatInterval.point_contains (6562155857/50000000:ℚ)

private def box_100 : RatInterval := ⟨(269043527/50000000:ℚ), (269043527/50000000:ℚ)⟩

private theorem bounded_100 : box_100.Contains ((((2:ℚ)):ℝ) * (((269043527/100000000:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_3 bounded_82 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_101 : RatInterval := ⟨(321595860284543/10000000000000:ℚ), (321595860284549/10000000000000:ℚ)⟩

private theorem bounded_101 : box_101.Contains (((((2:ℚ)):ℝ) * (((269043527/100000000:ℚ)):ℝ)) * ((((2:ℚ)):ℝ) / (((8365889/25000000:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_100 bounded_87 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_102 : RatInterval := ⟨(76078200034127/2000000000000:ℚ), (76078200034639/2000000000000:ℚ)⟩

private theorem bounded_102 : box_102.Contains ((((24:ℚ)):ℝ) * criticalQ) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_10 bounded_0 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_103 : RatInterval := ⟨(-14698784972163/2500000000000:ℚ), (-29397569943043/5000000000000:ℚ)⟩

private theorem bounded_103 : box_103.Contains ((((((2:ℚ)):ℝ) * (((269043527/100000000:ℚ)):ℝ)) * ((((2:ℚ)):ℝ) / (((8365889/25000000:ℚ)):ℝ))) - ((((24:ℚ)):ℝ) * criticalQ)) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_101 bounded_102) (by decide +kernel) (by decide +kernel)

private def box_104 : RatInterval := ⟨(269043527/50000000:ℚ), (269043527/50000000:ℚ)⟩

private theorem bounded_104 : box_104.Contains ((((2:ℚ)):ℝ) * (((269043527/100000000:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_3 bounded_82 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_105 : RatInterval := ⟨(6418019148347/156250000000:ℚ), (205376612747107/5000000000000:ℚ)⟩

private theorem bounded_105 : box_105.Contains (((((2:ℚ)):ℝ) * (((269043527/100000000:ℚ)):ℝ)) * ((((2:ℚ)):ℝ) / (((1637501/6250000:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_104 bounded_88 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_106 : RatInterval := ⟨(76078200034127/2000000000000:ℚ), (76078200034639/2000000000000:ℚ)⟩

private theorem bounded_106 : box_106.Contains ((((24:ℚ)):ℝ) * criticalQ) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_10 bounded_0 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_107 : RatInterval := ⟨(30362225321013/10000000000000:ℚ), (30362225323579/10000000000000:ℚ)⟩

private theorem bounded_107 : box_107.Contains ((((((2:ℚ)):ℝ) * (((269043527/100000000:ℚ)):ℝ)) * ((((2:ℚ)):ℝ) / (((1637501/6250000:ℚ)):ℝ))) - ((((24:ℚ)):ℝ) * criticalQ)) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_105 bounded_106) (by decide +kernel) (by decide +kernel)

private def box_108 : RatInterval := ⟨(2939757/500000:ℚ), (2939757/500000:ℚ)⟩

private theorem bounded_108 : box_108.Contains (((2939757/500000:ℚ)):ℝ) := RatInterval.point_contains (2939757/500000:ℚ)

private def box_109 : RatInterval := ⟨(8642171219049/250000000000:ℚ), (8642171219049/250000000000:ℚ)⟩

private theorem bounded_109 : box_109.Contains ((((2939757/500000:ℚ)):ℝ) * (((2939757/500000:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_108 bounded_108 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_110 : RatInterval := ⟨(6562155857/25000000:ℚ), (6562155857/25000000:ℚ)⟩

private theorem bounded_110 : box_110.Contains ((((2:ℚ)):ℝ) * (((6562155857/50000000:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_3 bounded_99 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_111 : RatInterval := ⟨(658485672039/5000000000000:ℚ), (1316971344079/10000000000000:ℚ)⟩

private theorem bounded_111 : box_111.Contains (((((2939757/500000:ℚ)):ℝ) * (((2939757/500000:ℚ)):ℝ)) / ((((2:ℚ)):ℝ) * (((6562155857/50000000:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_109 bounded_110 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_112 : RatInterval := ⟨(14110662022039/5000000000000:ℚ), (28221324044079/10000000000000:ℚ)⟩

private theorem bounded_112 : box_112.Contains ((((269043527/100000000:ℚ)):ℝ) + (((((2939757/500000:ℚ)):ℝ) * (((2939757/500000:ℚ)):ℝ)) / ((((2:ℚ)):ℝ) * (((6562155857/50000000:ℚ)):ℝ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_add bounded_82 bounded_111) (by decide +kernel) (by decide +kernel)

private def box_113 : RatInterval := ⟨(141106621/50000000:ℚ), (141106621/50000000:ℚ)⟩

private theorem bounded_113 : box_113.Contains (((141106621/50000000:ℚ)):ℝ) := RatInterval.point_contains (141106621/50000000:ℚ)

private def box_114 : RatInterval := ⟨(141106621/25000000:ℚ), (141106621/25000000:ℚ)⟩

private theorem bounded_114 : box_114.Contains ((((2:ℚ)):ℝ) * (((141106621/50000000:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_3 bounded_113 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_115 : RatInterval := ⟨(107256381/1562500000:ℚ), (686440838401/10000000000000:ℚ)⟩

private theorem bounded_115 : box_115.Contains ((((1637501/6250000:ℚ)):ℝ) * (((1637501/6250000:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_84 bounded_84 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_116 : RatInterval := ⟨(41112536756611/500000000000:ℚ), (822250735133419/10000000000000:ℚ)⟩

private theorem bounded_116 : box_116.Contains (((((2:ℚ)):ℝ) * (((141106621/50000000:ℚ)):ℝ)) / ((((1637501/6250000:ℚ)):ℝ) * (((1637501/6250000:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_114 bounded_115 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_117 : RatInterval := ⟨(8222507353/100000000:ℚ), (8222507353/100000000:ℚ)⟩

private theorem bounded_117 : box_117.Contains (((8222507353/100000000:ℚ)):ℝ) := RatInterval.point_contains (8222507353/100000000:ℚ)

private def box_118 : RatInterval := ⟨(7582857142857/10000000000000:ℚ), (3791428571429/5000000000000:ℚ)⟩

private theorem bounded_118 : box_118.Contains ((((1:ℚ)):ℝ) - (((((1:ℚ)):ℝ) + (((173/250:ℚ)):ℝ)) * (((1/7:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_2 bounded_16) (by decide +kernel) (by decide +kernel)

private def box_119 : RatInterval := ⟨(1/50:ℚ), (1/50:ℚ)⟩

private theorem bounded_119 : box_119.Contains ((((2:ℚ)):ℝ) * (((1/100:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_3 bounded_7 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_120 : RatInterval := ⟨(1195127/25000000:ℚ), (1195127/25000000:ℚ)⟩

private theorem bounded_120 : box_120.Contains ((((8365889/25000000:ℚ)):ℝ) * (((1/7:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_85 bounded_11 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_121 : RatInterval := ⟨(1695127/25000000:ℚ), (1695127/25000000:ℚ)⟩

private theorem bounded_121 : box_121.Contains (((((2:ℚ)):ℝ) * (((1/100:ℚ)):ℝ)) + ((((8365889/25000000:ℚ)):ℝ) * (((1/7:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_add bounded_119 bounded_120) (by decide +kernel) (by decide +kernel)

private def box_122 : RatInterval := ⟨(8042328571/10000000000000:ℚ), (2010582143/2500000000000:ℚ)⟩

private theorem bounded_122 : box_122.Contains ((((562963/100000000:ℚ)):ℝ) * (((1/7:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_86 bounded_11 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_123 : RatInterval := ⟨(686093128571/10000000000000:ℚ), (171523282143/2500000000000:ℚ)⟩

private theorem bounded_123 : box_123.Contains ((((((2:ℚ)):ℝ) * (((1/100:ℚ)):ℝ)) + ((((8365889/25000000:ℚ)):ℝ) * (((1/7:ℚ)):ℝ))) + ((((562963/100000000:ℚ)):ℝ) * (((1/7:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_add bounded_121 bounded_122) (by decide +kernel) (by decide +kernel)

private def box_124 : RatInterval := ⟨(1172883950209/10000000000000:ℚ), (1172883950233/10000000000000:ℚ)⟩

private theorem bounded_124 : box_124.Contains (((((((2:ℚ)):ℝ) * (((1/100:ℚ)):ℝ)) + ((((8365889/25000000:ℚ)):ℝ) * (((1/7:ℚ)):ℝ))) + ((((562963/100000000:ℚ)):ℝ) * (((1/7:ℚ)):ℝ))) / (criticalQ - (((1:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_123 bounded_9 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_125 : RatInterval := ⟨(400623324539/625000000000:ℚ), (6409973192649/10000000000000:ℚ)⟩

private theorem bounded_125 : box_125.Contains (((((1:ℚ)):ℝ) - (((((1:ℚ)):ℝ) + (((173/250:ℚ)):ℝ)) * (((1/7:ℚ)):ℝ))) - (((((((2:ℚ)):ℝ) * (((1/100:ℚ)):ℝ)) + ((((8365889/25000000:ℚ)):ℝ) * (((1/7:ℚ)):ℝ))) + ((((562963/100000000:ℚ)):ℝ) * (((1/7:ℚ)):ℝ))) / (criticalQ - (((1:ℚ)):ℝ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_118 bounded_124) (by decide +kernel) (by decide +kernel)

private def box_126 : RatInterval := ⟨(6409973/10000000:ℚ), (6409973/10000000:ℚ)⟩

private theorem bounded_126 : box_126.Contains (((6409973/10000000:ℚ)):ℝ) := RatInterval.point_contains (6409973/10000000:ℚ)

private def box_127 : RatInterval := ⟨(13547556456659/5000000000000:ℚ), (5419022582799/2000000000000:ℚ)⟩

private theorem bounded_127 : box_127.Contains (criticalQ / (criticalQ - (((1:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_0 bounded_9 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def lower_128 : PowerIntervalCertificate := ⟨⟨(8314537192329/10000000000000:ℚ), (8314537192371/10000000000000:ℚ)⟩, ⟨6409973, 5000000, -1⟩, ⟨8314537192329, 5000000000000, -1⟩, ⟨8314537192371, 5000000000000, -1⟩⟩
private def upper_128 : PowerIntervalCertificate := ⟨⟨(8314537192329/10000000000000:ℚ), (8314537192371/10000000000000:ℚ)⟩, ⟨6409973, 5000000, -1⟩, ⟨8314537192329, 5000000000000, -1⟩, ⟨8314537192371, 5000000000000, -1⟩⟩

private def box_128 : RatInterval := ⟨(8314537192329/10000000000000:ℚ), (8314537192371/10000000000000:ℚ)⟩

private theorem bounded_128 : box_128.Contains ((((6409973/10000000:ℚ)):ℝ) ^ ((((2:ℚ)):ℝ) - criticalQ)) := RatInterval.contains_rpow_of_certificates (left:=lower_128) (right:=upper_128) bounded_126 bounded_8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def box_129 : RatInterval := ⟨(8314537192329/5000000000000:ℚ), (8314537192371/5000000000000:ℚ)⟩

private theorem bounded_129 : box_129.Contains ((((2:ℚ)):ℝ) * ((((6409973/10000000:ℚ)):ℝ) ^ ((((2:ℚ)):ℝ) - criticalQ))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_3 bounded_128 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_130 : RatInterval := ⟨(3006781907589/5000000000000:ℚ), (601356381521/1000000000000:ℚ)⟩

private theorem bounded_130 : box_130.Contains ((((1:ℚ)):ℝ) / ((((2:ℚ)):ℝ) * ((((6409973/10000000:ℚ)):ℝ) ^ ((((2:ℚ)):ℝ) - criticalQ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_2 bounded_129 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_131 : RatInterval := ⟨(398643618479/1000000000000:ℚ), (1993218092411/5000000000000:ℚ)⟩

private theorem bounded_131 : box_131.Contains ((((1:ℚ)):ℝ) - ((((1:ℚ)):ℝ) / ((((2:ℚ)):ℝ) * ((((6409973/10000000:ℚ)):ℝ) ^ ((((2:ℚ)):ℝ) - criticalQ))))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_2 bounded_130) (by decide +kernel) (by decide +kernel)

private def box_132 : RatInterval := ⟨(5400646927431/5000000000000:ℚ), (10801293855219/10000000000000:ℚ)⟩

private theorem bounded_132 : box_132.Contains ((criticalQ / (criticalQ - (((1:ℚ)):ℝ))) * ((((1:ℚ)):ℝ) - ((((1:ℚ)):ℝ) / ((((2:ℚ)):ℝ) * ((((6409973/10000000:ℚ)):ℝ) ^ ((((2:ℚ)):ℝ) - criticalQ)))))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_127 bounded_131 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_133 : RatInterval := ⟨(5791/312500000000:ℚ), (46503/2500000000000:ℚ)⟩

private theorem bounded_133 : box_133.Contains ((((269043527/100000000:ℚ)):ℝ) - (((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) * ((((1:ℚ)):ℝ) + (((((173/250:ℚ)):ℝ) * (((173/250:ℚ)):ℝ)) / ((((2:ℚ)):ℝ) * (((32571/250000:ℚ)):ℝ))))) + (((((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) * ((((2:ℚ)):ℝ) - criticalQ)) / ((((6:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - (((((1:ℚ)):ℝ) + (((173/250:ℚ)):ℝ)) * (((1/7:ℚ)):ℝ))) ^ ((((3:ℚ)):ℝ) - criticalQ)))) * (((1/7:ℚ)):ℝ)) * (((((2:ℚ)):ℝ) * ((((1:ℚ)):ℝ) + (((173/250:ℚ)):ℝ))) + (((1:ℚ)):ℝ))))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_82 bounded_46) (by decide +kernel) (by decide +kernel)

private def box_134 : RatInterval := ⟨(148753/10000000000000:ℚ), (74399/5000000000000:ℚ)⟩

private theorem bounded_134 : box_134.Contains ((((((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) * (((32571/250000:ℚ)):ℝ)) / (((2:ℚ)):ℝ)) - (((((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) * ((((2:ℚ)):ℝ) - criticalQ)) / ((((6:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - (((((1:ℚ)):ℝ) + (((173/250:ℚ)):ℝ)) * (((1/7:ℚ)):ℝ))) ^ ((((3:ℚ)):ℝ) - criticalQ)))) * (((1/7:ℚ)):ℝ)) * (((((((2:ℚ)):ℝ) * ((((1:ℚ)):ℝ) + (((173/250:ℚ)):ℝ))) * (((173/250:ℚ)):ℝ)) * (((173/250:ℚ)):ℝ)) + (((1:ℚ)):ℝ)))) - ((((((24:ℚ)):ℝ) * (((1/100:ℚ)):ℝ)) * ((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / ((((2:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - (((1/7:ℚ)):ℝ)) ^ ((((2:ℚ)):ℝ) - criticalQ))))) * (((84/625:ℚ)):ℝ))) - (((894053/100000000:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_61 bounded_83) (by decide +kernel) (by decide +kernel)

private def box_135 : RatInterval := ⟨(84019/5000000000000:ℚ), (33619/2000000000000:ℚ)⟩

private theorem bounded_135 : box_135.Contains (((((((1/2:ℚ)):ℝ) - (((1/100:ℚ)):ℝ)) * (criticalQ - (((1:ℚ)):ℝ))) / (((((1:ℚ)):ℝ) + (((((1:ℚ)):ℝ) + (((173/250:ℚ)):ℝ)) * (((1/7:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ))) - (((1637501/6250000:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_66 bounded_84) (by decide +kernel) (by decide +kernel)

private def box_136 : RatInterval := ⟨(180981/10000000000000:ℚ), (36211/2000000000000:ℚ)⟩

private theorem bounded_136 : box_136.Contains ((((8365889/25000000:ℚ)):ℝ) - ((((((1/2:ℚ)):ℝ) + (((1/100:ℚ)):ℝ)) * (criticalQ - (((1:ℚ)):ℝ))) / (((((1:ℚ)):ℝ) - (((((1:ℚ)):ℝ) + (((173/250:ℚ)):ℝ)) * (((1/7:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_85 bounded_71) (by decide +kernel) (by decide +kernel)

private def box_137 : RatInterval := ⟨(19867/1250000000000:ℚ), (7947/500000000000:ℚ)⟩

private theorem bounded_137 : box_137.Contains ((((562963/100000000:ℚ)):ℝ) - ((((((1/100:ℚ)):ℝ) * (criticalQ - (((1:ℚ)):ℝ))) * (((173/250:ℚ)):ℝ)) + (((((criticalQ - (((1:ℚ)):ℝ)) * ((((2:ℚ)):ℝ) - criticalQ)) / ((((2:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - (((1/7:ℚ)):ℝ)) ^ ((((3:ℚ)):ℝ) - criticalQ)))) * ((((((1/2:ℚ)):ℝ) + (((1/100:ℚ)):ℝ)) * (((84/625:ℚ)):ℝ)) + (((((1/100:ℚ)):ℝ) * (((173/250:ℚ)):ℝ)) * (((173/250:ℚ)):ℝ)))) * (((1/7:ℚ)):ℝ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_86 bounded_81) (by decide +kernel) (by decide +kernel)

private def box_138 : RatInterval := ⟨(40207/2500000000000:ℚ), (11013/625000000000:ℚ)⟩

private theorem bounded_138 : box_138.Contains (((((((24:ℚ)):ℝ) * criticalQ) * ((((2:ℚ)):ℝ) / (((8365889/25000000:ℚ)):ℝ))) - (((((269043527/100000000:ℚ)):ℝ) * ((((2:ℚ)):ℝ) / (((8365889/25000000:ℚ)):ℝ))) * ((((2:ℚ)):ℝ) / (((8365889/25000000:ℚ)):ℝ)))) - (((6562155857/50000000:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_93 bounded_99) (by decide +kernel) (by decide +kernel)

private def box_139 : RatInterval := ⟨(4711140597211/2000000000000:ℚ), (294446287571/125000000000:ℚ)⟩

private theorem bounded_139 : box_139.Contains (((((((24:ℚ)):ℝ) * criticalQ) * ((((2:ℚ)):ℝ) / (((1637501/6250000:ℚ)):ℝ))) - (((((269043527/100000000:ℚ)):ℝ) * ((((2:ℚ)):ℝ) / (((1637501/6250000:ℚ)):ℝ))) * ((((2:ℚ)):ℝ) / (((1637501/6250000:ℚ)):ℝ)))) - (((6562155857/50000000:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_98 bounded_99) (by decide +kernel) (by decide +kernel)

private def box_140 : RatInterval := ⟨(27837/2500000000000:ℚ), (56957/5000000000000:ℚ)⟩

private theorem bounded_140 : box_140.Contains ((((2939757/500000:ℚ)):ℝ) + ((((((2:ℚ)):ℝ) * (((269043527/100000000:ℚ)):ℝ)) * ((((2:ℚ)):ℝ) / (((8365889/25000000:ℚ)):ℝ))) - ((((24:ℚ)):ℝ) * criticalQ))) := RatInterval.contains_of_endpoints (RatInterval.contains_add bounded_108 bounded_103) (by decide +kernel) (by decide +kernel)

private def box_141 : RatInterval := ⟨(58795139943043/5000000000000:ℚ), (29397569972163/2500000000000:ℚ)⟩

private theorem bounded_141 : box_141.Contains ((((2939757/500000:ℚ)):ℝ) - ((((((2:ℚ)):ℝ) * (((269043527/100000000:ℚ)):ℝ)) * ((((2:ℚ)):ℝ) / (((8365889/25000000:ℚ)):ℝ))) - ((((24:ℚ)):ℝ) * criticalQ))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_108 bounded_103) (by decide +kernel) (by decide +kernel)

private def box_142 : RatInterval := ⟨(89157365321013/10000000000000:ℚ), (89157365323579/10000000000000:ℚ)⟩

private theorem bounded_142 : box_142.Contains ((((2939757/500000:ℚ)):ℝ) + ((((((2:ℚ)):ℝ) * (((269043527/100000000:ℚ)):ℝ)) * ((((2:ℚ)):ℝ) / (((1637501/6250000:ℚ)):ℝ))) - ((((24:ℚ)):ℝ) * criticalQ))) := RatInterval.contains_of_endpoints (RatInterval.contains_add bounded_108 bounded_107) (by decide +kernel) (by decide +kernel)

private def box_143 : RatInterval := ⟨(28432914676421/10000000000000:ℚ), (28432914678987/10000000000000:ℚ)⟩

private theorem bounded_143 : box_143.Contains ((((2939757/500000:ℚ)):ℝ) - ((((((2:ℚ)):ℝ) * (((269043527/100000000:ℚ)):ℝ)) * ((((2:ℚ)):ℝ) / (((1637501/6250000:ℚ)):ℝ))) - ((((24:ℚ)):ℝ) * criticalQ))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_108 bounded_107) (by decide +kernel) (by decide +kernel)

private def box_144 : RatInterval := ⟨(12039/625000000000:ℚ), (192649/10000000000000:ℚ)⟩

private theorem bounded_144 : box_144.Contains ((((((1:ℚ)):ℝ) - (((((1:ℚ)):ℝ) + (((173/250:ℚ)):ℝ)) * (((1/7:ℚ)):ℝ))) - (((((((2:ℚ)):ℝ) * (((1/100:ℚ)):ℝ)) + ((((8365889/25000000:ℚ)):ℝ) * (((1/7:ℚ)):ℝ))) + ((((562963/100000000:ℚ)):ℝ) * (((1/7:ℚ)):ℝ))) / (criticalQ - (((1:ℚ)):ℝ)))) - (((6409973/10000000:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_125 bounded_126) (by decide +kernel) (by decide +kernel)

private def box_145 : RatInterval := ⟨(8222507353/10000000000:ℚ), (8222507353/10000000000:ℚ)⟩

private theorem bounded_145 : box_145.Contains ((((1/100:ℚ)):ℝ) * (((8222507353/100000000:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_7 bounded_117 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_146 : RatInterval := ⟨(1289393250931/5000000000000:ℚ), (2578786502219/10000000000000:ℚ)⟩

private theorem bounded_146 : box_146.Contains (((criticalQ / (criticalQ - (((1:ℚ)):ℝ))) * ((((1:ℚ)):ℝ) - ((((1:ℚ)):ℝ) / ((((2:ℚ)):ℝ) * ((((6409973/10000000:ℚ)):ℝ) ^ ((((2:ℚ)):ℝ) - criticalQ)))))) - ((((1/100:ℚ)):ℝ) * (((8222507353/100000000:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_132 bounded_145) (by decide +kernel) (by decide +kernel)

private theorem exact_rawAbove : 0<((((269043527/100000000:ℚ)):ℝ) - (((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) * ((((1:ℚ)):ℝ) + (((((173/250:ℚ)):ℝ) * (((173/250:ℚ)):ℝ)) / ((((2:ℚ)):ℝ) * (((32571/250000:ℚ)):ℝ))))) + (((((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) * ((((2:ℚ)):ℝ) - criticalQ)) / ((((6:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - (((((1:ℚ)):ℝ) + (((173/250:ℚ)):ℝ)) * (((1/7:ℚ)):ℝ))) ^ ((((3:ℚ)):ℝ) - criticalQ)))) * (((1/7:ℚ)):ℝ)) * (((((2:ℚ)):ℝ) * ((((1:ℚ)):ℝ) + (((173/250:ℚ)):ℝ))) + (((1:ℚ)):ℝ))))) := by
  have h : (0:ℝ)<(box_133.lo:ℝ) := by norm_num [box_133]
  exact h.trans_le bounded_133.1

private theorem exact_rawBelow : 0<((((((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) * (((32571/250000:ℚ)):ℝ)) / (((2:ℚ)):ℝ)) - (((((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) * ((((2:ℚ)):ℝ) - criticalQ)) / ((((6:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - (((((1:ℚ)):ℝ) + (((173/250:ℚ)):ℝ)) * (((1/7:ℚ)):ℝ))) ^ ((((3:ℚ)):ℝ) - criticalQ)))) * (((1/7:ℚ)):ℝ)) * (((((((2:ℚ)):ℝ) * ((((1:ℚ)):ℝ) + (((173/250:ℚ)):ℝ))) * (((173/250:ℚ)):ℝ)) * (((173/250:ℚ)):ℝ)) + (((1:ℚ)):ℝ)))) - ((((((24:ℚ)):ℝ) * (((1/100:ℚ)):ℝ)) * ((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / ((((2:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - (((1/7:ℚ)):ℝ)) ^ ((((2:ℚ)):ℝ) - criticalQ))))) * (((84/625:ℚ)):ℝ))) - (((894053/100000000:ℚ)):ℝ)) := by
  have h : (0:ℝ)<(box_134.lo:ℝ) := by norm_num [box_134]
  exact h.trans_le bounded_134.1

private theorem exact_slopeBelow : 0<(((((((1/2:ℚ)):ℝ) - (((1/100:ℚ)):ℝ)) * (criticalQ - (((1:ℚ)):ℝ))) / (((((1:ℚ)):ℝ) + (((((1:ℚ)):ℝ) + (((173/250:ℚ)):ℝ)) * (((1/7:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ))) - (((1637501/6250000:ℚ)):ℝ)) := by
  have h : (0:ℝ)<(box_135.lo:ℝ) := by norm_num [box_135]
  exact h.trans_le bounded_135.1

private theorem exact_slopeAbove : 0<((((8365889/25000000:ℚ)):ℝ) - ((((((1/2:ℚ)):ℝ) + (((1/100:ℚ)):ℝ)) * (criticalQ - (((1:ℚ)):ℝ))) / (((((1:ℚ)):ℝ) - (((((1:ℚ)):ℝ) + (((173/250:ℚ)):ℝ)) * (((1/7:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ)))) := by
  have h : (0:ℝ)<(box_136.lo:ℝ) := by norm_num [box_136]
  exact h.trans_le bounded_136.1

private theorem exact_noiseAbove : 0<((((562963/100000000:ℚ)):ℝ) - ((((((1/100:ℚ)):ℝ) * (criticalQ - (((1:ℚ)):ℝ))) * (((173/250:ℚ)):ℝ)) + (((((criticalQ - (((1:ℚ)):ℝ)) * ((((2:ℚ)):ℝ) - criticalQ)) / ((((2:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - (((1/7:ℚ)):ℝ)) ^ ((((3:ℚ)):ℝ) - criticalQ)))) * ((((((1/2:ℚ)):ℝ) + (((1/100:ℚ)):ℝ)) * (((84/625:ℚ)):ℝ)) + (((((1/100:ℚ)):ℝ) * (((173/250:ℚ)):ℝ)) * (((173/250:ℚ)):ℝ)))) * (((1/7:ℚ)):ℝ)))) := by
  have h : (0:ℝ)<(box_137.lo:ℝ) := by norm_num [box_137]
  exact h.trans_le bounded_137.1

private theorem exact_lossLo : 0<(((((((24:ℚ)):ℝ) * criticalQ) * ((((2:ℚ)):ℝ) / (((8365889/25000000:ℚ)):ℝ))) - (((((269043527/100000000:ℚ)):ℝ) * ((((2:ℚ)):ℝ) / (((8365889/25000000:ℚ)):ℝ))) * ((((2:ℚ)):ℝ) / (((8365889/25000000:ℚ)):ℝ)))) - (((6562155857/50000000:ℚ)):ℝ)) := by
  have h : (0:ℝ)<(box_138.lo:ℝ) := by norm_num [box_138]
  exact h.trans_le bounded_138.1

private theorem exact_lossHi : 0<(((((((24:ℚ)):ℝ) * criticalQ) * ((((2:ℚ)):ℝ) / (((1637501/6250000:ℚ)):ℝ))) - (((((269043527/100000000:ℚ)):ℝ) * ((((2:ℚ)):ℝ) / (((1637501/6250000:ℚ)):ℝ))) * ((((2:ℚ)):ℝ) / (((1637501/6250000:ℚ)):ℝ)))) - (((6562155857/50000000:ℚ)):ℝ)) := by
  have h : (0:ℝ)<(box_139.lo:ℝ) := by norm_num [box_139]
  exact h.trans_le bounded_139.1

private theorem exact_crossLo1 : 0<((((2939757/500000:ℚ)):ℝ) + ((((((2:ℚ)):ℝ) * (((269043527/100000000:ℚ)):ℝ)) * ((((2:ℚ)):ℝ) / (((8365889/25000000:ℚ)):ℝ))) - ((((24:ℚ)):ℝ) * criticalQ))) := by
  have h : (0:ℝ)<(box_140.lo:ℝ) := by norm_num [box_140]
  exact h.trans_le bounded_140.1

private theorem exact_crossLo2 : 0<((((2939757/500000:ℚ)):ℝ) - ((((((2:ℚ)):ℝ) * (((269043527/100000000:ℚ)):ℝ)) * ((((2:ℚ)):ℝ) / (((8365889/25000000:ℚ)):ℝ))) - ((((24:ℚ)):ℝ) * criticalQ))) := by
  have h : (0:ℝ)<(box_141.lo:ℝ) := by norm_num [box_141]
  exact h.trans_le bounded_141.1

private theorem exact_crossHi1 : 0<((((2939757/500000:ℚ)):ℝ) + ((((((2:ℚ)):ℝ) * (((269043527/100000000:ℚ)):ℝ)) * ((((2:ℚ)):ℝ) / (((1637501/6250000:ℚ)):ℝ))) - ((((24:ℚ)):ℝ) * criticalQ))) := by
  have h : (0:ℝ)<(box_142.lo:ℝ) := by norm_num [box_142]
  exact h.trans_le bounded_142.1

private theorem exact_crossHi2 : 0<((((2939757/500000:ℚ)):ℝ) - ((((((2:ℚ)):ℝ) * (((269043527/100000000:ℚ)):ℝ)) * ((((2:ℚ)):ℝ) / (((1637501/6250000:ℚ)):ℝ))) - ((((24:ℚ)):ℝ) * criticalQ))) := by
  have h : (0:ℝ)<(box_143.lo:ℝ) := by norm_num [box_143]
  exact h.trans_le bounded_143.1

private theorem exact_moveSpace : 0<((((((1:ℚ)):ℝ) - (((((1:ℚ)):ℝ) + (((173/250:ℚ)):ℝ)) * (((1/7:ℚ)):ℝ))) - (((((((2:ℚ)):ℝ) * (((1/100:ℚ)):ℝ)) + ((((8365889/25000000:ℚ)):ℝ) * (((1/7:ℚ)):ℝ))) + ((((562963/100000000:ℚ)):ℝ) * (((1/7:ℚ)):ℝ))) / (criticalQ - (((1:ℚ)):ℝ)))) - (((6409973/10000000:ℚ)):ℝ)) := by
  have h : (0:ℝ)<(box_144.lo:ℝ) := by norm_num [box_144]
  exact h.trans_le bounded_144.1

private theorem exact_moveGain : 0<(((criticalQ / (criticalQ - (((1:ℚ)):ℝ))) * ((((1:ℚ)):ℝ) - ((((1:ℚ)):ℝ) / ((((2:ℚ)):ℝ) * ((((6409973/10000000:ℚ)):ℝ) ^ ((((2:ℚ)):ℝ) - criticalQ)))))) - ((((1/100:ℚ)):ℝ) * (((8222507353/100000000:ℚ)):ℝ))) := by
  have h : (0:ℝ)<(box_146.lo:ℝ) := by norm_num [box_146]
  exact h.trans_le bounded_146.1

def seamDiagonalCaps0 : SeamDiagonalCaps := ⟨(269043527/100000000:ℚ), (894053/100000000:ℚ), (1637501/6250000:ℚ), (8365889/25000000:ℚ), (562963/100000000:ℚ), (6409973/10000000:ℚ), (6562155857/50000000:ℚ), (2939757/500000:ℚ), (141106621/50000000:ℚ), (8222507353/100000000:ℚ)⟩

theorem seamDiagonalCaps0_valid : seamDiagonalCaps0.Valid criticalQ (24:ℚ) (1/100:ℚ) (1/100:ℚ) (1/7:ℚ) (173/250:ℚ) (32571/250000:ℚ) (84/625:ℚ) := by
  refine ⟨by norm_num [seamDiagonalCaps0],by norm_num [seamDiagonalCaps0],by norm_num [seamDiagonalCaps0],by norm_num [seamDiagonalCaps0],
    by norm_num [seamDiagonalCaps0],by norm_num [seamDiagonalCaps0],by norm_num [seamDiagonalCaps0],by norm_num,?_,?_,?_,?_,?_,
    ?_,?_,?_,?_,by norm_num [seamDiagonalCaps0],by norm_num [seamDiagonalCaps0],by norm_num [seamDiagonalCaps0],?_,?_⟩

  · dsimp [seamDiagonalCaps0,seamCubicCap,seamQuadraticCap,seamNoiseCap,seamDescentGain]
    have H := exact_rawAbove
    push_cast at H ⊢
    simp only [div_eq_mul_inv,mul_inv_rev] at H ⊢
    nlinarith only [H]

  · dsimp [seamDiagonalCaps0,seamCubicCap,seamQuadraticCap,seamNoiseCap,seamDescentGain]
    have H := exact_rawBelow
    push_cast at H ⊢
    simp only [div_eq_mul_inv,mul_inv_rev] at H ⊢
    nlinarith only [H]

  · dsimp [seamDiagonalCaps0,seamCubicCap,seamQuadraticCap,seamNoiseCap,seamDescentGain]
    rw [show criticalQ-2 = -(2-criticalQ) by ring,Real.rpow_neg (by norm_num)]
    have H := exact_slopeBelow
    push_cast at H ⊢
    simp only [div_eq_mul_inv,mul_inv_rev] at H ⊢
    nlinarith only [H]

  · dsimp [seamDiagonalCaps0,seamCubicCap,seamQuadraticCap,seamNoiseCap,seamDescentGain]
    rw [show criticalQ-2 = -(2-criticalQ) by ring,Real.rpow_neg (by norm_num)]
    have H := exact_slopeAbove
    push_cast at H ⊢
    simp only [div_eq_mul_inv,mul_inv_rev] at H ⊢
    nlinarith only [H]

  · dsimp [seamDiagonalCaps0,seamCubicCap,seamQuadraticCap,seamNoiseCap,seamDescentGain]
    have H := exact_noiseAbove
    push_cast at H ⊢
    simp only [div_eq_mul_inv,mul_inv_rev] at H ⊢
    nlinarith only [H]

  · dsimp [seamDiagonalCaps0,seamCubicCap,seamQuadraticCap,seamNoiseCap,seamDescentGain]
    have H := exact_lossLo
    push_cast at H ⊢
    simp only [div_eq_mul_inv,mul_inv_rev] at H ⊢
    nlinarith only [H]

  · dsimp [seamDiagonalCaps0,seamCubicCap,seamQuadraticCap,seamNoiseCap,seamDescentGain]
    have H := exact_lossHi
    push_cast at H ⊢
    simp only [div_eq_mul_inv,mul_inv_rev] at H ⊢
    nlinarith only [H]

  · dsimp [seamDiagonalCaps0,seamCubicCap,seamQuadraticCap,seamNoiseCap,seamDescentGain]
    have l := exact_crossLo1
    have h := exact_crossLo2
    push_cast at l h ⊢
    exact abs_le.mpr ⟨by linarith only [l],by linarith only [h]⟩

  · dsimp [seamDiagonalCaps0,seamCubicCap,seamQuadraticCap,seamNoiseCap,seamDescentGain]
    have l := exact_crossHi1
    have h := exact_crossHi2
    push_cast at l h ⊢
    exact abs_le.mpr ⟨by linarith only [l],by linarith only [h]⟩

  · dsimp [seamDiagonalCaps0,seamCubicCap,seamQuadraticCap,seamNoiseCap,seamDescentGain]
    have H := exact_moveSpace
    push_cast at H ⊢
    simp only [div_eq_mul_inv,mul_inv_rev] at H ⊢
    nlinarith only [H]

  · dsimp [seamDiagonalCaps0,seamCubicCap,seamQuadraticCap,seamNoiseCap,seamDescentGain]
    rw [show criticalQ-2 = -(2-criticalQ) by ring,Real.rpow_neg (by norm_num)]
    have H := exact_moveGain
    push_cast at H ⊢
    simp only [div_eq_mul_inv,mul_inv_rev] at H ⊢
    nlinarith only [H]


end HlawkaSchatten.Threshold
end

open Set HlawkaSchatten.Threshold

theorem solution :
    ∀ e t d : ℝ, (0≤e ∧ e≤1/100) → (((77/500:ℚ):ℝ)≤t ∧ t≤((4/25:ℚ):ℝ)) →
    (0≤d ∧ d≤1/100) → ∀ x : Fin 3 → ℝ, (∀ i, ((7/8:ℚ):ℝ)≤x i ∧ x i≤1) →
    let D : ℝ := (24:ℚ)
    let z : Fin 3 → ℝ := x
    let w : Fin 4 → ℝ := ![1/2-d,(1/2+d-e)*(1-t),(1/2+d-e)*t,e]
    let a : Fin 3 → ℝ := ![w 2+e-e*(D*d)*t,w 1+e-e*(D*d)*(1-t),w 0-e+e*(D*d)]
    ∃ h : ℝ,
      (∑ i,w i*|(![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2] i-h)/2| ^
        (Real.log 3/Real.log 2))≤∑ j,a j*|z j|^(Real.log 3/Real.log 2) := by
  intro e t d he ht hd x hx
  have H : seamDiagonalCaps0.Valid criticalQ (24:ℚ) (1/100) (1/100) ((1/7:ℚ):ℝ)
      (1-2*((77/500:ℚ):ℝ)) (((77/500:ℚ):ℝ)*(1-((77/500:ℚ):ℝ))) (((4/25:ℚ):ℝ)*(1-((4/25:ℚ):ℝ))) := by
    convert seamDiagonalCaps0_valid using 1 <;> norm_num
  have Y (i : Fin 3) : x i∈Icc (1-((1/8:ℚ):ℝ)) 1 := by
    have h := hx i
    norm_num only [Set.mem_Icc,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] at h ⊢
    exact ⟨by linarith only [h.1],h.2⟩
  exact seam_quantitative_diagonal_normalized criticalQ_between_one_two.1 criticalQ_between_one_two.2.le
    H (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ht he.1 he.2 hd.1 hd.2 (by norm_num : ((1/8:ℚ):ℝ)<1) (by norm_num) x Y

#print axioms solution
