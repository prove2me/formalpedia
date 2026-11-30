-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_zero_width_near_half_compressed_slab_1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:49:15.670103+00:00
-- url     : https://prove2.me/submissions/05baac85-8784-4e7e-9b3e-a8d315daa211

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
import Theorems.hex_ea.hex_40.Thm_HlawkaSchatten_LpThreshold_critical_zero_width_near_half_compressed_slab_1_packet_0
import Theorems.hex_ca.hex_dc.Thm_HlawkaSchatten_LpThreshold_critical_zero_width_near_half_compressed_slab_1_packet_1
import Theorems.hex_0a.hex_6b.Thm_HlawkaSchatten_LpThreshold_critical_zero_width_near_half_compressed_slab_1_packet_2
import Theorems.hex_99.hex_94.Thm_HlawkaSchatten_LpThreshold_critical_zero_width_near_half_compressed_slab_1_packet_3
import Theorems.hex_8f.hex_03.Thm_HlawkaSchatten_LpThreshold_critical_zero_width_near_half_compressed_slab_1_packet_4
import Theorems.hex_e6.hex_20.Thm_HlawkaSchatten_LpThreshold_critical_zero_width_near_half_compressed_slab_1_packet_5
import Theorems.hex_aa.hex_98.Thm_HlawkaSchatten_LpThreshold_critical_zero_width_near_half_compressed_slab_1_packet_6
import Theorems.hex_4b.hex_2f.Thm_HlawkaSchatten_LpThreshold_critical_zero_width_near_half_compressed_slab_1_packet_7
import Theorems.hex_a8.hex_93.Thm_HlawkaSchatten_LpThreshold_critical_zero_width_near_half_compressed_slab_1_packet_8
import Theorems.hex_62.hex_8a.Thm_HlawkaSchatten_LpThreshold_critical_zero_width_near_half_compressed_slab_1_packet_9
import Theorems.hex_8f.hex_cb.Thm_HlawkaSchatten_LpThreshold_critical_zero_width_near_half_compressed_slab_1_packet_10
import Theorems.hex_51.hex_1f.Thm_HlawkaSchatten_LpThreshold_critical_zero_width_near_half_compressed_slab_1_packet_11
import Theorems.hex_07.hex_f5.Thm_HlawkaSchatten_LpThreshold_critical_zero_width_near_half_compressed_slab_1_packet_12
import Theorems.hex_86.hex_37.Thm_HlawkaSchatten_LpThreshold_critical_zero_width_near_half_compressed_slab_1_packet_13
import Theorems.hex_ff.hex_5d.Thm_HlawkaSchatten_LpThreshold_critical_zero_width_near_half_compressed_slab_1_packet_14
import Theorems.hex_ff.hex_ee.Thm_HlawkaSchatten_LpThreshold_critical_zero_width_near_half_compressed_slab_1_packet_15
import Theorems.hex_ae.hex_94.Thm_HlawkaSchatten_LpThreshold_critical_zero_width_near_half_compressed_slab_1_packet_16
import Theorems.hex_2d.hex_92.Thm_HlawkaSchatten_LpThreshold_critical_zero_width_near_half_compressed_slab_1_packet_17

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
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

theorem signedMoment_abs_sub_bound {q x y : ℝ} (hq : 1<q) (h₂ : q≤2) :
    |signedMoment q y-signedMoment q x|≤2^(2-q)*|y-x|^(q-1) := by
  rcases le_total x y with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (signedMoment_mono hq.le h)),abs_of_nonneg (sub_nonneg.mpr h)]
    exact signedMoment_sub_bound hq h₂ h
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (signedMoment_mono hq.le h)),
      abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
    exact signedMoment_sub_bound hq h₂ h

private theorem multiply_power_sub_one {x q : ℝ} (_hx : 0≤x) (hq : 0<q) :
    x*x^(q-1)=x^q := by
  by_cases h0 : x=0
  · simp [h0,Real.zero_rpow hq.ne']
  · rw [mul_comm,← Real.rpow_add_one h0]
    congr 1
    ring

theorem moment_taylor_upper {q : ℝ} (hq : 1<q) (h₂ : q≤2) (x d : ℝ) :
    moment q (x+d)≤moment q x+q*signedMoment q x*d+2^(2-q)*moment q d := by
  let C := 2^(2-q)*moment q d
  let f := fun t : ℝ => (moment q x+q*signedMoment q x*d*t+C*t^q)-moment q (x+d*t)
  have hder (t : ℝ) :
      HasDerivAt f (C*q*t^(q-1)-q*d*(signedMoment q (x+d*t)-signedMoment q x)) t := by
    have hA := ((hasDerivAt_id t).const_mul (q*signedMoment q x*d)).const_add (moment q x)
    have hB := (Real.hasDerivAt_rpow_const (x:=t) (p:=q) (Or.inr hq.le)).const_mul C
    have hD : HasDerivAt (fun s : ℝ => x+d*s) d t := by
      simpa only [id_eq,mul_one] using ((hasDerivAt_id t).const_mul d).const_add x
    have hE := (hasDerivAt_moment hq _).comp t hD
    convert (hA.add hB).sub hE using 1 <;> first | rfl | ring
  have hf : MonotoneOn f (Icc (0:ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t _ => (hder t).continuousAt.continuousWithinAt)
      (fun t _ => (hder t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht₀ := (interior_subset ht : t∈Icc (0:ℝ) 1).1
    have hq₀ : 0<q := zero_lt_one.trans hq
    let g := signedMoment q (x+d*t)-signedMoment q x
    have H : |g|≤2^(2-q)*(|d|^(q-1)*t^(q-1)) := by
      have H := signedMoment_abs_sub_bound (x:=x) (y:=x+d*t) hq h₂
      simpa only [g,add_sub_cancel_left,abs_mul,abs_of_nonneg ht₀,
        Real.mul_rpow (abs_nonneg d) ht₀] using H
    have HH : q*d*g≤C*q*t^(q-1) := by
      calc
        q*d*g = q*(d*g) := by ring
        _ ≤ q*(|d| * |g|) := mul_le_mul_of_nonneg_left
          (by rw [←abs_mul]; exact le_abs_self _) hq₀.le
        _ ≤ q*(|d| * (2^(2-q)*(|d|^(q-1)*t^(q-1)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left H (abs_nonneg _)) hq₀.le
        _ = C*q*t^(q-1) := by
          dsimp [C,moment]
          calc
            _ = ((2:ℝ)^(2-q))*(|d| * |d|^(q-1))*q*t^(q-1) := by ring
            _ = _ := by rw [multiply_power_sub_one (abs_nonneg d) hq₀]
    rw [(hder t).deriv]
    exact sub_nonneg.mpr HH
  have H := hf (show (0:ℝ)∈Icc 0 1 by norm_num)
    (show (1:ℝ)∈Icc 0 1 by norm_num) zero_le_one
  simpa only [f,Real.zero_rpow (by linarith only [hq] : q≠0),mul_zero,add_zero,sub_self,
    Real.one_rpow,mul_one,sub_nonneg] using H

/-- A weighted collection of translated moments gains a power of its center gradient. -/
theorem weighted_moment_descent {ι : Type*} [Fintype ι] {q A : ℝ}
    (hq : 1<q) (h₂ : q≤2) (hA : 2^(2-q)≤A)
    (w x u : ι → ℝ) (hw : ∀ i,0≤w i) (hs : ∑ i,w i=1) (hu : ∀ i,|u i|=1) :
    let g := ∑ i,w i*u i*signedMoment q (x i)
    ∃ s : ℝ, (∑ i,w i*moment q (x i+u i*s))≤
      (∑ i,w i*moment q (x i))-(q-1)*(|g|^(q/(q-1))/A^(1/(q-1))) := by
  intro g
  let R : ℝ := 1/(q-1)
  let b := (|g|/A)^R
  let s := if 0≤g then -b else b
  have hA₀ : 0<A := (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _).trans_le hA
  have hR : R*(q-1)=1 := by
    dsimp [R]
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr hq.ne')
  have hb : 0≤b := Real.rpow_nonneg (div_nonneg (abs_nonneg _) hA₀.le) _
  have hB : b^(q-1)=|g|/A := by
    dsimp only [b]
    rw [← Real.rpow_mul (div_nonneg (abs_nonneg _) hA₀.le),hR,Real.rpow_one]
  have hp : 0<q := zero_lt_one.trans hq
  have hP : A*b^q=|g| * b := by
    rw [← multiply_power_sub_one hb hp,hB]
    field_simp [hA₀.ne']
  have hS : |s|=b := by
    dsimp only [s]
    split <;> simp [abs_of_nonneg hb]
  have hGs : g*s= -(|g| * b) := by
    dsimp only [s]
    split
    · rw [abs_of_nonneg ‹0≤g›]; ring
    · rw [abs_of_neg (lt_of_not_ge ‹¬0≤g›)]; ring
  have hExp : R+1=q/(q-1) := by
    dsimp [R]
    field_simp [sub_ne_zero.mpr hq.ne']
    <;> ring
  have hGain : |g| * b=|g|^(q/(q-1))/A^R := by
    dsimp only [b]
    rw [Real.div_rpow (abs_nonneg _) hA₀.le,←mul_div_assoc,←hExp,mul_comm |g|]
    by_cases hg : g=0
    · have hr : 0<R+1 := by dsimp [R]; positivity
      simp [hg,Real.zero_rpow hr.ne']
    · rw [Real.rpow_add_one (abs_ne_zero.mpr hg)]
  refine ⟨s,?_⟩
  have upper (i : ι) :
      moment q (x i+u i*s)≤moment q (x i) + q*s*(u i*signedMoment q (x i))+A*b^q := by
    have H := moment_taylor_upper hq h₂ (x i) (u i*s)
    have hpw : moment q (u i*s)=b^q := by rw [moment,abs_mul,hu i,one_mul,hS]
    rw [hpw] at H
    have hPow := mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg hb q)
    linarith only [H,hPow,show q * signedMoment q (x i) * (u i*s)=q*s*(u i*signedMoment q (x i)) by ring]
  calc
    _ ≤ ∑ i,w i*(moment q (x i) + q*s*(u i*signedMoment q (x i))+A*b^q) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (upper i) (hw i)
    _ = (∑ i,w i*moment q (x i))+q*(g*s)+A*b^q := by
      simp_rw [mul_add,Finset.sum_add_distrib]
      have h (i : ι) : w i*(q*s*(u i*signedMoment q (x i)))=q*s*(w i*u i*signedMoment q (x i)) := by ring
      simp_rw [h,← Finset.mul_sum,← Finset.sum_mul,hs,one_mul]
      change _ = (∑ i,w i*moment q (x i))+q*(g*s)+A*b^q
      ring
    _ = _ := by
      rw [hGs,hP,← hGain]
      ring


end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold
open Set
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
namespace HlawkaSchatten.Threshold
open Set
def AdaptiveCornerCheck (main : Fin 3) (profiles : List RayProfile) (q : ℝ) (r : RayRectangle) : Prop :=
  ∀ x y : ℝ, r.horizontal.Contains x → r.vertical.Contains y →
    ∃ h, profiles.Forall (fun p => RayBudget q (fun i => (p.weights i:ℝ))
      (fun j => (p.coefficients j:ℝ)) (rayPoint main x y) h)

end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

noncomputable def seamLinearScore (D e τ d : ℝ) (u : Fin 4 → ℝ) (v : Fin 3 → ℝ) : ℝ :=
  (∑ i,seamWeights e τ d i*u i) + (∑ j,seamCoefficients D e τ d j*v j)

private theorem seam_blend_linear_le {θ cap : ℝ} {u w w₀ w₁ : Fin 4 → ℝ} {v a a₀ a₁ : Fin 3 → ℝ}
    (hθ : 0≤θ) (hθ₁ : θ≤1) (W : ∀ i, w i=θ*w₀ i+(1-θ)*w₁ i)
    (A : ∀ j, a j=θ*a₀ j+(1-θ)*a₁ j)
    (b₀ : (∑ i,w₀ i*u i)+(∑ j,a₀ j*v j)≤cap)
    (b₁ : (∑ i,w₁ i*u i)+(∑ j,a₁ j*v j)≤cap) : (∑ i,w i*u i)+(∑ j,a j*v j)≤cap := by
  have H := add_le_add (mul_le_mul_of_nonneg_left b₀ hθ) (mul_le_mul_of_nonneg_left b₁ (sub_nonneg.mpr hθ₁))
  simp only [W,A,add_mul,mul_assoc,Finset.sum_add_distrib,←Finset.mul_sum]
  nlinarith only [H]

theorem seam_parameter_endpoint_linear_upper {D e τ d e₀ e₁ t₀ t₁ d₀ d₁ cap : ℝ}
    (u : Fin 4 → ℝ) (v : Fin 3 → ℝ)
    (he₀ : e₀≤e) (he₁ : e≤e₁) (ht₀ : t₀≤τ) (ht₁ : τ≤t₁) (hd₀ : d₀≤d) (hd₁ : d≤d₁)
    (corners : ∀ i j k : Fin 2, seamLinearScore D (![e₀,e₁] i) (![t₀,t₁] j) (![d₀,d₁] k) u v≤cap) :
    seamLinearScore D e τ d u v≤cap := by
  obtain ⟨a,ha,ha',haE⟩ := exists_blend he₀ he₁
  obtain ⟨b,hb,hb',hbT⟩ := exists_blend ht₀ ht₁
  obtain ⟨c,hc,hc',hcD⟩ := exists_blend hd₀ hd₁
  have mixE (j k : Fin 2) : seamLinearScore D e (![t₀,t₁] j) (![d₀,d₁] k) u v≤cap := by
    refine seam_blend_linear_le ha ha' ?_ ?_ (corners 0 j k) (corners 1 j k)
    · intro i
      fin_cases i <;> simp [seamWeights,Matrix.cons_val_two,Matrix.cons_val_three,haE] <;> ring
    · intro i
      fin_cases i <;> simp [seamWeights,seamCoefficients,Matrix.cons_val_two,Matrix.cons_val_three,haE] <;> ring
  have mixT (k : Fin 2) : seamLinearScore D e τ (![d₀,d₁] k) u v≤cap := by
    refine seam_blend_linear_le hb hb' ?_ ?_ (mixE 0 k) (mixE 1 k)
    · intro i
      fin_cases i <;> simp [seamWeights,Matrix.cons_val_two,Matrix.cons_val_three,hbT] <;> ring
    · intro i
      fin_cases i <;> simp [seamWeights,seamCoefficients,Matrix.cons_val_two,Matrix.cons_val_three,hbT] <;> ring
  refine seam_blend_linear_le hc hc' ?_ ?_ (mixT 0) (mixT 1)
  · intro i
    fin_cases i <;> simp [seamWeights,Matrix.cons_val_two,Matrix.cons_val_three,hcD] <;> ring
  · intro i
    fin_cases i <;> simp [seamWeights,seamCoefficients,Matrix.cons_val_two,Matrix.cons_val_three,hcD] <;> ring

theorem seam_parameter_endpoint_mix {q D e τ d e₀ e₁ t₀ t₁ d₀ d₁ h : ℝ} (x : Fin 3 → ℝ)
    (he₀ : e₀≤e) (he₁ : e≤e₁) (ht₀ : t₀≤τ) (ht₁ : τ≤t₁) (hd₀ : d₀≤d) (hd₁ : d≤d₁)
    (corners : ∀ i j k : Fin 2,
      RayBudget q (seamWeights (![e₀,e₁] i) (![t₀,t₁] j) (![d₀,d₁] k))
        (seamCoefficients D (![e₀,e₁] i) (![t₀,t₁] j) (![d₀,d₁] k)) x h) :
    RayBudget q (seamWeights e τ d) (seamCoefficients D e τ d) x h := by
  let U (i : Fin 4) := moment q ((signCenters (x 0) (x 1) (x 2) i-h)/2)
  let V (j : Fin 3) := -(moment q (x j))
  have H := seam_parameter_endpoint_linear_upper (cap:=0) U V he₀ he₁ ht₀ ht₁ hd₀ hd₁ (D:=D)
    (fun i j k => by
      simpa only [seamLinearScore,RayBudget,U,V,mul_neg,Finset.sum_neg_distrib,←sub_eq_add_neg,sub_nonpos] using corners i j k)
  simpa only [seamLinearScore,RayBudget,U,V,mul_neg,Finset.sum_neg_distrib,←sub_eq_add_neg,sub_nonpos] using H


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

def rayLeafFromScaled (trial : RayTrial) (data : Fin (4+3) → PackedPowerRow)
    (r : RayRectangle) (main : Fin 3) : RayLeaf :=
  ⟨trial,fun i =>
    let center := trial.midpoints r main i
    let rx := (r.horizontal.hi-r.horizontal.lo)/2
    let ry := (r.vertical.hi-r.vertical.lo)/2
    let range := affineArgumentInterval center (trial.first main i) (trial.second main i) rx ry
    ⟨powerIntervalFromScaled |center| (data i).center,
      powerIntervalFromScaled |range.lo| (data i).left,
      powerIntervalFromScaled |range.hi| (data i).right⟩⟩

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
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 4500000

abbrev SeamParameterBox := Fin 3 → RatInterval

def SeamParameterBox.Contains (b : SeamParameterBox) (v : Fin 3 → ℝ) : Prop :=
  ∀ i,(b i).Contains (v i)

def SeamParameterBox.half (b : SeamParameterBox) (i : Fin 3) (right : Bool) : SeamParameterBox :=
  let z := ((b i).lo+(b i).hi)/2
  Function.update b i (if right then ⟨z,(b i).hi⟩ else ⟨(b i).lo,z⟩)

theorem SeamParameterBox.half_covers {b : SeamParameterBox} {v : Fin 3 → ℝ}
    (hv : b.Contains v) (i : Fin 3) : ∃ side, (b.half i side).Contains v := by
  let z : ℚ := ((b i).lo+(b i).hi)/2
  rcases le_total (v i) (z:ℝ) with h | h
  · refine ⟨false,fun j => ?_⟩
    by_cases he : j=i
    · subst j
      simpa [SeamParameterBox.half,RatInterval.Contains,z] using
        (show ((b i).lo:ℝ)≤v i ∧ v i≤(z:ℝ) from ⟨(hv i).1,h⟩)
    · simpa [SeamParameterBox.half,Function.update_of_ne he] using hv j
  · refine ⟨true,fun j => ?_⟩
    by_cases he : j=i
    · subst j
      simpa [SeamParameterBox.half,RatInterval.Contains,z] using
        (show (z:ℝ)≤v i ∧ v i≤((b i).hi:ℝ) from ⟨h,(hv i).2⟩)
    · simpa [SeamParameterBox.half,Function.update_of_ne he] using hv j

def seamParameterEndpoint (p : SeamParameterBox) (coordinate : Fin 3) (endPoint : Fin 2) : ℚ :=
  ![(p coordinate).lo,(p coordinate).hi] endPoint

def seamRawWeights (D t d : ℚ) : Fin 4 → ℚ :=
  ![D*d*t-1,D*d*(1-t)-1,1-D*d,1]

def seamGradientWeights (e t d : ℚ) : Fin 4 → ℚ :=
  ![-(1/2+d-e)*t,-(1/2+d-e)*(1-t),1/2-d,e]

def seamCellRange (r : RayRectangle) (main : Fin 3) (i : Fin 4) : RatInterval :=
  affineArgumentInterval (omittedCornerCenter r main i) (omittedCornerX main i) (omittedCornerY main i)
    r.horizontal.radius r.vertical.radius

def seamCellRawUpper (r : RayRectangle) (main : Fin 3) (data : Fin 4 → PackedPowerRow)
    (qUpper D t d : ℚ) : ℚ :=
  let powers := omittedCornerPowerRows r main data
  affinePowerBound (seamRawWeights D t d) (omittedCornerX main) (omittedCornerY main)
    (fun i => (powers i).center.values) (fun i => (powers i).slopes (seamCellRange r main i))
    r.horizontal.radius r.vertical.radius qUpper

def seamCellGradientRange (r : RayRectangle) (main : Fin 3) (data : Fin 4 → PackedPowerRow)
    (e t d : ℚ) : RatInterval :=
  RatInterval.sum fun i =>
    ((omittedCornerPowerRows r main data i).slopes (seamCellRange r main i)).scale
      (seamGradientWeights e t d i)

def RatInterval.absLower (I : RatInterval) : ℚ := max 0 (max I.lo (-I.hi))

theorem RatInterval.abs_lower_le {x : ℝ} {I : RatInterval} (h : I.Contains x) :
    (I.absLower:ℝ)≤|x| := by
  simp only [RatInterval.absLower,Rat.cast_max,Rat.cast_zero,Rat.cast_neg,max_le_iff]
  exact ⟨abs_nonneg _,h.1.trans (le_abs_self _),(neg_le_neg h.2).trans (neg_le_abs _)⟩

structure SeamGradientCell where
  rawUpper : ℚ
  gradientRange : RatInterval
  separation : ℚ
  powers : Fin 4 → PackedPowerRow

def SeamGradientCell.Valid (s : SeamGradientCell) (p : SeamParameterBox) (r : RayRectangle)
    (main : Fin 3) (D lo hi : ℚ) : Prop :=
  (∀ i, (omittedCornerPowerRows r main s.powers i).Valid (omittedCornerCenter r main i)
    (seamCellRange r main i) lo hi) ∧
  (∀ i : Fin 4, s.separation≤(seamCellRange r main i).absLower) ∧
  (∀ j k : Fin 2, seamCellRawUpper r main s.powers hi D
    (seamParameterEndpoint p 0 j) (seamParameterEndpoint p 1 k) ≤ s.rawUpper) ∧
  ∀ i j k : Fin 2,
    let range := seamCellGradientRange r main s.powers
      (seamParameterEndpoint p 2 i) (seamParameterEndpoint p 0 j) (seamParameterEndpoint p 1 k)
    s.gradientRange.lo≤range.lo ∧ range.hi≤s.gradientRange.hi

instance (s : SeamGradientCell) (p : SeamParameterBox) (r : RayRectangle) (main : Fin 3) (D lo hi : ℚ) :
    Decidable (s.Valid p r main D lo hi) := by
  unfold SeamGradientCell.Valid
  infer_instance

private theorem seam_omitted_gradient_odd (q : ℝ) (hq : 1<q) (x : ℝ) :
    signedMoment q (-x) = -signedMoment q x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · simp [signedMoment,not_le.mpr h,neg_nonneg.mpr h.le]
  · simp [signedMoment,Real.zero_rpow (sub_pos.mpr hq).ne']
  · simp [signedMoment,h.le,not_le.mpr (neg_lt_zero.mpr h)]

private theorem seam_raw_as_rows (q : ℝ) (D t d : ℚ) (x : Fin 3 → ℝ) :
    seamDefect q D t d x = ∑ i,(seamRawWeights D t d i:ℝ)*moment q (omittedCornerArgs x i) := by
  rw [Fin.sum_univ_four]
  simp [seamRawWeights,seamDefect,omittedCornerArgs,Matrix.cons_val_two,Matrix.cons_val_three]
  ring

private theorem seam_gradient_as_rows {q : ℝ} (hq : 1<q) (e t d : ℚ) (x : Fin 3 → ℝ) :
    seamGrad q (seamWeights e t d) x =
      ∑ i,(seamGradientWeights e t d i:ℝ)*signedMoment q (omittedCornerArgs x i) := by
  rw [seamGrad,Fin.sum_univ_four,Fin.sum_univ_four]
  simp [seamGradientWeights,seamWeights,seamArguments,omittedCornerArgs,Matrix.cons_val_two,
    Matrix.cons_val_three,seam_omitted_gradient_odd q hq]
  ring

private theorem seam_raw_linear (q D t d : ℝ) (x : Fin 3 → ℝ) :
    seamLinearScore D 1 t d (fun i => moment q (seamArguments x i)) (fun j => -moment q (x j)) =
      seamDefect q D t d x := by
  simpa only [seamLinearScore,shiftedMoment,mul_neg,Finset.sum_neg_distrib,sub_eq_add_neg,
    neg_zero,add_zero,one_mul] using seam_unshifted_defect q D 1 t d x

private theorem seam_gradient_linear (q e t d z : ℝ) (x : Fin 3 → ℝ) :
    seamLinearScore 0 e t d (fun i => z*signedMoment q (seamArguments x i)) (fun _ => 0) =
      z*seamGrad q (seamWeights e t d) x := by
  simp only [seamLinearScore,seamGrad,mul_zero,Finset.sum_const_zero,add_zero,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem SeamGradientCell.bounds {q : ℝ} {lo hi D : ℚ} {p : SeamParameterBox} {r : RayRectangle}
    {main : Fin 3} {s : SeamGradientCell} {e t d x y : ℝ}
    (hlo : 1<lo) (hl : (lo:ℝ)≤q) (hh : q≤(hi:ℝ)) (valid : s.Valid p r main D lo hi)
    (hp : p.Contains ![t,d,e]) (hx : r.horizontal.Contains x) (hy : r.vertical.Contains y) :
    seamDefect q D t d (rayPoint main x y)≤(s.rawUpper:ℝ) ∧
      s.gradientRange.Contains (seamGrad q (seamWeights e t d) (rayPoint main x y)) ∧
      ∀ i, (s.separation:ℝ)≤|seamArguments (rayPoint main x y) i| := by
  let R := rayPoint main x y
  have hq : 1<q := (show (1:ℝ)<lo by exact_mod_cast hlo).trans_le hl
  have H (i : Fin 4) := PowerRowCertificate.sound (valid.1 i) hlo hl hh
  have hrange (i : Fin 4) : (seamCellRange r main i).Contains (omittedCornerArgs R i) := by
    rw [show omittedCornerArgs R i=omittedCornerArgs (rayPoint main x y) i from rfl,omittedCornerArgs_affine]
    exact affineArgument_contains (omittedCorner_centered hx) (omittedCorner_centered hy)
  have hRaw (u v : ℚ) :
      seamDefect q D u v R≤(seamCellRawUpper r main s.powers hi D u v:ℝ) := by
    rw [seam_raw_as_rows]
    have upper := affinePowerBound_sound hq (seamRawWeights D u v) (omittedCornerCenter r main)
      (omittedCornerX main) (omittedCornerY main) (fun i => (omittedCornerPowerRows r main s.powers i).center.values)
      (fun i => (omittedCornerPowerRows r main s.powers i).slopes (seamCellRange r main i))
      hh (fun i => (H i).1) (fun i => (H i).2) (omittedCorner_centered hx) (omittedCorner_centered hy)
    unfold affinePowerSum at upper
    simp_rw [← omittedCornerArgs_affine] at upper
    exact upper
  have hGrad (a u v : ℚ) :
      (seamCellGradientRange r main s.powers a u v).Contains (seamGrad q (seamWeights a u v) R) := by
    rw [seam_gradient_as_rows hq]
    exact RatInterval.contains_sum fun i =>
      RatInterval.contains_scale ((H i).2 _ (hrange i)) (seamGradientWeights a u v i)
  have ht : (p 0).Contains t := hp 0
  have hd : (p 1).Contains d := hp 1
  have he : (p 2).Contains e := hp 2
  have castEndpoint (i : Fin 3) (j : Fin 2) :
      (seamParameterEndpoint p i j:ℝ) = ![((p i).lo:ℝ),((p i).hi:ℝ)] j := by
    fin_cases j <;> rfl
  refine ⟨?_,⟨?_,?_⟩,?_⟩
  · rw [← seam_raw_linear]
    apply seam_parameter_endpoint_linear_upper _ _ (le_refl (1:ℝ)) (le_refl (1:ℝ))
      ht.1 ht.2 hd.1 hd.2
    intro i j k
    rw [show (![1,1] i:ℝ)=1 by fin_cases i <;> rfl,←castEndpoint,←castEndpoint,seam_raw_linear]
    exact (hRaw _ _).trans (by exact_mod_cast valid.2.2.1 j k)
  · have lower := seam_parameter_endpoint_linear_upper (D:=0) (cap:=-(s.gradientRange.lo:ℝ))
      (fun i => (-1:ℝ)*signedMoment q (seamArguments R i)) (fun _ => 0) he.1 he.2 ht.1 ht.2 hd.1 hd.2
      (fun i j k => by
        rw [←castEndpoint,←castEndpoint,←castEndpoint,seam_gradient_linear,neg_one_mul,neg_le_neg_iff]
        exact (show (s.gradientRange.lo:ℝ)≤(seamCellGradientRange r main s.powers
          (seamParameterEndpoint p 2 i) (seamParameterEndpoint p 0 j) (seamParameterEndpoint p 1 k)).lo by
            exact_mod_cast (valid.2.2.2 i j k).1).trans (hGrad _ _ _).1)
    rw [seam_gradient_linear,neg_one_mul,neg_le_neg_iff] at lower
    exact lower
  · have upper := seam_parameter_endpoint_linear_upper (D:=0) (cap:=(s.gradientRange.hi:ℝ))
      (fun i => (1:ℝ)*signedMoment q (seamArguments R i)) (fun _ => 0) he.1 he.2 ht.1 ht.2 hd.1 hd.2
      (fun i j k => by
        rw [←castEndpoint,←castEndpoint,←castEndpoint,seam_gradient_linear,one_mul]
        exact (hGrad _ _ _).2.trans (by exact_mod_cast (valid.2.2.2 i j k).2))
    rw [seam_gradient_linear,one_mul] at upper
    exact upper
  · intro i
    have h (j : Fin 4) : (s.separation:ℝ)≤|omittedCornerArgs R j| :=
      (show (s.separation:ℝ)≤(seamCellRange r main j).absLower by exact_mod_cast valid.2.1 j).trans
        (RatInterval.abs_lower_le (hrange j))
    fin_cases i
    · exact h 2
    · change (s.separation:ℝ)≤|-R 1|
      rw [abs_neg]
      exact h 1
    · change (s.separation:ℝ)≤|-R 0|
      rw [abs_neg]
      exact h 0
    · exact h 3


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def seamCornerRayProfile (D e t d : ℚ) : RayProfile :=
  let w : Fin 4 → ℚ := ![1/2-d,(1/2+d-e)*(1-t),(1/2+d-e)*t,e]
  ⟨w,![w 2+e-e*(D*d)*t,w 1+e-e*(D*d)*(1-t),w 0-e+e*(D*d)]⟩

def seamCornerProfiles (D : ℚ) (p : SeamParameterBox) : List RayProfile :=
  (List.finRange 2).flatMap fun i =>
    (List.finRange 2).flatMap fun j =>
      (List.finRange 2).map fun k =>
        seamCornerRayProfile D (seamParameterEndpoint p 2 i)
          (seamParameterEndpoint p 0 j) (seamParameterEndpoint p 1 k)

private theorem seam_corner_profile_weight_cast (D e t d : ℚ) (i : Fin 4) :
    ((seamCornerRayProfile D e t d).weights i:ℝ)=seamWeights e t d i := by
  fin_cases i <;> simp [seamCornerRayProfile,seamWeights,Matrix.cons_val_two,Matrix.cons_val_three]

private theorem seam_corner_profile_coefficient_cast (D e t d : ℚ) (i : Fin 3) :
    ((seamCornerRayProfile D e t d).coefficients i:ℝ)=seamCoefficients D e t d i := by
  fin_cases i <;> simp [seamCornerRayProfile,seamCoefficients,seamWeights,Matrix.cons_val_two,Matrix.cons_val_three]

theorem seam_corner_profiles_sound {D : ℚ} {q e t d h : ℝ} {p : SeamParameterBox}
    (x : Fin 3 → ℝ) (hp : p.Contains ![t,d,e])
    (H : (seamCornerProfiles D p).Forall fun z => RayBudget q (fun i => z.weights i)
      (fun i => z.coefficients i) x h) :
    RayBudget q (seamWeights e t d) (seamCoefficients D e t d) x h := by
  have ht : (p 0).Contains t := hp 0
  have hd : (p 1).Contains d := hp 1
  have he : (p 2).Contains e := hp 2
  apply seam_parameter_endpoint_mix x he.1 he.2 ht.1 ht.2 hd.1 hd.2
  intro i j k
  let z := seamCornerRayProfile D (seamParameterEndpoint p 2 i)
    (seamParameterEndpoint p 0 j) (seamParameterEndpoint p 1 k)
  have hz : z∈seamCornerProfiles D p := by
    apply List.mem_flatMap.mpr
    refine ⟨i,List.mem_finRange i,List.mem_flatMap.mpr ⟨j,List.mem_finRange j,?_⟩⟩
    exact List.mem_map.mpr ⟨k,List.mem_finRange k,rfl⟩
  have castEndpoint (a : Fin 3) (b : Fin 2) :
      (seamParameterEndpoint p a b:ℝ) = ![((p a).lo:ℝ),((p a).hi:ℝ)] b := by
    fin_cases b <;> rfl
  have I := List.forall_iff_forall_mem.mp H z hz
  simpa only [z,seam_corner_profile_weight_cast,seam_corner_profile_coefficient_cast,castEndpoint] using I

def seamCornerIndex (i j k : Fin 2) : Fin 8 :=
  ⟨4*j.val+2*k.val+i.val,by
    have hi := i.isLt
    have hj := j.isLt
    have hk := k.isLt
    omega⟩

theorem seam_corner_indexed_profiles_sound {D : ℚ} {q e t d h : ℝ} {p : SeamParameterBox}
    {W : Fin 8 → Fin 4 → ℚ} {A : Fin 8 → Fin 3 → ℚ}
    (x : Fin 3 → ℝ) (hp : p.Contains ![t,d,e])
    (weights : ∀ i j k : Fin 2, W (seamCornerIndex i j k) =
      (seamCornerRayProfile D (seamParameterEndpoint p 2 i)
        (seamParameterEndpoint p 0 j) (seamParameterEndpoint p 1 k)).weights)
    (coefficients : ∀ i j k : Fin 2, A (seamCornerIndex i j k) =
      (seamCornerRayProfile D (seamParameterEndpoint p 2 i)
        (seamParameterEndpoint p 0 j) (seamParameterEndpoint p 1 k)).coefficients)
    (H : ∀ j : Fin 8, RayBudget q (fun i => W j i) (fun i => A j i) x h) :
    RayBudget q (seamWeights e t d) (seamCoefficients D e t d) x h := by
  have ht : (p 0).Contains t := hp 0
  have hd : (p 1).Contains d := hp 1
  have he : (p 2).Contains e := hp 2
  apply seam_parameter_endpoint_mix x he.1 he.2 ht.1 ht.2 hd.1 hd.2
  intro i j k
  have castEndpoint (a : Fin 3) (b : Fin 2) :
      (seamParameterEndpoint p a b:ℝ) = ![((p a).lo:ℝ),((p a).hi:ℝ)] b := by
    fin_cases b <;> rfl
  have I := H (seamCornerIndex i j k)
  simpa only [weights i j k,coefficients i j k,seam_corner_profile_weight_cast,
    seam_corner_profile_coefficient_cast,castEndpoint] using I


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
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

theorem seam_shift_holder {q A : ℝ} (hq : 1<q) (hq₂ : q≤2) (hA : 2^(2-q)≤A)
    (w : Fin 4 → ℝ) (hw : ∀ i,0≤w i) (hsum : ∑ i,w i=1) (x : Fin 3 → ℝ) :
    ∃ s,shiftedMoment q w x s≤shiftedMoment q w x 0-
      (q-1)*(|seamGrad q w x|^(q/(q-1))/A^(1/(q-1))) := by
  obtain ⟨s,H⟩ := weighted_moment_descent hq hq₂ hA w (seamArguments x) (fun _ => -1) hw hsum (by simp)
  exact ⟨s,by simpa only [shiftedMoment,seamGrad,one_mul,mul_one,neg_one_mul,mul_neg,neg_mul,Finset.sum_neg_distrib,abs_neg,
    sub_eq_add_neg,neg_zero,add_zero] using H⟩

theorem seam_gradient_budget_holder {q A D e τ d E R G : ℝ} (hq : 1<q) (hq₂ : q≤2)
    (hA : 2^(2-q)≤A) (he : 0≤e) (heE : e≤E) (hW : ∀ i,0≤seamWeights e τ d i)
    (hR : 0≤R) (hG : 0≤G) (x : Fin 3 → ℝ)
    (hRaw : seamDefect q D τ d x≤R) (hGrad : G≤|seamGrad q (seamWeights e τ d) x|)
    (hGain : E*R≤(q-1)*(G^(q/(q-1))/A^(1/(q-1)))) :
    ∃ h,RayBudget q (seamWeights e τ d) (seamCoefficients D e τ d) x h := by
  have H := seam_shift_holder hq hq₂ hA _ hW (seamWeights_sum e τ d) x
  apply seam_budget_paid_by_shift ?_ H
  have hA₀ : 0<A := (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _).trans_le hA
  have hp : 0≤q/(q-1) := by positivity
  have hM := Real.rpow_le_rpow hG hGrad hp
  calc
    _ ≤ e*R := mul_le_mul_of_nonneg_left hRaw he
    _ ≤ E*R := mul_le_mul_of_nonneg_right heE hR
    _ ≤ _ := hGain.trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hM (Real.rpow_nonneg hA₀.le _)) (sub_nonneg.mpr hq.le))

theorem seam_gradient_budget_smooth {q B D e τ d E R t G U : ℝ} (hq : 1<q) (hq₂ : q≤2)
    (hB : 0<B) (he : 0≤e) (heE : e≤E) (hW : ∀ i,0≤seamWeights e τ d i)
    (hR : 0≤R) (hG : 0≤G) (ht : 0≤t) (x : Fin 3 → ℝ)
    (hRaw : seamDefect q D τ d x≤R) (hGrad : G≤|seamGrad q (seamWeights e τ d) x|)
    (hGrad' : |seamGrad q (seamWeights e τ d) x|≤U) (hSep : ∀ i,B+t*U≤|seamArguments x i|)
    (hStep : (q-1)*B^(q-2)*t≤1) (hGain : E*R≤q*t*G^2/2) :
    ∃ h,RayBudget q (seamWeights e τ d) (seamCoefficients D e τ d) x h := by
  let g := seamGrad q (seamWeights e τ d) x
  have hsep (i : Fin 4) : B+|t*g|≤|seamArguments x i| := by
    rw [abs_mul,abs_of_nonneg ht]
    exact (add_le_add_right (mul_le_mul_of_nonneg_left hGrad' ht) B).trans (hSep i)
  have H := seam_shift_scaled hq hq₂ hB _ hW (seamWeights_sum e τ d) x hsep
  apply seam_budget_paid_by_shift ?_ H
  have hq₀ : 0≤q := zero_le_one.trans hq.le
  have h₂ : (1/2:ℝ)≤1-(q-1)/2*B^(q-2)*t := by nlinarith only [hStep]
  have hM : G^2≤g^2 := sq_le_sq.mpr (by simpa only [abs_of_nonneg hG] using hGrad)
  calc
    _ ≤ e*R := mul_le_mul_of_nonneg_left hRaw he
    _ ≤ E*R := mul_le_mul_of_nonneg_right heE hR
    _ ≤ q*t*G^2/2 := hGain
    _ = q*t*(1/2)*G^2 := by ring
    _ ≤ q*t*(1/2)*g^2 := mul_le_mul_of_nonneg_left hM (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ (mul_nonneg hq₀ ht)) (sq_nonneg _)


end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 5000000

structure SeamSmoothGain where
  base : ℚ
  step : ℚ
  curvature : ℕ × ℕ

def SeamSmoothGain.Valid (g : SeamSmoothGain) (s : SeamGradientCell) (E lo hi : ℚ) : Prop :=
  let c := powerIntervalFromScaled (1/g.base) g.curvature
  0<g.base ∧ 0≤g.step ∧ 0≤s.rawUpper ∧
  c.Valid (1/g.base) (2-hi) (2-lo) ∧
  g.base+g.step*s.gradientRange.absUpper≤s.separation ∧
  (hi-1)*c.values.hi*g.step≤1 ∧
  E*s.rawUpper≤lo*g.step*s.gradientRange.absLower^2/2

instance (g : SeamSmoothGain) (s : SeamGradientCell) (E lo hi : ℚ) :
    Decidable (g.Valid s E lo hi) := by
  unfold SeamSmoothGain.Valid
  infer_instance

theorem SeamSmoothGain.sound {q D e t d : ℝ} {E lo hi : ℚ}
    {g : SeamSmoothGain} {s : SeamGradientCell} {x : Fin 3 → ℝ}
    (hlo : 1<lo) (hhi : hi<2) (hl : (lo:ℝ)≤q) (hh : q≤(hi:ℝ))
    (he : 0≤e) (heE : e≤E) (hw : ∀ i,0≤seamWeights e t d i)
    (valid : g.Valid s E lo hi) (raw : seamDefect q D t d x≤(s.rawUpper:ℝ))
    (grad : s.gradientRange.Contains (seamGrad q (seamWeights e t d) x))
    (sep : ∀ i,(s.separation:ℝ)≤|seamArguments x i|) :
    ∃ h,RayBudget q (seamWeights e t d) (seamCoefficients D e t d) x h := by
  obtain ⟨hbase,hstep,hraw,hpow,hsep,hcurv,hgain⟩ := valid
  have hq : 1<q := (show (1:ℝ)<lo by exact_mod_cast hlo).trans_le hl
  have h₂ : q≤2 := hh.trans (by exact_mod_cast hhi.le)
  have hB : (0:ℝ)<g.base := by exact_mod_cast hbase
  have ht : (0:ℝ)≤g.step := by exact_mod_cast hstep
  have hR : (0:ℝ)≤s.rawUpper := by exact_mod_cast hraw
  have hG : (0:ℝ)≤s.gradientRange.absLower := by
    exact_mod_cast (le_max_left (0:ℚ) (max s.gradientRange.lo (-s.gradientRange.hi)))
  have pow := PowerIntervalCertificate.sound hpow (sub_pos.mpr hhi)
    (show ((2-hi:ℚ):ℝ)≤2-q by push_cast; linarith only [hh])
    (show 2-q≤((2-lo:ℚ):ℝ) by push_cast; linarith only [hl])
  let c := powerIntervalFromScaled (1/g.base) g.curvature
  have hPow : (g.base:ℝ)^(q-2)≤(c.values.hi:ℝ) := by
    have H := pow.2
    rw [show q-2= -(2-q) by ring,Real.rpow_neg hB.le]
    change (((g.base:ℝ)^(2-q))⁻¹)≤_
    simpa only [c,Rat.cast_div,Rat.cast_one,one_div,Rat.cast_inv,Real.inv_rpow hB.le] using H
  have hCurv : (q-1)*(g.base:ℝ)^(q-2)*(g.step:ℝ)≤1 := by
    have hHi : q-1≤(hi:ℝ)-1 := sub_le_sub_right hh 1
    have hProd := mul_le_mul hHi hPow (Real.rpow_nonneg hB.le _) (by linarith only [hHi,hq])
    exact (mul_le_mul_of_nonneg_right hProd ht).trans (by exact_mod_cast hcurv)
  have hGain : (E:ℝ)*(s.rawUpper:ℝ)≤q*(g.step:ℝ)*(s.gradientRange.absLower:ℝ)^2/2 := by
    have H : (E:ℝ)*(s.rawUpper:ℝ)≤(lo:ℝ)*(g.step:ℝ)*(s.gradientRange.absLower:ℝ)^2/2 := by
      exact_mod_cast hgain
    exact H.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl ht) (sq_nonneg _)) (by norm_num))
  exact seam_gradient_budget_smooth hq h₂ hB he heE hw hR hG ht x raw
    (RatInterval.abs_lower_le grad) (RatInterval.abs_le_upper grad)
    (fun i => (show (g.base:ℝ)+(g.step:ℝ)*(s.gradientRange.absUpper:ℝ)≤(s.separation:ℝ)
      by exact_mod_cast hsep).trans (sep i)) hCurv hGain

def SeamHolderGainValid (value denominator : ℕ × ℕ) (s : SeamGradientCell) (E lo hi A : ℚ) : Prop :=
  let x := s.gradientRange.absLower
  let px := powerIntervalFromScaled x value
  let pA := powerIntervalFromScaled A denominator
  0≤s.rawUpper ∧ 0≤px.values.lo ∧
  px.Valid x (hi/(hi-1)) (lo/(lo-1)) ∧ pA.Valid A (1/(hi-1)) (1/(lo-1)) ∧
  E*s.rawUpper≤(lo-1)*(px.values.lo/pA.values.hi)

instance (value denominator : ℕ × ℕ) (s : SeamGradientCell) (E lo hi A : ℚ) :
    Decidable (SeamHolderGainValid value denominator s E lo hi A) := by
  unfold SeamHolderGainValid
  infer_instance

theorem seam_holder_gain_sound {q D e t d : ℝ} {E lo hi A : ℚ}
    {value denominator : ℕ × ℕ} {s : SeamGradientCell} {x : Fin 3 → ℝ}
    (hlo : 1<lo) (hhi : hi<2) (hl : (lo:ℝ)≤q) (hh : q≤(hi:ℝ)) (hA : 2^(2-q)≤(A:ℝ))
    (he : 0≤e) (heE : e≤E) (hw : ∀ i,0≤seamWeights e t d i)
    (valid : SeamHolderGainValid value denominator s E lo hi A)
    (raw : seamDefect q D t d x≤(s.rawUpper:ℝ))
    (grad : s.gradientRange.Contains (seamGrad q (seamWeights e t d) x)) :
    ∃ h,RayBudget q (seamWeights e t d) (seamCoefficients D e t d) x h := by
  obtain ⟨hraw,hvalue,hp,hpA,hgain⟩ := valid
  have hL : (1:ℝ)<lo := by exact_mod_cast hlo
  have hq := hL.trans_le hl
  have hH := hq.trans_le hh
  have hHr : (1:ℚ)<hi := by exact_mod_cast hH
  have h₂ : q≤2 := hh.trans (by exact_mod_cast hhi.le)
  have hR : (0:ℝ)≤s.rawUpper := by exact_mod_cast hraw
  have hG : (0:ℝ)≤s.gradientRange.absLower := by
    exact_mod_cast (le_max_left (0:ℚ) (max s.gradientRange.lo (-s.gradientRange.hi)))
  have hA' : (0:ℝ)<A := (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _).trans_le hA
  let px := powerIntervalFromScaled s.gradientRange.absLower value
  let pA := powerIntervalFromScaled A denominator
  have p₁ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤1) (sub_pos.mpr hq) (sub_le_sub_right hh 1)
  have p₂ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤1) (sub_pos.mpr hL) (sub_le_sub_right hl 1)
  have hFrac {b : ℝ} (hb : 1<b) : b/(b-1)=1+1/(b-1) := by
    field_simp [sub_ne_zero.mpr hb.ne']
    ring
  have hPx := PowerIntervalCertificate.sound hp (div_pos (zero_lt_one.trans hHr) (sub_pos.mpr hHr))
    (show ((hi/(hi-1):ℚ):ℝ)≤q/(q-1) by push_cast; rw [hFrac hH,hFrac hq]; grw [p₁])
    (show q/(q-1)≤((lo/(lo-1):ℚ):ℝ) by push_cast; rw [hFrac hq,hFrac hL]; grw [p₂])
  have hPa := PowerIntervalCertificate.sound hpA (one_div_pos.mpr (sub_pos.mpr hHr))
    (show ((1/(hi-1):ℚ):ℝ)≤1/(q-1) by push_cast; exact p₁)
    (show 1/(q-1)≤((1/(lo-1):ℚ):ℝ) by push_cast; exact p₂)
  have hP₀ : (0:ℝ)<(A:ℝ)^(1/(q-1)) := Real.rpow_pos_of_pos hA' _
  have hV : (0:ℝ)≤px.values.lo := by exact_mod_cast hvalue
  have hDiv := (div_le_div_of_nonneg_left hV hP₀ hPa.2).trans
    (div_le_div_of_nonneg_right hPx.1 hP₀.le)
  have hGain : (E:ℝ)*(s.rawUpper:ℝ)≤(q-1)*((s.gradientRange.absLower:ℝ)^(q/(q-1))/(A:ℝ)^(1/(q-1))) := by
    have H : (E:ℝ)*(s.rawUpper:ℝ)≤((lo:ℝ)-1)*((px.values.lo:ℝ)/(pA.values.hi:ℝ)) := by exact_mod_cast hgain
    exact H.trans (mul_le_mul (sub_le_sub_right hl 1) hDiv
      (div_nonneg hV (hP₀.trans_le hPa.2).le) (sub_nonneg.mpr hq.le))
  exact seam_gradient_budget_holder hq h₂ hA he heE hw hR hG x raw (RatInterval.abs_lower_le grad) hGain


end HlawkaSchatten.Threshold
end

section
open Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 5000000

structure SeamCornerConfig where
  transfer : ℚ
  exponentLo : ℚ
  exponentHi : ℚ
  diagonalDistance : ℚ
  holderConstant : ℚ
  holderDenominator : ℕ × ℕ

inductive SeamCornerLeaf where
  | diagonal
  | omitted (powers : Fin 4 → PackedPowerRow)
  | direct (trial : RayTrial) (powers : Fin (4+3) → PackedPowerRow)
  | smooth (gradient : SeamGradientCell) (gain : SeamSmoothGain)
  | holder (gradient : SeamGradientCell) (power : ℕ × ℕ)

def SeamCornerLeaf.requiresDiagonal : SeamCornerLeaf → Bool
  | .diagonal => true
  | _ => false

def SeamCornerLeaf.check (c : SeamCornerConfig) (p : SeamParameterBox) (r : RayRectangle)
    (main : Fin 3) : SeamCornerLeaf → Bool
  | .diagonal =>
    decide (0≤c.diagonalDistance ∧
      1-c.diagonalDistance≤r.horizontal.lo ∧ r.horizontal.hi≤1 ∧
      1-c.diagonalDistance≤r.vertical.lo ∧ r.vertical.hi≤1)
  | .omitted data =>
    let profiles := seamCornerProfiles c.transfer p
    decide (profiles.Forall RayProfile.OmittedCoherent) &&
      decide (OmittedCornerValid r main c.exponentLo c.exponentHi data profiles)
  | .direct trial data =>
    (rayLeafFromScaled trial data r main).check r main c.exponentLo c.exponentHi (seamCornerProfiles c.transfer p)
  | .smooth gradient gain =>
    decide (gradient.Valid p r main c.transfer c.exponentLo c.exponentHi) &&
      decide (gain.Valid gradient (p 2).hi c.exponentLo c.exponentHi)
  | .holder gradient power =>
    decide (gradient.Valid p r main c.transfer c.exponentLo c.exponentHi) &&
      decide (SeamHolderGainValid power c.holderDenominator gradient (p 2).hi
        c.exponentLo c.exponentHi c.holderConstant)

theorem SeamCornerLeaf.soundOptional {q e t d x y : ℝ} {p : SeamParameterBox} {r : RayRectangle}
    {c : SeamCornerConfig} {main : Fin 3} {data : SeamCornerLeaf}
    (hlo : 1<c.exponentLo) (hhi : c.exponentHi<2)
    (hl : (c.exponentLo:ℝ)≤q) (hh : q≤(c.exponentHi:ℝ))
    (hA : 2^(2-q)≤(c.holderConstant:ℝ)) (hp : p.Contains ![t,d,e])
    (he : 0≤e) (hw : ∀ i,0≤seamWeights e t d i)
    (hx : r.horizontal.Contains x) (hy : r.vertical.Contains y)
    (diag : data.requiresDiagonal=true → ∀ a : Fin 3 → ℝ, (∀ i,a i∈Icc (1-(c.diagonalDistance:ℝ)) 1) →
      ∃ h,RayBudget q (seamWeights e t d) (seamCoefficients c.transfer e t d) a h)
    (H : data.check c p r main=true) :
    ∃ h,RayBudget q (seamWeights e t d) (seamCoefficients c.transfer e t d) (rayPoint main x y) h := by
  have heP : (p 2).Contains e := hp 2
  cases data with
  | diagonal =>
    simp only [SeamCornerLeaf.check,decide_eq_true_eq] at H
    obtain ⟨h0,hxl,hxh,hyl,hyh⟩ := H
    have h0' : (0:ℝ)≤c.diagonalDistance := by exact_mod_cast h0
    refine diag rfl _ (rayPoint_mem_same_interval (by linarith only [h0']) le_rfl ⟨?_,?_⟩ ⟨?_,?_⟩)
    · exact (show 1-(c.diagonalDistance:ℝ)≤(r.horizontal.lo:ℝ) by exact_mod_cast hxl).trans hx.1
    · exact hx.2.trans (by exact_mod_cast hxh)
    · exact (show 1-(c.diagonalDistance:ℝ)≤(r.vertical.lo:ℝ) by exact_mod_cast hyl).trans hy.1
    · exact hy.2.trans (by exact_mod_cast hyh)
  | omitted powers =>
    simp only [SeamCornerLeaf.check,Bool.and_eq_true,decide_eq_true_eq] at H
    obtain ⟨h,hs⟩ := adaptiveCornerCheck_omitted powers hlo hl hh H.1 H.2 x y hx hy
    exact ⟨h,seam_corner_profiles_sound _ hp hs⟩
  | direct trial powers =>
    have V := RayTree.valid_of_check (tree:=.leaf (rayLeafFromScaled trial powers r main))
      (r:=r) (main:=main) (lo:=c.exponentLo) (hi:=c.exponentHi)
      (profiles:=seamCornerProfiles c.transfer p) H
    obtain ⟨h,hs⟩ := RayTree.sound V hlo hl hh hx hy
    exact ⟨h,seam_corner_profiles_sound _ hp hs⟩
  | smooth gradient gain =>
    simp only [SeamCornerLeaf.check,Bool.and_eq_true,decide_eq_true_eq] at H
    obtain ⟨raw,grad,sep⟩ := SeamGradientCell.bounds hlo hl hh H.1 hp hx hy
    exact SeamSmoothGain.sound hlo hhi hl hh he heP.2 hw H.2 raw grad sep
  | holder gradient power =>
    simp only [SeamCornerLeaf.check,Bool.and_eq_true,decide_eq_true_eq] at H
    obtain ⟨raw,grad,_⟩ := SeamGradientCell.bounds hlo hl hh H.1 hp hx hy
    exact seam_holder_gain_sound hlo hhi hl hh hA he heP.2 hw H.2 raw grad

inductive SeamCornerTree where
  | leaf (data : SeamCornerLeaf)
  | ray (axis : Bool) (left right : SeamCornerTree)
  | parameter (axis : Fin 3) (left right : SeamCornerTree)

def SeamCornerTree.requiresDiagonal : SeamCornerTree → Bool
  | .leaf data => data.requiresDiagonal
  | .ray _ left right | .parameter _ left right => left.requiresDiagonal || right.requiresDiagonal

def SeamCornerTree.check (c : SeamCornerConfig) (p : SeamParameterBox) (r : RayRectangle)
    (main : Fin 3) : SeamCornerTree → Bool
  | .leaf data => data.check c p r main
  | .ray axis left right =>
    left.check c p (r.half axis false) main && right.check c p (r.half axis true) main
  | .parameter axis left right =>
    left.check c (p.half axis false) r main && right.check c (p.half axis true) r main

theorem SeamCornerTree.soundOptional {q e t d x y : ℝ} {p : SeamParameterBox} {r : RayRectangle}
    {c : SeamCornerConfig} {main : Fin 3} {data : SeamCornerTree}
    (hlo : 1<c.exponentLo) (hhi : c.exponentHi<2)
    (hl : (c.exponentLo:ℝ)≤q) (hh : q≤(c.exponentHi:ℝ))
    (hA : 2^(2-q)≤(c.holderConstant:ℝ)) (hp : p.Contains ![t,d,e])
    (he : 0≤e) (hw : ∀ i,0≤seamWeights e t d i)
    (hx : r.horizontal.Contains x) (hy : r.vertical.Contains y)
    (diag : data.requiresDiagonal=true → ∀ a : Fin 3 → ℝ, (∀ i,a i∈Icc (1-(c.diagonalDistance:ℝ)) 1) →
      ∃ h,RayBudget q (seamWeights e t d) (seamCoefficients c.transfer e t d) a h)
    (H : data.check c p r main=true) :
    ∃ h,RayBudget q (seamWeights e t d) (seamCoefficients c.transfer e t d) (rayPoint main x y) h := by
  induction data generalizing p r with
  | leaf leaf => exact SeamCornerLeaf.soundOptional hlo hhi hl hh hA hp he hw hx hy diag H
  | ray axis left right ihL ihR =>
    rw [SeamCornerTree.check,Bool.and_eq_true] at H
    obtain ⟨side,hx,hy⟩ := RayRectangle.half_covers hx hy axis
    cases side
    · exact ihL hp hx hy (fun h => diag (by simp [SeamCornerTree.requiresDiagonal,h])) H.1
    · exact ihR hp hx hy (fun h => diag (by simp [SeamCornerTree.requiresDiagonal,h])) H.2
  | parameter axis left right ihL ihR =>
    rw [SeamCornerTree.check,Bool.and_eq_true] at H
    obtain ⟨side,hp⟩ := SeamParameterBox.half_covers hp axis
    cases side
    · exact ihL hp hx hy (fun h => diag (by simp [SeamCornerTree.requiresDiagonal,h])) H.1
    · exact ihR hp hx hy (fun h => diag (by simp [SeamCornerTree.requiresDiagonal,h])) H.2

theorem SeamCornerTree.sound {q e t d x y : ℝ} {p : SeamParameterBox} {r : RayRectangle}
    {c : SeamCornerConfig} {main : Fin 3} {data : SeamCornerTree}
    (hlo : 1<c.exponentLo) (hhi : c.exponentHi<2)
    (hl : (c.exponentLo:ℝ)≤q) (hh : q≤(c.exponentHi:ℝ))
    (hA : 2^(2-q)≤(c.holderConstant:ℝ)) (hp : p.Contains ![t,d,e])
    (he : 0≤e) (hw : ∀ i,0≤seamWeights e t d i)
    (hx : r.horizontal.Contains x) (hy : r.vertical.Contains y)
    (diag : ∀ a : Fin 3 → ℝ, (∀ i,a i∈Icc (1-(c.diagonalDistance:ℝ)) 1) →
      ∃ h,RayBudget q (seamWeights e t d) (seamCoefficients c.transfer e t d) a h)
    (H : data.check c p r main=true) :
    ∃ h,RayBudget q (seamWeights e t d) (seamCoefficients c.transfer e t d) (rayPoint main x y) h :=
  SeamCornerTree.soundOptional hlo hhi hl hh hA hp he hw hx hy (fun _ => diag) H


end HlawkaSchatten.Threshold
end

section
open Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 6000000

def SeamCornerChart (q D : ℝ) (p : SeamParameterBox) (main : Fin 3) (r : RayRectangle) : Prop :=
  ∀ e t d : ℝ, p.Contains ![t,d,e] → ∀ x y, r.horizontal.Contains x → r.vertical.Contains y →
    ∃ h,RayBudget q (seamWeights e t d) (seamCoefficients D e t d) (rayPoint main x y) h

theorem seam_corner_chart_half {q D : ℝ} {p : SeamParameterBox} {main : Fin 3} {r : RayRectangle}
    (axis : Bool)
    (left : SeamCornerChart q D p main (r.half axis false))
    (right : SeamCornerChart q D p main (r.half axis true)) :
    SeamCornerChart q D p main r := by
  intro e t d hp x y hx hy
  obtain ⟨side,hx,hy⟩ := RayRectangle.half_covers hx hy axis
  cases side
  · exact left e t d hp x y hx hy
  · exact right e t d hp x y hx hy

deriving instance DecidableEq for RatInterval
deriving instance DecidableEq for RayRectangle

theorem seam_corner_chart_half_eq {q D : ℝ} {p : SeamParameterBox} {main : Fin 3}
    {r leftBox rightBox : RayRectangle} (axis : Bool)
    (lower : r.half axis false=leftBox) (upper : r.half axis true=rightBox)
    (left : SeamCornerChart q D p main leftBox)
    (right : SeamCornerChart q D p main rightBox) :
    SeamCornerChart q D p main r := by
  rw [←lower] at left
  rw [←upper] at right
  exact seam_corner_chart_half axis left right

def seamNearHalfBox (t₀ t₁ : ℚ) : SeamParameterBox :=
  ![⟨t₀,t₁⟩,⟨0,1/100⟩,⟨0,1/100⟩]

theorem seam_critical_holder_constant : (2:ℝ)^(2-criticalQ)=4/3 := by
  have h : (2:ℝ)^criticalQ=3 := by
    have hh := (Real.log_pos (show (1:ℝ)<2 by norm_num)).ne'
    rw [Real.rpow_def_of_pos (show (0:ℝ)<2 by norm_num),criticalQ,
      show Real.log 2*(Real.log 3/Real.log 2)=Real.log 3 by field_simp [hh],
      Real.exp_log (show (0:ℝ)<3 by norm_num)]
  rw [Real.rpow_sub (by norm_num : (0:ℝ)<2),h]
  norm_num

theorem seam_critical_chart_conditional {c : SeamCornerConfig} {a b : ℚ} {main : Fin 3}
    {r : RayRectangle} {data : SeamCornerTree}
    (hlo : 1<c.exponentLo) (hhi : c.exponentHi<2)
    (hl : (c.exponentLo:ℝ)≤criticalQ) (hh : criticalQ≤(c.exponentHi:ℝ))
    (hA : 4/3≤c.holderConstant) (ha : 0<a) (hb : b≤1/2)
    (certificate : data.check c (seamNearHalfBox a b) r main=true)
    (localDiagonal : data.requiresDiagonal=true → ∀ e t d : ℝ,
      (seamNearHalfBox a b).Contains ![t,d,e] →
      ∀ z : Fin 3 → ℝ, (∀ i,z i∈Icc (1-(c.diagonalDistance:ℝ)) 1) →
        ∃ h,RayBudget criticalQ (seamWeights e t d) (seamCoefficients c.transfer e t d) z h) :
    SeamCornerChart criticalQ c.transfer (seamNearHalfBox a b) main r := by
  intro e t d hp x y hx hy
  have he : e∈Icc (0:ℝ) (1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains,Matrix.cons_val_two] using hp 2
  have hd : d∈Icc (0:ℝ) (1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains] using hp 1
  have ht : t∈Icc (a:ℝ) (b:ℝ) := hp 0
  have ht₀ : 0≤t := (show (0:ℝ)<a by exact_mod_cast ha).le.trans ht.1
  have ht₁ : t≤1 := ht.2.trans (show (b:ℝ)≤1 by exact_mod_cast (hb.trans (by norm_num)))
  have hA' : (2:ℝ)^(2-criticalQ)≤(c.holderConstant:ℝ) := by
    rw [seam_critical_holder_constant]
    have H : ((4/3:ℚ):ℝ)≤(c.holderConstant:ℝ) := Rat.cast_le.mpr hA
    simpa only [Rat.cast_div,Rat.cast_ofNat] using H
  exact SeamCornerTree.soundOptional hlo hhi hl hh hA' hp he.1
    (seamWeights_nonneg he.1 (he.2.trans (by norm_num)) ht₀ ht₁ hd.1 (hd.2.trans (by norm_num)))
    hx hy (fun required => localDiagonal required e t d hp) certificate

theorem seam_near_half_budget_of_charts {a b D : ℚ}
    (aPos : 0<a) (bHalf : b≤1/2) (Dnonneg : 0≤D) (Dcap : D≤100)
    (H : ∀ main, SeamCornerChart criticalQ D (seamNearHalfBox a b) main RayRectangle.root)
    (e t d : ℝ) (hp : (seamNearHalfBox a b).Contains ![t,d,e]) :
    ScalarBudget criticalQ (seamWeights e t d) 1 := by
  have he : e∈Icc (0:ℝ) (1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains,Matrix.cons_val_two] using hp 2
  have hd : d∈Icc (0:ℝ) (1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains] using hp 1
  have ht : t∈Icc (a:ℝ) (b:ℝ) := hp 0
  have ht₀ : 0≤t := (show (0:ℝ)<a by exact_mod_cast aPos).le.trans ht.1
  have ht₁ : t≤1 := ht.2.trans (show (b:ℝ)≤1 by exact_mod_cast (bHalf.trans (by norm_num)))
  have hD : (0:ℝ)≤D := by exact_mod_cast Dnonneg
  have hDD : (D:ℝ)*d≤1 := by
    have h := mul_le_mul_of_nonneg_right (show (D:ℝ)≤100 by exact_mod_cast Dcap) hd.1
    linarith only [h,hd.2]
  have hα := seamCoefficients_nonneg hD he.1 (he.2.trans (by norm_num))
    ht₀ ht₁ hd.1 (hd.2.trans (by norm_num)) hDD
  refine ⟨seamCoefficients D e t d,hα,(seamCoefficients_sum D e t d).le,?_⟩
  intro x
  by_cases hx : x=0
  · subst x
    have hc (i : Fin 4) : signCenters (0:ℝ) 0 0 i=0 := by
      fin_cases i <;> norm_num [signCenters,Matrix.cons_val_two,Matrix.cons_val_three]
    exact ⟨0,by simp [moment,hc,Real.zero_rpow (zero_lt_one.trans criticalQ_between_one_two.1).ne']⟩
  obtain ⟨z,i,u,v,hu,hv,hx⟩ := ray_normalize x hx
  obtain ⟨s,hs⟩ := H i e t d hp u v
    (by simpa [RayRectangle.root,RatInterval.Contains] using abs_le.mp hu)
    (by simpa [RayRectangle.root,RatInterval.Contains] using abs_le.mp hv)
  exact ⟨z*s,hx.symm ▸ hs.scale z⟩

theorem seam_near_half_budget_from_parameters
    (H : ∀ e t d : ℝ, e∈Icc 0 (1/100) → t∈Icc (77/500) (1/2) → d∈Icc 0 (1/100) →
      ScalarBudget criticalQ (seamWeights e t d) 1)
    (w : Fin 4 → ℝ) (hs : (∑ i,w i)=1) (he0 : 0<w 3) (_ : w 3≤w 2)
    (h21 : w 2≤w 1) (_ : w 1≤w 0) (hw : w 0≤1/2) (hw' : 49/100≤w 0)
    (he1 : w 3≤1/100) (hedge : 87/1000<w 2+w 3) :
    ScalarBudget criticalQ w 1 := by
  let e := w 3
  let d := 1/2-w 0
  let z := 1/2+d-e
  let t := w 2/z
  have hd : d∈Icc (0:ℝ) (1/100) :=
    ⟨by dsimp [d]; linarith only [hw],by dsimp [d]; linarith only [hw']⟩
  have he : e∈Icc (0:ℝ) (1/100) := ⟨he0.le,he1⟩
  have hz : 0<z := by dsimp [z]; linarith only [hd.1,he.2]
  rw [Fin.sum_univ_four] at hs
  have hz' : z=w 1+w 2 := by dsimp [z,d,e]; linarith only [hs]
  have ht : t∈Icc (77/500:ℝ) (1/2) := by
    constructor
    · apply (le_div_iff₀ hz).2
      dsimp [z]
      linarith only [hedge,hd.2,he.2,show e=w 3 from rfl]
    · apply (div_le_iff₀ hz).2
      rw [hz']
      linarith only [h21]
  have hwEq : seamWeights e t d=w := by
    have hzt : z*t=w 2 := by
      unfold t
      rw [mul_div_cancel₀ _ hz.ne']
    funext i
    fin_cases i
    · change 1/2-d=w 0
      dsimp [d]
      ring
    · change z*(1-t)=w 1
      linarith only [hz',hzt]
    · exact hzt
    · rfl
  exact hwEq ▸ H e t d he ht hd


end HlawkaSchatten.Threshold
end

section
open HlawkaSchatten.Threshold

namespace HlawkaSeamMixedSlab1Chart0

private def r_root : RayRectangle := RayRectangle.root

private def r_0 : RayRectangle := ⟨⟨(-1:ℚ),(0:ℚ)⟩,⟨(-1:ℚ),(1:ℚ)⟩⟩

private def r_00 : RayRectangle := ⟨⟨(-1:ℚ),(0:ℚ)⟩,⟨(-1:ℚ),(0:ℚ)⟩⟩

private theorem chart_00 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 0 r_00 := by
  intro e t d hp x y hx hy
  have he : (0≤e ∧ e≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains,Matrix.cons_val_two] using hp 2
  have hd : (0≤d ∧ d≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains] using hp 1
  exact (HlawkaSchatten.LpThreshold.critical_zero_width_near_half_compressed_slab_1_packet_1).1 e t d he (hp 0) hd x y hx hy

private def r_01 : RayRectangle := ⟨⟨(-1:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(1:ℚ)⟩⟩

private def r_010 : RayRectangle := ⟨⟨(-1:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(1/2:ℚ)⟩⟩

private def r_0100 : RayRectangle := ⟨⟨(-1:ℚ),(-1/2:ℚ)⟩,⟨(0:ℚ),(1/2:ℚ)⟩⟩

private theorem chart_0100 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 0 r_0100 := by
  intro e t d hp x y hx hy
  have he : (0≤e ∧ e≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains,Matrix.cons_val_two] using hp 2
  have hd : (0≤d ∧ d≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains] using hp 1
  exact (HlawkaSchatten.LpThreshold.critical_zero_width_near_half_compressed_slab_1_packet_2).2.2.1 e t d he (hp 0) hd x y hx hy

private def r_0101 : RayRectangle := ⟨⟨(-1/2:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(1/2:ℚ)⟩⟩

private def r_01010 : RayRectangle := ⟨⟨(-1/2:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(1/4:ℚ)⟩⟩

private def r_010100 : RayRectangle := ⟨⟨(-1/2:ℚ),(-1/4:ℚ)⟩,⟨(0:ℚ),(1/4:ℚ)⟩⟩

private theorem chart_010100 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 0 r_010100 := by
  intro e t d hp x y hx hy
  have he : (0≤e ∧ e≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains,Matrix.cons_val_two] using hp 2
  have hd : (0≤d ∧ d≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains] using hp 1
  exact (HlawkaSchatten.LpThreshold.critical_zero_width_near_half_compressed_slab_1_packet_2).2.2.2.1 e t d he (hp 0) hd x y hx hy

private def r_010101 : RayRectangle := ⟨⟨(-1/4:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(1/4:ℚ)⟩⟩

private def r_0101010 : RayRectangle := ⟨⟨(-1/4:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(1/8:ℚ)⟩⟩

private def r_01010100 : RayRectangle := ⟨⟨(-1/4:ℚ),(-1/8:ℚ)⟩,⟨(0:ℚ),(1/8:ℚ)⟩⟩

private theorem chart_01010100 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 0 r_01010100 := by
  intro e t d hp x y hx hy
  have he : (0≤e ∧ e≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains,Matrix.cons_val_two] using hp 2
  have hd : (0≤d ∧ d≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains] using hp 1
  exact (HlawkaSchatten.LpThreshold.critical_zero_width_near_half_compressed_slab_1_packet_2).2.2.2.2 e t d he (hp 0) hd x y hx hy

private def r_01010101 : RayRectangle := ⟨⟨(-1/8:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(1/8:ℚ)⟩⟩

private def r_010101010 : RayRectangle := ⟨⟨(-1/8:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(1/16:ℚ)⟩⟩

private def r_0101010100 : RayRectangle := ⟨⟨(-1/8:ℚ),(-1/16:ℚ)⟩,⟨(0:ℚ),(1/16:ℚ)⟩⟩

private theorem chart_0101010100 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 0 r_0101010100 := by
  intro e t d hp x y hx hy
  have he : (0≤e ∧ e≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains,Matrix.cons_val_two] using hp 2
  have hd : (0≤d ∧ d≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains] using hp 1
  exact (HlawkaSchatten.LpThreshold.critical_zero_width_near_half_compressed_slab_1_packet_5).2.2 e t d he (hp 0) hd x y hx hy

private def r_0101010101 : RayRectangle := ⟨⟨(-1/16:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(1/16:ℚ)⟩⟩

private def r_01010101010 : RayRectangle := ⟨⟨(-1/16:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(1/32:ℚ)⟩⟩

private def r_010101010100 : RayRectangle := ⟨⟨(-1/16:ℚ),(-1/32:ℚ)⟩,⟨(0:ℚ),(1/32:ℚ)⟩⟩

private theorem chart_010101010100 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 0 r_010101010100 := by
  intro e t d hp x y hx hy
  have he : (0≤e ∧ e≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains,Matrix.cons_val_two] using hp 2
  have hd : (0≤d ∧ d≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains] using hp 1
  exact (HlawkaSchatten.LpThreshold.critical_zero_width_near_half_compressed_slab_1_packet_0).2 e t d he (hp 0) hd x y hx hy

private def r_010101010101 : RayRectangle := ⟨⟨(-1/32:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(1/32:ℚ)⟩⟩

private def r_0101010101010 : RayRectangle := ⟨⟨(-1/32:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(1/64:ℚ)⟩⟩

private theorem chart_0101010101010 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 0 r_0101010101010 := by
  intro e t d hp x y hx hy
  have he : (0≤e ∧ e≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains,Matrix.cons_val_two] using hp 2
  have hd : (0≤d ∧ d≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains] using hp 1
  exact (HlawkaSchatten.LpThreshold.critical_zero_width_near_half_compressed_slab_1_packet_13).1 e t d he (hp 0) hd x y hx hy

private def r_0101010101011 : RayRectangle := ⟨⟨(-1/32:ℚ),(0:ℚ)⟩,⟨(1/64:ℚ),(1/32:ℚ)⟩⟩

private theorem chart_0101010101011 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 0 r_0101010101011 := by
  intro e t d hp x y hx hy
  have he : (0≤e ∧ e≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains,Matrix.cons_val_two] using hp 2
  have hd : (0≤d ∧ d≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains] using hp 1
  exact (HlawkaSchatten.LpThreshold.critical_zero_width_near_half_compressed_slab_1_packet_9).1 e t d he (hp 0) hd x y hx hy

private theorem chart_010101010101 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 0 r_010101010101 := seam_corner_chart_half_eq (r:=r_010101010101) true
  (by decide +kernel) (by decide +kernel) chart_0101010101010 chart_0101010101011

private theorem chart_01010101010 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 0 r_01010101010 := seam_corner_chart_half_eq (r:=r_01010101010) false
  (by decide +kernel) (by decide +kernel) chart_010101010100 chart_010101010101

private def r_01010101011 : RayRectangle := ⟨⟨(-1/16:ℚ),(0:ℚ)⟩,⟨(1/32:ℚ),(1/16:ℚ)⟩⟩

private theorem chart_01010101011 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 0 r_01010101011 := by
  intro e t d hp x y hx hy
  have he : (0≤e ∧ e≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains,Matrix.cons_val_two] using hp 2
  have hd : (0≤d ∧ d≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains] using hp 1
  exact (HlawkaSchatten.LpThreshold.critical_zero_width_near_half_compressed_slab_1_packet_12).2.2.2.1 e t d he (hp 0) hd x y hx hy

private theorem chart_0101010101 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 0 r_0101010101 := seam_corner_chart_half_eq (r:=r_0101010101) true
  (by decide +kernel) (by decide +kernel) chart_01010101010 chart_01010101011

private theorem chart_010101010 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 0 r_010101010 := seam_corner_chart_half_eq (r:=r_010101010) false
  (by decide +kernel) (by decide +kernel) chart_0101010100 chart_0101010101

private def r_010101011 : RayRectangle := ⟨⟨(-1/8:ℚ),(0:ℚ)⟩,⟨(1/16:ℚ),(1/8:ℚ)⟩⟩

private theorem chart_010101011 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 0 r_010101011 := by
  intro e t d hp x y hx hy
  have he : (0≤e ∧ e≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains,Matrix.cons_val_two] using hp 2
  have hd : (0≤d ∧ d≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains] using hp 1
  exact (HlawkaSchatten.LpThreshold.critical_zero_width_near_half_compressed_slab_1_packet_6).2.2.1 e t d he (hp 0) hd x y hx hy

private theorem chart_01010101 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 0 r_01010101 := seam_corner_chart_half_eq (r:=r_01010101) true
  (by decide +kernel) (by decide +kernel) chart_010101010 chart_010101011

private theorem chart_0101010 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 0 r_0101010 := seam_corner_chart_half_eq (r:=r_0101010) false
  (by decide +kernel) (by decide +kernel) chart_01010100 chart_01010101

private def r_0101011 : RayRectangle := ⟨⟨(-1/4:ℚ),(0:ℚ)⟩,⟨(1/8:ℚ),(1/4:ℚ)⟩⟩

private theorem chart_0101011 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 0 r_0101011 := by
  intro e t d hp x y hx hy
  have he : (0≤e ∧ e≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains,Matrix.cons_val_two] using hp 2
  have hd : (0≤d ∧ d≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains] using hp 1
  exact (HlawkaSchatten.LpThreshold.critical_zero_width_near_half_compressed_slab_1_packet_6).2.2.2 e t d he (hp 0) hd x y hx hy

private theorem chart_010101 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 0 r_010101 := seam_corner_chart_half_eq (r:=r_010101) true
  (by decide +kernel) (by decide +kernel) chart_0101010 chart_0101011

private theorem chart_01010 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 0 r_01010 := seam_corner_chart_half_eq (r:=r_01010) false
  (by decide +kernel) (by decide +kernel) chart_010100 chart_010101

private def r_01011 : RayRectangle := ⟨⟨(-1/2:ℚ),(0:ℚ)⟩,⟨(1/4:ℚ),(1/2:ℚ)⟩⟩

private theorem chart_01011 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 0 r_01011 := by
  intro e t d hp x y hx hy
  have he : (0≤e ∧ e≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains,Matrix.cons_val_two] using hp 2
  have hd : (0≤d ∧ d≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains] using hp 1
  exact (HlawkaSchatten.LpThreshold.critical_zero_width_near_half_compressed_slab_1_packet_8).2.2.1 e t d he (hp 0) hd x y hx hy

private theorem chart_0101 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 0 r_0101 := seam_corner_chart_half_eq (r:=r_0101) true
  (by decide +kernel) (by decide +kernel) chart_01010 chart_01011

private theorem chart_010 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 0 r_010 := seam_corner_chart_half_eq (r:=r_010) false
  (by decide +kernel) (by decide +kernel) chart_0100 chart_0101

private def r_011 : RayRectangle := ⟨⟨(-1:ℚ),(0:ℚ)⟩,⟨(1/2:ℚ),(1:ℚ)⟩⟩

private theorem chart_011 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 0 r_011 := by
  intro e t d hp x y hx hy
  have he : (0≤e ∧ e≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains,Matrix.cons_val_two] using hp 2
  have hd : (0≤d ∧ d≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains] using hp 1
  exact (HlawkaSchatten.LpThreshold.critical_zero_width_near_half_compressed_slab_1_packet_8).2.2.2 e t d he (hp 0) hd x y hx hy

private theorem chart_01 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 0 r_01 := seam_corner_chart_half_eq (r:=r_01) true
  (by decide +kernel) (by decide +kernel) chart_010 chart_011

private theorem chart_0 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 0 r_0 := seam_corner_chart_half_eq (r:=r_0) true
  (by decide +kernel) (by decide +kernel) chart_00 chart_01

private def r_1 : RayRectangle := ⟨⟨(0:ℚ),(1:ℚ)⟩,⟨(-1:ℚ),(1:ℚ)⟩⟩

private def r_10 : RayRectangle := ⟨⟨(0:ℚ),(1/2:ℚ)⟩,⟨(-1:ℚ),(1:ℚ)⟩⟩

private def r_100 : RayRectangle := ⟨⟨(0:ℚ),(1/2:ℚ)⟩,⟨(-1:ℚ),(0:ℚ)⟩⟩

private theorem chart_100 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 0 r_100 := by
  intro e t d hp x y hx hy
  have he : (0≤e ∧ e≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains,Matrix.cons_val_two] using hp 2
  have hd : (0≤d ∧ d≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains] using hp 1
  exact (HlawkaSchatten.LpThreshold.critical_zero_width_near_half_compressed_slab_1_packet_8).2.1 e t d he (hp 0) hd x y hx hy

private def r_101 : RayRectangle := ⟨⟨(0:ℚ),(1/2:ℚ)⟩,⟨(0:ℚ),(1:ℚ)⟩⟩

private def r_1010 : RayRectangle := ⟨⟨(0:ℚ),(1/2:ℚ)⟩,⟨(0:ℚ),(1/2:ℚ)⟩⟩

private def r_10100 : RayRectangle := ⟨⟨(0:ℚ),(1/2:ℚ)⟩,⟨(0:ℚ),(1/4:ℚ)⟩⟩

private def r_101000 : RayRectangle := ⟨⟨(0:ℚ),(1/4:ℚ)⟩,⟨(0:ℚ),(1/4:ℚ)⟩⟩

private def r_1010000 : RayRectangle := ⟨⟨(0:ℚ),(1/4:ℚ)⟩,⟨(0:ℚ),(1/8:ℚ)⟩⟩

private theorem chart_1010000 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 0 r_1010000 := by
  intro e t d hp x y hx hy
  have he : (0≤e ∧ e≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains,Matrix.cons_val_two] using hp 2
  have hd : (0≤d ∧ d≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains] using hp 1
  exact (HlawkaSchatten.LpThreshold.critical_zero_width_near_half_compressed_slab_1_packet_8).1 e t d he (hp 0) hd x y hx hy

private def r_1010001 : RayRectangle := ⟨⟨(0:ℚ),(1/4:ℚ)⟩,⟨(1/8:ℚ),(1/4:ℚ)⟩⟩

private theorem chart_1010001 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 0 r_1010001 := by
  intro e t d hp x y hx hy
  have he : (0≤e ∧ e≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains,Matrix.cons_val_two] using hp 2
  have hd : (0≤d ∧ d≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains] using hp 1
  exact (HlawkaSchatten.LpThreshold.critical_zero_width_near_half_compressed_slab_1_packet_16).1 e t d he (hp 0) hd x y hx hy

private theorem chart_101000 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 0 r_101000 := seam_corner_chart_half_eq (r:=r_101000) true
  (by decide +kernel) (by decide +kernel) chart_1010000 chart_1010001

private def r_101001 : RayRectangle := ⟨⟨(1/4:ℚ),(1/2:ℚ)⟩,⟨(0:ℚ),(1/4:ℚ)⟩⟩

private theorem chart_101001 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 0 r_101001 := by
  intro e t d hp x y hx hy
  have he : (0≤e ∧ e≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains,Matrix.cons_val_two] using hp 2
  have hd : (0≤d ∧ d≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains] using hp 1
  exact (HlawkaSchatten.LpThreshold.critical_zero_width_near_half_compressed_slab_1_packet_3).2 e t d he (hp 0) hd x y hx hy

private theorem chart_10100 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 0 r_10100 := seam_corner_chart_half_eq (r:=r_10100) false
  (by decide +kernel) (by decide +kernel) chart_101000 chart_101001

private def r_10101 : RayRectangle := ⟨⟨(0:ℚ),(1/2:ℚ)⟩,⟨(1/4:ℚ),(1/2:ℚ)⟩⟩

private def r_101010 : RayRectangle := ⟨⟨(0:ℚ),(1/4:ℚ)⟩,⟨(1/4:ℚ),(1/2:ℚ)⟩⟩

private theorem chart_101010 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 0 r_101010 := by
  intro e t d hp x y hx hy
  have he : (0≤e ∧ e≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains,Matrix.cons_val_two] using hp 2
  have hd : (0≤d ∧ d≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains] using hp 1
  exact (HlawkaSchatten.LpThreshold.critical_zero_width_near_half_compressed_slab_1_packet_6).2.1 e t d he (hp 0) hd x y hx hy

private def r_101011 : RayRectangle := ⟨⟨(1/4:ℚ),(1/2:ℚ)⟩,⟨(1/4:ℚ),(1/2:ℚ)⟩⟩

private theorem chart_101011 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 0 r_101011 := by
  intro e t d hp x y hx hy
  have he : (0≤e ∧ e≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains,Matrix.cons_val_two] using hp 2
  have hd : (0≤d ∧ d≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains] using hp 1
  exact (HlawkaSchatten.LpThreshold.critical_zero_width_near_half_compressed_slab_1_packet_5).1 e t d he (hp 0) hd x y hx hy

private theorem chart_10101 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 0 r_10101 := seam_corner_chart_half_eq (r:=r_10101) false
  (by decide +kernel) (by decide +kernel) chart_101010 chart_101011

private theorem chart_1010 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 0 r_1010 := seam_corner_chart_half_eq (r:=r_1010) true
  (by decide +kernel) (by decide +kernel) chart_10100 chart_10101

private def r_1011 : RayRectangle := ⟨⟨(0:ℚ),(1/2:ℚ)⟩,⟨(1/2:ℚ),(1:ℚ)⟩⟩

private theorem chart_1011 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 0 r_1011 := by
  intro e t d hp x y hx hy
  have he : (0≤e ∧ e≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains,Matrix.cons_val_two] using hp 2
  have hd : (0≤d ∧ d≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains] using hp 1
  exact (HlawkaSchatten.LpThreshold.critical_zero_width_near_half_compressed_slab_1_packet_12).2.1 e t d he (hp 0) hd x y hx hy

private theorem chart_101 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 0 r_101 := seam_corner_chart_half_eq (r:=r_101) true
  (by decide +kernel) (by decide +kernel) chart_1010 chart_1011

private theorem chart_10 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 0 r_10 := seam_corner_chart_half_eq (r:=r_10) true
  (by decide +kernel) (by decide +kernel) chart_100 chart_101

private def r_11 : RayRectangle := ⟨⟨(1/2:ℚ),(1:ℚ)⟩,⟨(-1:ℚ),(1:ℚ)⟩⟩

private def r_110 : RayRectangle := ⟨⟨(1/2:ℚ),(3/4:ℚ)⟩,⟨(-1:ℚ),(1:ℚ)⟩⟩

private def r_1100 : RayRectangle := ⟨⟨(1/2:ℚ),(3/4:ℚ)⟩,⟨(-1:ℚ),(0:ℚ)⟩⟩

private theorem chart_1100 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 0 r_1100 := by
  intro e t d hp x y hx hy
  have he : (0≤e ∧ e≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains,Matrix.cons_val_two] using hp 2
  have hd : (0≤d ∧ d≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains] using hp 1
  exact (HlawkaSchatten.LpThreshold.critical_zero_width_near_half_compressed_slab_1_packet_7).2.2 e t d he (hp 0) hd x y hx hy

private def r_1101 : RayRectangle := ⟨⟨(1/2:ℚ),(3/4:ℚ)⟩,⟨(0:ℚ),(1:ℚ)⟩⟩

private def r_11010 : RayRectangle := ⟨⟨(1/2:ℚ),(3/4:ℚ)⟩,⟨(0:ℚ),(1/2:ℚ)⟩⟩

private theorem chart_11010 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 0 r_11010 := by
  intro e t d hp x y hx hy
  have he : (0≤e ∧ e≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains,Matrix.cons_val_two] using hp 2
  have hd : (0≤d ∧ d≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains] using hp 1
  exact (HlawkaSchatten.LpThreshold.critical_zero_width_near_half_compressed_slab_1_packet_11).2.2 e t d he (hp 0) hd x y hx hy

private def r_11011 : RayRectangle := ⟨⟨(1/2:ℚ),(3/4:ℚ)⟩,⟨(1/2:ℚ),(1:ℚ)⟩⟩

private def r_110110 : RayRectangle := ⟨⟨(1/2:ℚ),(3/4:ℚ)⟩,⟨(1/2:ℚ),(3/4:ℚ)⟩⟩

private def r_1101100 : RayRectangle := ⟨⟨(1/2:ℚ),(3/4:ℚ)⟩,⟨(1/2:ℚ),(5/8:ℚ)⟩⟩

private theorem chart_1101100 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 0 r_1101100 := by
  intro e t d hp x y hx hy
  have he : (0≤e ∧ e≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains,Matrix.cons_val_two] using hp 2
  have hd : (0≤d ∧ d≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains] using hp 1
  exact (HlawkaSchatten.LpThreshold.critical_zero_width_near_half_compressed_slab_1_packet_16).2 e t d he (hp 0) hd x y hx hy

private def r_1101101 : RayRectangle := ⟨⟨(1/2:ℚ),(3/4:ℚ)⟩,⟨(5/8:ℚ),(3/4:ℚ)⟩⟩

private def r_11011010 : RayRectangle := ⟨⟨(1/2:ℚ),(5/8:ℚ)⟩,⟨(5/8:ℚ),(3/4:ℚ)⟩⟩

private theorem chart_11011010 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 0 r_11011010 := by
  intro e t d hp x y hx hy
  have he : (0≤e ∧ e≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains,Matrix.cons_val_two] using hp 2
  have hd : (0≤d ∧ d≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains] using hp 1
  exact (HlawkaSchatten.LpThreshold.critical_zero_width_near_half_compressed_slab_1_packet_10).2.1 e t d he (hp 0) hd x y hx hy

private def r_11011011 : RayRectangle := ⟨⟨(5/8:ℚ),(3/4:ℚ)⟩,⟨(5/8:ℚ),(3/4:ℚ)⟩⟩

private theorem chart_11011011 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 0 r_11011011 := by
  intro e t d hp x y hx hy
  have he : (0≤e ∧ e≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains,Matrix.cons_val_two] using hp 2
  have hd : (0≤d ∧ d≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains] using hp 1
  exact (HlawkaSchatten.LpThreshold.critical_zero_width_near_half_compressed_slab_1_packet_3).1 e t d he (hp 0) hd x y hx hy

private theorem chart_1101101 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 0 r_1101101 := seam_corner_chart_half_eq (r:=r_1101101) false
  (by decide +kernel) (by decide +kernel) chart_11011010 chart_11011011

private theorem chart_110110 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 0 r_110110 := seam_corner_chart_half_eq (r:=r_110110) true
  (by decide +kernel) (by decide +kernel) chart_1101100 chart_1101101

private def r_110111 : RayRectangle := ⟨⟨(1/2:ℚ),(3/4:ℚ)⟩,⟨(3/4:ℚ),(1:ℚ)⟩⟩

private theorem chart_110111 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 0 r_110111 := by
  intro e t d hp x y hx hy
  have he : (0≤e ∧ e≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains,Matrix.cons_val_two] using hp 2
  have hd : (0≤d ∧ d≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains] using hp 1
  exact (HlawkaSchatten.LpThreshold.critical_zero_width_near_half_compressed_slab_1_packet_11).2.1 e t d he (hp 0) hd x y hx hy

private theorem chart_11011 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 0 r_11011 := seam_corner_chart_half_eq (r:=r_11011) true
  (by decide +kernel) (by decide +kernel) chart_110110 chart_110111

private theorem chart_1101 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 0 r_1101 := seam_corner_chart_half_eq (r:=r_1101) true
  (by decide +kernel) (by decide +kernel) chart_11010 chart_11011

private theorem chart_110 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 0 r_110 := seam_corner_chart_half_eq (r:=r_110) true
  (by decide +kernel) (by decide +kernel) chart_1100 chart_1101

private def r_111 : RayRectangle := ⟨⟨(3/4:ℚ),(1:ℚ)⟩,⟨(-1:ℚ),(1:ℚ)⟩⟩

private def r_1110 : RayRectangle := ⟨⟨(3/4:ℚ),(7/8:ℚ)⟩,⟨(-1:ℚ),(1:ℚ)⟩⟩

private def r_11100 : RayRectangle := ⟨⟨(3/4:ℚ),(7/8:ℚ)⟩,⟨(-1:ℚ),(0:ℚ)⟩⟩

private theorem chart_11100 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 0 r_11100 := by
  intro e t d hp x y hx hy
  have he : (0≤e ∧ e≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains,Matrix.cons_val_two] using hp 2
  have hd : (0≤d ∧ d≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains] using hp 1
  exact (HlawkaSchatten.LpThreshold.critical_zero_width_near_half_compressed_slab_1_packet_1).2 e t d he (hp 0) hd x y hx hy

private def r_11101 : RayRectangle := ⟨⟨(3/4:ℚ),(7/8:ℚ)⟩,⟨(0:ℚ),(1:ℚ)⟩⟩

private def r_111010 : RayRectangle := ⟨⟨(3/4:ℚ),(7/8:ℚ)⟩,⟨(0:ℚ),(1/2:ℚ)⟩⟩

private theorem chart_111010 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 0 r_111010 := by
  intro e t d hp x y hx hy
  have he : (0≤e ∧ e≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains,Matrix.cons_val_two] using hp 2
  have hd : (0≤d ∧ d≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains] using hp 1
  exact (HlawkaSchatten.LpThreshold.critical_zero_width_near_half_compressed_slab_1_packet_9).2.2 e t d he (hp 0) hd x y hx hy

private def r_111011 : RayRectangle := ⟨⟨(3/4:ℚ),(7/8:ℚ)⟩,⟨(1/2:ℚ),(1:ℚ)⟩⟩

private def r_1110110 : RayRectangle := ⟨⟨(3/4:ℚ),(7/8:ℚ)⟩,⟨(1/2:ℚ),(3/4:ℚ)⟩⟩

private theorem chart_1110110 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 0 r_1110110 := by
  intro e t d hp x y hx hy
  have he : (0≤e ∧ e≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains,Matrix.cons_val_two] using hp 2
  have hd : (0≤d ∧ d≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains] using hp 1
  exact (HlawkaSchatten.LpThreshold.critical_zero_width_near_half_compressed_slab_1_packet_15).2.2.1 e t d he (hp 0) hd x y hx hy

private def r_1110111 : RayRectangle := ⟨⟨(3/4:ℚ),(7/8:ℚ)⟩,⟨(3/4:ℚ),(1:ℚ)⟩⟩

private def r_11101110 : RayRectangle := ⟨⟨(3/4:ℚ),(7/8:ℚ)⟩,⟨(3/4:ℚ),(7/8:ℚ)⟩⟩

private def r_111011100 : RayRectangle := ⟨⟨(3/4:ℚ),(7/8:ℚ)⟩,⟨(3/4:ℚ),(13/16:ℚ)⟩⟩

private theorem chart_111011100 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 0 r_111011100 := by
  intro e t d hp x y hx hy
  have he : (0≤e ∧ e≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains,Matrix.cons_val_two] using hp 2
  have hd : (0≤d ∧ d≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains] using hp 1
  exact (HlawkaSchatten.LpThreshold.critical_zero_width_near_half_compressed_slab_1_packet_15).1 e t d he (hp 0) hd x y hx hy

private def r_111011101 : RayRectangle := ⟨⟨(3/4:ℚ),(7/8:ℚ)⟩,⟨(13/16:ℚ),(7/8:ℚ)⟩⟩

private def r_1110111010 : RayRectangle := ⟨⟨(3/4:ℚ),(13/16:ℚ)⟩,⟨(13/16:ℚ),(7/8:ℚ)⟩⟩

private theorem chart_1110111010 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 0 r_1110111010 := by
  intro e t d hp x y hx hy
  have he : (0≤e ∧ e≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains,Matrix.cons_val_two] using hp 2
  have hd : (0≤d ∧ d≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains] using hp 1
  exact (HlawkaSchatten.LpThreshold.critical_zero_width_near_half_compressed_slab_1_packet_14).1 e t d he (hp 0) hd x y hx hy

private def r_1110111011 : RayRectangle := ⟨⟨(13/16:ℚ),(7/8:ℚ)⟩,⟨(13/16:ℚ),(7/8:ℚ)⟩⟩

private theorem chart_1110111011 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 0 r_1110111011 := by
  intro e t d hp x y hx hy
  have he : (0≤e ∧ e≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains,Matrix.cons_val_two] using hp 2
  have hd : (0≤d ∧ d≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains] using hp 1
  exact (HlawkaSchatten.LpThreshold.critical_zero_width_near_half_compressed_slab_1_packet_2).1 e t d he (hp 0) hd x y hx hy

private theorem chart_111011101 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 0 r_111011101 := seam_corner_chart_half_eq (r:=r_111011101) false
  (by decide +kernel) (by decide +kernel) chart_1110111010 chart_1110111011

private theorem chart_11101110 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 0 r_11101110 := seam_corner_chart_half_eq (r:=r_11101110) true
  (by decide +kernel) (by decide +kernel) chart_111011100 chart_111011101

private def r_11101111 : RayRectangle := ⟨⟨(3/4:ℚ),(7/8:ℚ)⟩,⟨(7/8:ℚ),(1:ℚ)⟩⟩

private theorem chart_11101111 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 0 r_11101111 := by
  intro e t d hp x y hx hy
  have he : (0≤e ∧ e≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains,Matrix.cons_val_two] using hp 2
  have hd : (0≤d ∧ d≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains] using hp 1
  exact (HlawkaSchatten.LpThreshold.critical_zero_width_near_half_compressed_slab_1_packet_17).1 e t d he (hp 0) hd x y hx hy

private theorem chart_1110111 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 0 r_1110111 := seam_corner_chart_half_eq (r:=r_1110111) true
  (by decide +kernel) (by decide +kernel) chart_11101110 chart_11101111

private theorem chart_111011 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 0 r_111011 := seam_corner_chart_half_eq (r:=r_111011) true
  (by decide +kernel) (by decide +kernel) chart_1110110 chart_1110111

private theorem chart_11101 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 0 r_11101 := seam_corner_chart_half_eq (r:=r_11101) true
  (by decide +kernel) (by decide +kernel) chart_111010 chart_111011

private theorem chart_1110 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 0 r_1110 := seam_corner_chart_half_eq (r:=r_1110) true
  (by decide +kernel) (by decide +kernel) chart_11100 chart_11101

private def r_1111 : RayRectangle := ⟨⟨(7/8:ℚ),(1:ℚ)⟩,⟨(-1:ℚ),(1:ℚ)⟩⟩

private theorem chart_1111 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 0 r_1111 := by
  intro e t d hp x y hx hy
  have he : (0≤e ∧ e≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains,Matrix.cons_val_two] using hp 2
  have hd : (0≤d ∧ d≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains] using hp 1
  exact (HlawkaSchatten.LpThreshold.critical_zero_width_near_half_compressed_slab_1_packet_15).2.1 e t d he (hp 0) hd x y hx hy

private theorem chart_111 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 0 r_111 := seam_corner_chart_half_eq (r:=r_111) false
  (by decide +kernel) (by decide +kernel) chart_1110 chart_1111

private theorem chart_11 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 0 r_11 := seam_corner_chart_half_eq (r:=r_11) false
  (by decide +kernel) (by decide +kernel) chart_110 chart_111

private theorem chart_1 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 0 r_1 := seam_corner_chart_half_eq (r:=r_1) false
  (by decide +kernel) (by decide +kernel) chart_10 chart_11

private theorem chart_root : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 0 r_root := seam_corner_chart_half_eq (r:=r_root) false
  (by decide +kernel) (by decide +kernel) chart_0 chart_1

theorem verified : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 0 RayRectangle.root := chart_root

end HlawkaSeamMixedSlab1Chart0
end

section
open HlawkaSchatten.Threshold

namespace HlawkaSeamMixedSlab1Chart1

private def r_root : RayRectangle := RayRectangle.root

private def r_0 : RayRectangle := ⟨⟨(-1:ℚ),(0:ℚ)⟩,⟨(-1:ℚ),(1:ℚ)⟩⟩

private theorem chart_0 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 1 r_0 := by
  intro e t d hp x y hx hy
  have he : (0≤e ∧ e≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains,Matrix.cons_val_two] using hp 2
  have hd : (0≤d ∧ d≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains] using hp 1
  exact (HlawkaSchatten.LpThreshold.critical_zero_width_near_half_compressed_slab_1_packet_4).2 e t d he (hp 0) hd x y hx hy

private def r_1 : RayRectangle := ⟨⟨(0:ℚ),(1:ℚ)⟩,⟨(-1:ℚ),(1:ℚ)⟩⟩

private def r_10 : RayRectangle := ⟨⟨(0:ℚ),(1/2:ℚ)⟩,⟨(-1:ℚ),(1:ℚ)⟩⟩

private theorem chart_10 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 1 r_10 := by
  intro e t d hp x y hx hy
  have he : (0≤e ∧ e≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains,Matrix.cons_val_two] using hp 2
  have hd : (0≤d ∧ d≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains] using hp 1
  exact (HlawkaSchatten.LpThreshold.critical_zero_width_near_half_compressed_slab_1_packet_5).2.1 e t d he (hp 0) hd x y hx hy

private def r_11 : RayRectangle := ⟨⟨(1/2:ℚ),(1:ℚ)⟩,⟨(-1:ℚ),(1:ℚ)⟩⟩

private theorem chart_11 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 1 r_11 := by
  intro e t d hp x y hx hy
  have he : (0≤e ∧ e≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains,Matrix.cons_val_two] using hp 2
  have hd : (0≤d ∧ d≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains] using hp 1
  exact (HlawkaSchatten.LpThreshold.critical_zero_width_near_half_compressed_slab_1_packet_4).1 e t d he (hp 0) hd x y hx hy

private theorem chart_1 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 1 r_1 := seam_corner_chart_half_eq (r:=r_1) false
  (by decide +kernel) (by decide +kernel) chart_10 chart_11

private theorem chart_root : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 1 r_root := seam_corner_chart_half_eq (r:=r_root) false
  (by decide +kernel) (by decide +kernel) chart_0 chart_1

theorem verified : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 1 RayRectangle.root := chart_root

end HlawkaSeamMixedSlab1Chart1
end

section
open HlawkaSchatten.Threshold

namespace HlawkaSeamMixedSlab1Chart2

private def r_root : RayRectangle := RayRectangle.root

private def r_0 : RayRectangle := ⟨⟨(-1:ℚ),(0:ℚ)⟩,⟨(-1:ℚ),(1:ℚ)⟩⟩

private theorem chart_0 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 2 r_0 := by
  intro e t d hp x y hx hy
  have he : (0≤e ∧ e≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains,Matrix.cons_val_two] using hp 2
  have hd : (0≤d ∧ d≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains] using hp 1
  exact (HlawkaSchatten.LpThreshold.critical_zero_width_near_half_compressed_slab_1_packet_7).2.1 e t d he (hp 0) hd x y hx hy

private def r_1 : RayRectangle := ⟨⟨(0:ℚ),(1:ℚ)⟩,⟨(-1:ℚ),(1:ℚ)⟩⟩

private def r_10 : RayRectangle := ⟨⟨(0:ℚ),(1/2:ℚ)⟩,⟨(-1:ℚ),(1:ℚ)⟩⟩

private theorem chart_10 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 2 r_10 := by
  intro e t d hp x y hx hy
  have he : (0≤e ∧ e≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains,Matrix.cons_val_two] using hp 2
  have hd : (0≤d ∧ d≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains] using hp 1
  exact (HlawkaSchatten.LpThreshold.critical_zero_width_near_half_compressed_slab_1_packet_13).2 e t d he (hp 0) hd x y hx hy

private def r_11 : RayRectangle := ⟨⟨(1/2:ℚ),(1:ℚ)⟩,⟨(-1:ℚ),(1:ℚ)⟩⟩

private def r_110 : RayRectangle := ⟨⟨(1/2:ℚ),(3/4:ℚ)⟩,⟨(-1:ℚ),(1:ℚ)⟩⟩

private def r_1100 : RayRectangle := ⟨⟨(1/2:ℚ),(3/4:ℚ)⟩,⟨(-1:ℚ),(0:ℚ)⟩⟩

private theorem chart_1100 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 2 r_1100 := by
  intro e t d hp x y hx hy
  have he : (0≤e ∧ e≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains,Matrix.cons_val_two] using hp 2
  have hd : (0≤d ∧ d≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains] using hp 1
  exact (HlawkaSchatten.LpThreshold.critical_zero_width_near_half_compressed_slab_1_packet_10).2.2 e t d he (hp 0) hd x y hx hy

private def r_1101 : RayRectangle := ⟨⟨(1/2:ℚ),(3/4:ℚ)⟩,⟨(0:ℚ),(1:ℚ)⟩⟩

private def r_11010 : RayRectangle := ⟨⟨(1/2:ℚ),(3/4:ℚ)⟩,⟨(0:ℚ),(1/2:ℚ)⟩⟩

private theorem chart_11010 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 2 r_11010 := by
  intro e t d hp x y hx hy
  have he : (0≤e ∧ e≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains,Matrix.cons_val_two] using hp 2
  have hd : (0≤d ∧ d≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains] using hp 1
  exact (HlawkaSchatten.LpThreshold.critical_zero_width_near_half_compressed_slab_1_packet_15).2.2.2.1 e t d he (hp 0) hd x y hx hy

private def r_11011 : RayRectangle := ⟨⟨(1/2:ℚ),(3/4:ℚ)⟩,⟨(1/2:ℚ),(1:ℚ)⟩⟩

private def r_110110 : RayRectangle := ⟨⟨(1/2:ℚ),(3/4:ℚ)⟩,⟨(1/2:ℚ),(3/4:ℚ)⟩⟩

private theorem chart_110110 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 2 r_110110 := by
  intro e t d hp x y hx hy
  have he : (0≤e ∧ e≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains,Matrix.cons_val_two] using hp 2
  have hd : (0≤d ∧ d≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains] using hp 1
  exact (HlawkaSchatten.LpThreshold.critical_zero_width_near_half_compressed_slab_1_packet_15).2.2.2.2.1 e t d he (hp 0) hd x y hx hy

private def r_110111 : RayRectangle := ⟨⟨(1/2:ℚ),(3/4:ℚ)⟩,⟨(3/4:ℚ),(1:ℚ)⟩⟩

private theorem chart_110111 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 2 r_110111 := by
  intro e t d hp x y hx hy
  have he : (0≤e ∧ e≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains,Matrix.cons_val_two] using hp 2
  have hd : (0≤d ∧ d≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains] using hp 1
  exact (HlawkaSchatten.LpThreshold.critical_zero_width_near_half_compressed_slab_1_packet_0).1 e t d he (hp 0) hd x y hx hy

private theorem chart_11011 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 2 r_11011 := seam_corner_chart_half_eq (r:=r_11011) true
  (by decide +kernel) (by decide +kernel) chart_110110 chart_110111

private theorem chart_1101 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 2 r_1101 := seam_corner_chart_half_eq (r:=r_1101) true
  (by decide +kernel) (by decide +kernel) chart_11010 chart_11011

private theorem chart_110 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 2 r_110 := seam_corner_chart_half_eq (r:=r_110) true
  (by decide +kernel) (by decide +kernel) chart_1100 chart_1101

private def r_111 : RayRectangle := ⟨⟨(3/4:ℚ),(1:ℚ)⟩,⟨(-1:ℚ),(1:ℚ)⟩⟩

private def r_1110 : RayRectangle := ⟨⟨(3/4:ℚ),(7/8:ℚ)⟩,⟨(-1:ℚ),(1:ℚ)⟩⟩

private def r_11100 : RayRectangle := ⟨⟨(3/4:ℚ),(7/8:ℚ)⟩,⟨(-1:ℚ),(0:ℚ)⟩⟩

private theorem chart_11100 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 2 r_11100 := by
  intro e t d hp x y hx hy
  have he : (0≤e ∧ e≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains,Matrix.cons_val_two] using hp 2
  have hd : (0≤d ∧ d≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains] using hp 1
  exact (HlawkaSchatten.LpThreshold.critical_zero_width_near_half_compressed_slab_1_packet_12).2.2.2.2 e t d he (hp 0) hd x y hx hy

private def r_11101 : RayRectangle := ⟨⟨(3/4:ℚ),(7/8:ℚ)⟩,⟨(0:ℚ),(1:ℚ)⟩⟩

private def r_111010 : RayRectangle := ⟨⟨(3/4:ℚ),(7/8:ℚ)⟩,⟨(0:ℚ),(1/2:ℚ)⟩⟩

private theorem chart_111010 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 2 r_111010 := by
  intro e t d hp x y hx hy
  have he : (0≤e ∧ e≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains,Matrix.cons_val_two] using hp 2
  have hd : (0≤d ∧ d≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains] using hp 1
  exact (HlawkaSchatten.LpThreshold.critical_zero_width_near_half_compressed_slab_1_packet_2).2.1 e t d he (hp 0) hd x y hx hy

private def r_111011 : RayRectangle := ⟨⟨(3/4:ℚ),(7/8:ℚ)⟩,⟨(1/2:ℚ),(1:ℚ)⟩⟩

private def r_1110110 : RayRectangle := ⟨⟨(3/4:ℚ),(7/8:ℚ)⟩,⟨(1/2:ℚ),(3/4:ℚ)⟩⟩

private theorem chart_1110110 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 2 r_1110110 := by
  intro e t d hp x y hx hy
  have he : (0≤e ∧ e≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains,Matrix.cons_val_two] using hp 2
  have hd : (0≤d ∧ d≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains] using hp 1
  exact (HlawkaSchatten.LpThreshold.critical_zero_width_near_half_compressed_slab_1_packet_15).2.2.2.2.2.1 e t d he (hp 0) hd x y hx hy

private def r_1110111 : RayRectangle := ⟨⟨(3/4:ℚ),(7/8:ℚ)⟩,⟨(3/4:ℚ),(1:ℚ)⟩⟩

private def r_11101110 : RayRectangle := ⟨⟨(3/4:ℚ),(7/8:ℚ)⟩,⟨(3/4:ℚ),(7/8:ℚ)⟩⟩

private theorem chart_11101110 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 2 r_11101110 := by
  intro e t d hp x y hx hy
  have he : (0≤e ∧ e≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains,Matrix.cons_val_two] using hp 2
  have hd : (0≤d ∧ d≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains] using hp 1
  exact (HlawkaSchatten.LpThreshold.critical_zero_width_near_half_compressed_slab_1_packet_15).2.2.2.2.2.2 e t d he (hp 0) hd x y hx hy

private def r_11101111 : RayRectangle := ⟨⟨(3/4:ℚ),(7/8:ℚ)⟩,⟨(7/8:ℚ),(1:ℚ)⟩⟩

private def r_111011110 : RayRectangle := ⟨⟨(3/4:ℚ),(7/8:ℚ)⟩,⟨(7/8:ℚ),(15/16:ℚ)⟩⟩

private theorem chart_111011110 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 2 r_111011110 := by
  intro e t d hp x y hx hy
  have he : (0≤e ∧ e≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains,Matrix.cons_val_two] using hp 2
  have hd : (0≤d ∧ d≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains] using hp 1
  exact (HlawkaSchatten.LpThreshold.critical_zero_width_near_half_compressed_slab_1_packet_17).2 e t d he (hp 0) hd x y hx hy

private def r_111011111 : RayRectangle := ⟨⟨(3/4:ℚ),(7/8:ℚ)⟩,⟨(15/16:ℚ),(1:ℚ)⟩⟩

private def r_1110111110 : RayRectangle := ⟨⟨(3/4:ℚ),(7/8:ℚ)⟩,⟨(15/16:ℚ),(31/32:ℚ)⟩⟩

private theorem chart_1110111110 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 2 r_1110111110 := by
  intro e t d hp x y hx hy
  have he : (0≤e ∧ e≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains,Matrix.cons_val_two] using hp 2
  have hd : (0≤d ∧ d≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains] using hp 1
  exact (HlawkaSchatten.LpThreshold.critical_zero_width_near_half_compressed_slab_1_packet_10).1 e t d he (hp 0) hd x y hx hy

private def r_1110111111 : RayRectangle := ⟨⟨(3/4:ℚ),(7/8:ℚ)⟩,⟨(31/32:ℚ),(1:ℚ)⟩⟩

private def r_11101111110 : RayRectangle := ⟨⟨(3/4:ℚ),(13/16:ℚ)⟩,⟨(31/32:ℚ),(1:ℚ)⟩⟩

private theorem chart_11101111110 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 2 r_11101111110 := by
  intro e t d hp x y hx hy
  have he : (0≤e ∧ e≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains,Matrix.cons_val_two] using hp 2
  have hd : (0≤d ∧ d≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains] using hp 1
  exact (HlawkaSchatten.LpThreshold.critical_zero_width_near_half_compressed_slab_1_packet_6).1 e t d he (hp 0) hd x y hx hy

private def r_11101111111 : RayRectangle := ⟨⟨(13/16:ℚ),(7/8:ℚ)⟩,⟨(31/32:ℚ),(1:ℚ)⟩⟩

private def r_111011111110 : RayRectangle := ⟨⟨(13/16:ℚ),(7/8:ℚ)⟩,⟨(31/32:ℚ),(63/64:ℚ)⟩⟩

private def r_1110111111100 : RayRectangle := ⟨⟨(13/16:ℚ),(27/32:ℚ)⟩,⟨(31/32:ℚ),(63/64:ℚ)⟩⟩

private theorem chart_1110111111100 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 2 r_1110111111100 := by
  intro e t d hp x y hx hy
  have he : (0≤e ∧ e≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains,Matrix.cons_val_two] using hp 2
  have hd : (0≤d ∧ d≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains] using hp 1
  exact (HlawkaSchatten.LpThreshold.critical_zero_width_near_half_compressed_slab_1_packet_9).2.1 e t d he (hp 0) hd x y hx hy

private def r_1110111111101 : RayRectangle := ⟨⟨(27/32:ℚ),(7/8:ℚ)⟩,⟨(31/32:ℚ),(63/64:ℚ)⟩⟩

private theorem chart_1110111111101 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 2 r_1110111111101 := by
  intro e t d hp x y hx hy
  have he : (0≤e ∧ e≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains,Matrix.cons_val_two] using hp 2
  have hd : (0≤d ∧ d≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains] using hp 1
  exact (HlawkaSchatten.LpThreshold.critical_zero_width_near_half_compressed_slab_1_packet_7).1 e t d he (hp 0) hd x y hx hy

private theorem chart_111011111110 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 2 r_111011111110 := seam_corner_chart_half_eq (r:=r_111011111110) false
  (by decide +kernel) (by decide +kernel) chart_1110111111100 chart_1110111111101

private def r_111011111111 : RayRectangle := ⟨⟨(13/16:ℚ),(7/8:ℚ)⟩,⟨(63/64:ℚ),(1:ℚ)⟩⟩

private def r_1110111111110 : RayRectangle := ⟨⟨(13/16:ℚ),(27/32:ℚ)⟩,⟨(63/64:ℚ),(1:ℚ)⟩⟩

private theorem chart_1110111111110 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 2 r_1110111111110 := by
  intro e t d hp x y hx hy
  have he : (0≤e ∧ e≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains,Matrix.cons_val_two] using hp 2
  have hd : (0≤d ∧ d≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains] using hp 1
  exact (HlawkaSchatten.LpThreshold.critical_zero_width_near_half_compressed_slab_1_packet_14).2 e t d he (hp 0) hd x y hx hy

private def r_1110111111111 : RayRectangle := ⟨⟨(27/32:ℚ),(7/8:ℚ)⟩,⟨(63/64:ℚ),(1:ℚ)⟩⟩

private def r_11101111111110 : RayRectangle := ⟨⟨(27/32:ℚ),(7/8:ℚ)⟩,⟨(63/64:ℚ),(127/128:ℚ)⟩⟩

private theorem chart_11101111111110 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 2 r_11101111111110 := by
  intro e t d hp x y hx hy
  have he : (0≤e ∧ e≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains,Matrix.cons_val_two] using hp 2
  have hd : (0≤d ∧ d≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains] using hp 1
  exact (HlawkaSchatten.LpThreshold.critical_zero_width_near_half_compressed_slab_1_packet_11).1 e t d he (hp 0) hd x y hx hy

private def r_11101111111111 : RayRectangle := ⟨⟨(27/32:ℚ),(7/8:ℚ)⟩,⟨(127/128:ℚ),(1:ℚ)⟩⟩

private theorem chart_11101111111111 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 2 r_11101111111111 := by
  intro e t d hp x y hx hy
  have he : (0≤e ∧ e≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains,Matrix.cons_val_two] using hp 2
  have hd : (0≤d ∧ d≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains] using hp 1
  exact (HlawkaSchatten.LpThreshold.critical_zero_width_near_half_compressed_slab_1_packet_12).1 e t d he (hp 0) hd x y hx hy

private theorem chart_1110111111111 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 2 r_1110111111111 := seam_corner_chart_half_eq (r:=r_1110111111111) true
  (by decide +kernel) (by decide +kernel) chart_11101111111110 chart_11101111111111

private theorem chart_111011111111 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 2 r_111011111111 := seam_corner_chart_half_eq (r:=r_111011111111) false
  (by decide +kernel) (by decide +kernel) chart_1110111111110 chart_1110111111111

private theorem chart_11101111111 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 2 r_11101111111 := seam_corner_chart_half_eq (r:=r_11101111111) true
  (by decide +kernel) (by decide +kernel) chart_111011111110 chart_111011111111

private theorem chart_1110111111 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 2 r_1110111111 := seam_corner_chart_half_eq (r:=r_1110111111) false
  (by decide +kernel) (by decide +kernel) chart_11101111110 chart_11101111111

private theorem chart_111011111 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 2 r_111011111 := seam_corner_chart_half_eq (r:=r_111011111) true
  (by decide +kernel) (by decide +kernel) chart_1110111110 chart_1110111111

private theorem chart_11101111 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 2 r_11101111 := seam_corner_chart_half_eq (r:=r_11101111) true
  (by decide +kernel) (by decide +kernel) chart_111011110 chart_111011111

private theorem chart_1110111 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 2 r_1110111 := seam_corner_chart_half_eq (r:=r_1110111) true
  (by decide +kernel) (by decide +kernel) chart_11101110 chart_11101111

private theorem chart_111011 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 2 r_111011 := seam_corner_chart_half_eq (r:=r_111011) true
  (by decide +kernel) (by decide +kernel) chart_1110110 chart_1110111

private theorem chart_11101 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 2 r_11101 := seam_corner_chart_half_eq (r:=r_11101) true
  (by decide +kernel) (by decide +kernel) chart_111010 chart_111011

private theorem chart_1110 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 2 r_1110 := seam_corner_chart_half_eq (r:=r_1110) true
  (by decide +kernel) (by decide +kernel) chart_11100 chart_11101

private def r_1111 : RayRectangle := ⟨⟨(7/8:ℚ),(1:ℚ)⟩,⟨(-1:ℚ),(1:ℚ)⟩⟩

private theorem chart_1111 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 2 r_1111 := by
  intro e t d hp x y hx hy
  have he : (0≤e ∧ e≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains,Matrix.cons_val_two] using hp 2
  have hd : (0≤d ∧ d≤1/100) := by
    simpa [seamNearHalfBox,RatInterval.Contains] using hp 1
  exact (HlawkaSchatten.LpThreshold.critical_zero_width_near_half_compressed_slab_1_packet_12).2.2.1 e t d he (hp 0) hd x y hx hy

private theorem chart_111 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 2 r_111 := seam_corner_chart_half_eq (r:=r_111) false
  (by decide +kernel) (by decide +kernel) chart_1110 chart_1111

private theorem chart_11 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 2 r_11 := seam_corner_chart_half_eq (r:=r_11) false
  (by decide +kernel) (by decide +kernel) chart_110 chart_111

private theorem chart_1 : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 2 r_1 := seam_corner_chart_half_eq (r:=r_1) false
  (by decide +kernel) (by decide +kernel) chart_10 chart_11

private theorem chart_root : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 2 r_root := seam_corner_chart_half_eq (r:=r_root) false
  (by decide +kernel) (by decide +kernel) chart_0 chart_1

theorem verified : SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) 2 RayRectangle.root := chart_root

end HlawkaSeamMixedSlab1Chart2
end

section
open Set HlawkaSchatten.Threshold

theorem seam_corner_slab_1 (e t d : ℝ) (he : e∈Icc 0 (1/100))
    (ht : t∈Icc ((4/25:ℚ):ℝ) ((9/50:ℚ):ℝ)) (hd : d∈Icc 0 (1/100)) :
    ScalarBudget criticalQ (seamWeights e t d) 1 := by
  have H : ∀ j, SeamCornerChart criticalQ (23:ℚ) (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)) j RayRectangle.root := by
    intro j
    fin_cases j
    · exact HlawkaSeamMixedSlab1Chart0.verified
    · exact HlawkaSeamMixedSlab1Chart1.verified
    · exact HlawkaSeamMixedSlab1Chart2.verified
  have hp : (seamNearHalfBox (4/25:ℚ) (9/50:ℚ)).Contains ![t,d,e] := by
    intro j
    fin_cases j
    · exact ht
    · simpa [seamNearHalfBox,RatInterval.Contains] using hd
    · simpa [seamNearHalfBox,RatInterval.Contains,Matrix.cons_val_two] using he
  exact seam_near_half_budget_of_charts (by norm_num) (by norm_num) (by norm_num) (by norm_num) H e t d hp
end

theorem solution :
    let B := fun v : Fin 4 → ℝ => ∃ a : Fin 3 → ℝ, (∀ j,0≤a j) ∧ (∑ j,a j)≤1 ∧
      ∀ x : Fin 3 → ℝ, ∃ h : ℝ,
        (∑ i,v i*|(![x 0+x 1+x 2,x 0-x 1-x 2,-x 0+x 1-x 2,-x 0-x 1+x 2] i-h)/2| ^
          (Real.log 3/Real.log 2)) ≤ ∑ j,a j*|x j|^(Real.log 3/Real.log 2)
    ∀ e t d : ℝ, (0≤e ∧ e≤1/100) → (((4/25:ℚ):ℝ)≤t ∧ t≤((9/50:ℚ):ℝ)) →
      (0≤d ∧ d≤1/100) → B (![1/2-d,(1/2+d-e)*(1-t),(1/2+d-e)*t,e] : Fin 4 → ℝ) := by
  intro B e t d he ht hd
  exact seam_corner_slab_1 e t d he ht hd

#print axioms solution
