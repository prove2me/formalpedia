-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_high_zero_width
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:11:02.123232+00:00
-- url     : https://prove2.me/submissions/1c5bf1ff-869c-48bf-a5cc-8cd2a70ed670

import Theorems.hex_47.hex_77.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_rebin150_p00
import Theorems.hex_91.hex_94.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_rebin150_p01
import Theorems.hex_2a.hex_34.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_rebin150_p02
import Theorems.hex_62.hex_1d.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_rebin150_p03
import Theorems.hex_26.hex_f1.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_rebin150_p04
import Theorems.hex_af.hex_c0.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_rebin150_p05
import Theorems.hex_76.hex_4e.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_rebin150_p06
import Theorems.hex_a5.hex_09.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_rebin150_p07
import Theorems.hex_6e.hex_fe.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_rebin150_p08
import Theorems.hex_54.hex_c2.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_rebin150_p09
import Theorems.hex_54.hex_24.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_rebin150_p10
import Theorems.hex_f9.hex_96.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_rebin150_p11
import Theorems.hex_d2.hex_6e.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_rebin150_p12
import Theorems.hex_ff.hex_41.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_rebin150_p13
import Theorems.hex_7f.hex_eb.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_rebin150_p14
import Theorems.hex_80.hex_3e.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_rebin150_p15
import Theorems.hex_11.hex_48.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_rebin150_p16
import Theorems.hex_f9.hex_c0.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_rebin150_p17
import Theorems.hex_fb.hex_4b.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_rebin150_p18
import Theorems.hex_0e.hex_5d.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_rebin150_p19
import Theorems.hex_02.hex_41.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_rebin150_p20
import Theorems.hex_3c.hex_e7.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_rebin150_p21
import Theorems.hex_84.hex_db.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_rebin150_p22
import Theorems.hex_e7.hex_c8.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_rebin150_p23
import Theorems.hex_c5.hex_aa.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_rebin150_p24
import Theorems.hex_e9.hex_9e.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_g0
import Theorems.hex_42.hex_0f.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_g1
import Theorems.hex_ad.hex_07.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_g2
import Theorems.hex_d9.hex_a1.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_g3
import Theorems.hex_f5.hex_88.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_g4
import Theorems.hex_69.hex_8e.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_g5
import Theorems.hex_1e.hex_05.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_g6
import Theorems.hex_b2.hex_55.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_g7
import Theorems.hex_93.hex_c7.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_g8
import Theorems.hex_40.hex_05.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_g9
import Theorems.hex_e5.hex_a2.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_g10
import Theorems.hex_9e.hex_4c.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_g11
import Theorems.hex_d1.hex_71.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_g12
import Theorems.hex_57.hex_9d.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_g13
import Theorems.hex_7e.hex_36.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_g14
import Theorems.hex_59.hex_57.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_g15
import Theorems.hex_5c.hex_d4.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_g16
import Theorems.hex_62.hex_47.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_g17
import Theorems.hex_15.hex_c0.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_g18
import Theorems.hex_14.hex_6e.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_g19
import Theorems.hex_80.hex_87.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_g20
import Theorems.hex_0e.hex_f1.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_g21
import Theorems.hex_0e.hex_55.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_g22
import Theorems.hex_7e.hex_13.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_g23
import Theorems.hex_ac.hex_13.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_g24
import Theorems.hex_a9.hex_29.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_g25
import Theorems.hex_cc.hex_2b.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_g26
import Theorems.hex_ff.hex_ca.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_g27
import Theorems.hex_99.hex_98.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_g28
import Theorems.hex_b5.hex_54.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_g29
import Theorems.hex_c2.hex_ac.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_g30
import Theorems.hex_7e.hex_b7.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_g31
import Theorems.hex_f8.hex_7d.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_g32
import Theorems.hex_d2.hex_0c.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_g33
import Theorems.hex_e5.hex_00.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_g34
import Theorems.hex_cf.hex_7e.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_g35
import Theorems.hex_98.hex_52.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_g36
import Theorems.hex_3b.hex_29.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_g37
import Theorems.hex_05.hex_fa.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_g38
import Theorems.hex_e5.hex_7b.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_g39
import Theorems.hex_90.hex_e3.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_g40
import Theorems.hex_8d.hex_a2.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_g41
import Theorems.hex_03.hex_bf.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_g42
import Theorems.hex_a0.hex_02.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_g43
import Theorems.hex_a8.hex_e2.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_g44
import Theorems.hex_06.hex_48.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_g45
import Theorems.hex_2c.hex_57.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_g46
import Theorems.hex_87.hex_47.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_g47




































import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators NNReal Topology
set_option autoImplicit false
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
open Set Filter
open scoped BigOperators Topology

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def sortedWeightBox {n : ℕ} (lo hi : Fin n → ℝ) (mass : ℝ) : Set (Fin n → ℝ) :=
  {w | (∑ i,w i)=mass ∧ (∀ i,lo i≤w i ∧ w i≤hi i) ∧ Antitone w}

def isPinnedWeightValue {n : ℕ} (lo hi w : Fin n → ℝ) (value : ℝ) : Prop :=
  ∃ i, w i=value ∧ (lo i=w i ∨ w i=hi i)

theorem sortedWeightBox_convex {n : ℕ} (lo hi : Fin n → ℝ) (mass : ℝ) :
    Convex ℝ (sortedWeightBox lo hi mass) := by
  rintro x ⟨hmx,hBx,hOx⟩ y ⟨hmy,hBy,hOy⟩ a b ha hb hs
  change (∑ i,(a*x i+b*y i))=mass ∧
    (∀ i,lo i≤a*x i+b*y i ∧ a*x i+b*y i≤hi i) ∧
    Antitone (fun i => a*x i+b*y i)
  refine ⟨?_,?_,?_⟩
  · simp only [Finset.sum_add_distrib,←Finset.mul_sum,hmx,hmy,←add_mul,hs,one_mul]
  · intro i
    constructor
    · have H := add_le_add (mul_le_mul_of_nonneg_left (hBx i).1 ha)
        (mul_le_mul_of_nonneg_left (hBy i).1 hb)
      simpa only [←add_mul,hs,one_mul] using H
    · have H := add_le_add (mul_le_mul_of_nonneg_left (hBx i).2 ha)
        (mul_le_mul_of_nonneg_left (hBy i).2 hb)
      simpa only [←add_mul,hs,one_mul] using H
  · intro i j hij
    exact add_le_add (mul_le_mul_of_nonneg_left (hOx hij) ha) (mul_le_mul_of_nonneg_left (hOy hij) hb)

theorem sortedWeightBox_compact {n : ℕ} (lo hi : Fin n → ℝ) (mass : ℝ) :
    IsCompact (sortedWeightBox lo hi mass) := by
  let box := Set.pi Set.univ (fun i => Icc (lo i) (hi i))
  let totals : Set (Fin n → ℝ) := {w | (∑ i,w i)=mass}
  let sorted : Set (Fin n → ℝ) := ⋂ i, ⋂ j, ⋂ (_ : i≤j), {w | w j≤w i}
  have eq : sortedWeightBox lo hi mass=totals∩box∩sorted := by
    ext w
    simp only [totals,box,sorted,sortedWeightBox,mem_ofPred_eq,mem_inter_iff,
      Set.mem_pi,mem_univ,true_implies,mem_Icc,mem_iInter,Antitone,and_assoc]
  have compactBox : IsCompact box := isCompact_univ_pi (fun _ => isCompact_Icc)
  have closedTotals : IsClosed totals :=
    isClosed_eq (continuous_finsetSum _ (fun i _ => continuous_apply i)) continuous_const
  have closedSorted : IsClosed sorted :=
    isClosed_iInter (fun _ => isClosed_iInter (fun _ => isClosed_iInter (fun _ =>
      isClosed_le (continuous_apply _) (continuous_apply _))))
  rw [eq]
  exact compactBox.of_isClosed_subset
    ((closedTotals.inter compactBox.isClosed).inter closedSorted) (fun _ h => h.1.2)

theorem sortedWeightBox_subset_hull {n : ℕ} {lo hi : Fin n → ℝ} {mass : ℝ}
    {s : Set (Fin n → ℝ)} (hs : s.Finite)
    (hv : (sortedWeightBox lo hi mass).extremePoints ℝ ⊆ s) :
    sortedWeightBox lo hi mass⊆convexHull ℝ s := by
  rw [←closure_convexHull_extremePoints (sortedWeightBox_compact lo hi mass)
    (sortedWeightBox_convex lo hi mass)]
  exact closure_minimal (convexHull_mono hv) (hs.isClosed_convexHull ℝ)

private theorem affine_stays_le {a b d : ℝ} (h : a≤b) (hd : a=b → d=0) :
    ∀ᶠ t : ℝ in 𝓝 0,a+t*d≤b := by
  rcases h.eq_or_lt with he | hl
  · simp [hd he,he]
  · have cont : Continuous (fun t : ℝ => a+t*d) := continuous_const.add (continuous_id.mul continuous_const)
    have ev := cont.continuousAt.eventually_lt continuousAt_const
      (show a+(0:ℝ)*d<b by simpa only [zero_mul,add_zero] using hl)
    exact ev.mono (fun _ h => h.le)

private theorem sorted_weight_perturbation {n : ℕ} {lo hi w d : Fin n → ℝ} {mass : ℝ}
    (hw : w∈sortedWeightBox lo hi mass) (hd : (∑ i,d i)=0)
    (pin : ∀ i,(lo i=w i ∨ w i=hi i) → d i=0)
    (same : ∀ i j,w i=w j → d i=d j) :
    ∀ᶠ t : ℝ in 𝓝 0,(fun i => w i+t*d i)∈sortedWeightBox lo hi mass := by
  obtain ⟨hm,hBox,hOrd⟩ := hw
  have bounds : ∀ᶠ t : ℝ in 𝓝 0,∀ i,lo i≤w i+t*d i ∧ w i+t*d i≤hi i := by
    apply eventually_all.mpr
    intro i
    have l := affine_stays_le (d:=-d i) (neg_le_neg (hBox i).1)
      (fun h => by rw [pin i (Or.inl (neg_injective h).symm),neg_zero])
    have u := affine_stays_le (d:=d i) (hBox i).2 (fun h => pin i (Or.inr h))
    filter_upwards [l,u] with t hl hu
    exact ⟨by linarith only [hl],hu⟩
  have order : ∀ᶠ t : ℝ in 𝓝 0,∀ i j : Fin n,i≤j → w j+t*d j≤w i+t*d i := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases h : i≤j
    · have ev := affine_stays_le (d:=d j-d i) (sub_nonpos.mpr (hOrd h))
        (fun eq => sub_eq_zero.mpr (same j i (sub_eq_zero.mp eq)))
      filter_upwards [ev] with t hp _
      linarith only [hp]
    · exact Filter.Eventually.of_forall (fun _ bad => (h bad).elim)
  filter_upwards [bounds,order] with t hB hO
  refine ⟨?_,hB,fun i j hij => hO i j hij⟩
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,hm,hd,mul_zero,add_zero]

theorem extreme_sorted_weight_has_at_most_one_free_value {n : ℕ}
    {lo hi w : Fin n → ℝ} {mass a b : ℝ}
    (hw : w∈(sortedWeightBox lo hi mass).extremePoints ℝ)
    (ha : a∈range w) (hb : b∈range w)
    (haFree : ¬isPinnedWeightValue lo hi w a) (hbFree : ¬isPinnedWeightValue lo hi w b) : a=b := by
  classical
  by_contra hab
  obtain ⟨ia,hIa⟩ := ha
  obtain ⟨ib,hIb⟩ := hb
  let A := fun i : Fin n => if w i=a then (1:ℝ) else 0
  let B := fun i : Fin n => if w i=b then (1:ℝ) else 0
  let Nₐ := ∑ i,A i
  let Nᵦ := ∑ i,B i
  let d := fun i => Nᵦ*A i-Nₐ*B i
  have hd : (∑ i,d i)=0 := by
    simp only [d,Finset.sum_sub_distrib,←Finset.mul_sum]
    change Nᵦ*Nₐ-Nₐ*Nᵦ=0
    ring
  have hNᵦ : 0<Nᵦ := by
    have H : B ib≤Nᵦ := Finset.single_le_sum
      (f:=B) (fun i _ => by simp [B]; split_ifs <;> norm_num) (Finset.mem_univ ib)
    exact zero_lt_one.trans_le (by simpa only [B,hIb,if_true] using H)
  have hiNonzero : d ia=Nᵦ := by
    simp only [d,A,B,hIa,if_true,if_neg hab,mul_one,mul_zero,sub_zero]
  have pin (i : Fin n) (h : lo i=w i ∨ w i=hi i) : d i=0 := by
    have ha' : w i≠a := fun he => haFree ⟨i,he,h⟩
    have hb' : w i≠b := fun he => hbFree ⟨i,he,h⟩
    simp [d,A,B,ha',hb']
  have same (i j : Fin n) (h : w i=w j) : d i=d j := by simp [d,A,B,h]
  have hE := sorted_weight_perturbation hw.1 hd pin same
  obtain ⟨ε,hε,hNear⟩ := Metric.mem_nhds_iff.mp hE
  let t := ε/2
  have ht : 0<t := by dsimp [t]; positivity
  have htr : t<ε := by dsimp [t]; linarith only [hε]
  have hPos : t∈Metric.ball (0:ℝ) ε := by simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos ht] using htr
  have hNeg : -t∈Metric.ball (0:ℝ) ε := by simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos ht] using htr
  let p := fun i => w i+t*d i
  let q := fun i => w i+(-t)*d i
  have hSeg : w∈openSegment ℝ p q := by
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    funext i
    change (1/2)*(w i+t*d i)+(1/2)*(w i+(-t)*d i)=w i
    ring
  have hp : p=w := hw.2 (hNear hPos) (hNear hNeg) hSeg
  have e : w ia+t*d ia=w ia := congrFun hp ia
  rw [hiNonzero] at e
  exact (mul_pos ht hNᵦ).ne' (by linarith only [e])


end HlawkaSchatten.Threshold
end

section
open Set
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

abbrev WeightTags (n : ℕ) := Fin n → Option (Fin n × Bool)

def weightAtBound {n : ℕ} (lo hi : Fin n → ℚ) (tag : Fin n × Bool) : ℚ :=
  if tag.2 then hi tag.1 else lo tag.1

def fixedWeight {n : ℕ} (lo hi : Fin n → ℚ) (tags : WeightTags n) (i : Fin n) : ℚ :=
  ((tags i).map (weightAtBound lo hi)).getD 0

def freeWeight {n : ℕ} (tags : WeightTags n) (i : Fin n) : ℚ :=
  if (tags i).isNone then 1 else 0

def completedWeight {n : ℕ} (lo hi : Fin n → ℚ) (mass : ℚ) (tags : WeightTags n) (i : Fin n) : ℚ :=
  fixedWeight lo hi tags i + freeWeight tags i * ((mass - ∑ j,fixedWeight lo hi tags j) / ∑ j,freeWeight tags j)

def rationalSortedWeightBox {n : ℕ} (lo hi : Fin n → ℚ) (mass : ℚ) (w : Fin n → ℚ) : Prop :=
  (∑ i,w i)=mass ∧ (∀ i,lo i≤w i ∧ w i≤hi i) ∧ Antitone w

instance {n : ℕ} (lo hi : Fin n → ℚ) (mass : ℚ) (w : Fin n → ℚ) :
    Decidable (rationalSortedWeightBox lo hi mass w) := by
  unfold rationalSortedWeightBox Antitone
  infer_instance

def WeightTags.Pins {n : ℕ} (lo hi : Fin n → ℚ) (tags : WeightTags n) (w : Fin n → ℚ) : Prop :=
  ∀ i, match tags i with
    | none => True
    | some p => w p.1 = weightAtBound lo hi p

instance {n : ℕ} (lo hi : Fin n → ℚ) (tags : WeightTags n) (w : Fin n → ℚ) :
    Decidable (tags.Pins lo hi w) := by
  unfold WeightTags.Pins
  have (i : Fin n) : Decidable (match tags i with
      | none => True
      | some p => w p.1 = weightAtBound lo hi p) := by cases tags i <;> infer_instance
  infer_instance

theorem extreme_sorted_weight_rational {n : ℕ} {lo hi : Fin n → ℚ} {mass : ℚ}
    {w : Fin n → ℝ}
    (hw : w ∈ (sortedWeightBox (fun i => (lo i:ℝ)) (fun i => (hi i:ℝ)) (mass:ℝ)).extremePoints ℝ) :
    ∃ tags : WeightTags n, (fun i => (completedWeight lo hi mass tags i:ℝ)) = w ∧
      tags.Pins lo hi (completedWeight lo hi mass tags) := by
  classical
  let L (i : Fin n) : ℝ := lo i
  let U (i : Fin n) : ℝ := hi i
  let Free (i : Fin n) := ¬isPinnedWeightValue L U w (w i)
  let z : ℝ := if h : ∃ i,Free i then w (Classical.choose h) else 0
  have encode (i : Fin n) : ∃ tag : Option (Fin n × Bool),
      match tag with
      | none => w i = z
      | some p => w i = (weightAtBound lo hi p:ℝ) ∧ w p.1 = (weightAtBound lo hi p:ℝ) := by
    by_cases h : isPinnedWeightValue L U w (w i)
    · obtain ⟨j,hj,hL | hU⟩ := h
      · refine ⟨some (j,false),?_⟩
        exact ⟨hj.symm.trans hL.symm,hL.symm⟩
      · refine ⟨some (j,true),?_⟩
        exact ⟨hj.symm.trans hU,hU⟩
    · refine ⟨none, ?_⟩
      have hz : ∃ i,Free i := ⟨i,h⟩
      rw [show z=w (Classical.choose hz) by simp only [z,dif_pos hz]]
      exact extreme_sorted_weight_has_at_most_one_free_value hw ⟨i,rfl⟩ ⟨_,rfl⟩ h
        (Classical.choose_spec hz)
  choose tags hTags using encode
  let f := fixedWeight lo hi tags
  let g := freeWeight tags
  have hDec (i : Fin n) : w i = (f i:ℝ) + (g i:ℝ)*z := by
    have h := hTags i
    cases e : tags i with
    | none => simpa [f,g,fixedWeight,freeWeight,e] using h
    | some tag =>
      rw [e] at h
      simpa [f,g,fixedWeight,freeWeight,e] using h.1
  have hMass : (mass:ℝ) = ((∑ i,f i:ℚ):ℝ) + ((∑ i,g i:ℚ):ℝ)*z := by
    have h := hw.1.1
    change (∑ i,w i)=(mass:ℝ) at h
    simp_rw [hDec] at h
    rw [Finset.sum_add_distrib,←Finset.sum_mul] at h
    push_cast
    exact h.symm
  have hComplete (i : Fin n) : (completedWeight lo hi mass tags i:ℝ)=w i := by
    change ((f i + g i*((mass-∑ j,f j)/(∑ j,g j)):ℚ):ℝ)=w i
    rw [hDec i]
    push_cast
    by_cases hn : tags i = none
    · have hgi : g i=1 := by simp [g,freeWeight,hn]
      have hg (j : Fin n) : 0≤g j := by dsimp [g,freeWeight]; split_ifs <;> norm_num
      have hG : (0:ℚ)<∑ j,g j := by
        have hb := Finset.single_le_sum (f:=g) (fun j _ => hg j) (Finset.mem_univ i)
        linarith only [hb,hgi]
      have hG' : (0:ℝ)<∑ j,(g j:ℝ) := by exact_mod_cast hG
      have eq : ((mass:ℝ) - ∑ j,(f j:ℝ)) / (∑ j,(g j:ℝ)) = z := by
        push_cast at hMass
        apply (div_eq_iff hG'.ne').mpr
        linarith only [hMass]
      rw [eq]
    · have hg : g i=0 := by
        cases e : tags i with
        | none => exact (hn e).elim
        | some tag => simp [g,freeWeight,e]
      simp [hg]
  refine ⟨tags,funext hComplete,fun i => ?_⟩
  have h := hTags i
  cases e : tags i with
  | none => exact trivial
  | some tag =>
    rw [e] at h
    change completedWeight lo hi mass tags tag.1 = weightAtBound lo hi tag
    exact_mod_cast (hComplete tag.1).trans h.2

theorem sortedWeightBox_rational_subset_hull {n : ℕ} {lo hi : Fin n → ℚ} {mass : ℚ}
    (vertices : Finset (Fin n → ℚ))
    (complete : ∀ tags : WeightTags n, tags.Pins lo hi (completedWeight lo hi mass tags) →
      rationalSortedWeightBox lo hi mass (completedWeight lo hi mass tags) → completedWeight lo hi mass tags ∈ vertices) :
    sortedWeightBox (fun i => (lo i:ℝ)) (fun i => (hi i:ℝ)) (mass:ℝ) ⊆
      convexHull ℝ ((fun v : Fin n → ℚ => fun i => (v i:ℝ)) '' (vertices : Set (Fin n → ℚ))) := by
  apply sortedWeightBox_subset_hull (vertices.finite_toSet.image _)
  intro w hw
  obtain ⟨tags,ht,hp⟩ := extreme_sorted_weight_rational hw
  refine ⟨completedWeight lo hi mass tags,complete tags hp ⟨?_,?_,?_⟩,ht⟩
  · have h := hw.1.1
    rw [←ht] at h
    change (∑ i, (completedWeight lo hi mass tags i:ℝ))=(mass:ℝ) at h
    exact_mod_cast h
  · intro i
    have h := hw.1.2.1 i
    rw [←ht] at h
    change (lo i:ℝ)≤(completedWeight lo hi mass tags i:ℝ) ∧
      (completedWeight lo hi mass tags i:ℝ)≤(hi i:ℝ) at h
    exact ⟨by exact_mod_cast h.1,by exact_mod_cast h.2⟩
  · intro i j hij
    have h := hw.1.2.2 hij
    rw [←ht] at h
    change (completedWeight lo hi mass tags j:ℝ)≤(completedWeight lo hi mass tags i:ℝ) at h
    exact_mod_cast h

theorem sortedWeightBox_profile_mix {n m : ℕ} {lo hi : Fin n → ℚ} {mass : ℚ}
    (v : Fin m → Fin n → ℚ)
    (complete : ∀ tags : WeightTags n, tags.Pins lo hi (completedWeight lo hi mass tags) →
      rationalSortedWeightBox lo hi mass (completedWeight lo hi mass tags) →
        ∃ i, v i=completedWeight lo hi mass tags)
    {w : Fin n → ℝ}
    (hw : w ∈ sortedWeightBox (fun i => (lo i:ℝ)) (fun i => (hi i:ℝ)) (mass:ℝ)) :
    ∃ μ : Fin m → ℝ, (∀ i,0≤μ i) ∧ (∑ i,μ i)=1 ∧
      ∀ j,w j=∑ i,μ i*(v i j:ℝ) := by
  classical
  let s : Finset (Fin n → ℚ) := Finset.univ.image v
  let castV (j : Fin m) (i : Fin n) : ℝ := v j i
  have hCover : ∀ tags : WeightTags n, tags.Pins lo hi (completedWeight lo hi mass tags) →
      rationalSortedWeightBox lo hi mass (completedWeight lo hi mass tags) → completedWeight lo hi mass tags ∈ s := by
    intro t h₁ h₂
    obtain ⟨j,hj⟩ := complete t h₁ h₂
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hj⟩
  have hImage : (fun a : Fin n → ℚ => fun i => (a i:ℝ)) '' (s:Set (Fin n → ℚ)) = range castV := by
    ext a
    constructor
    · rintro ⟨u,hU,rfl⟩
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hU
      exact ⟨j,rfl⟩
    · rintro ⟨j,rfl⟩
      exact ⟨v j,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩,rfl⟩
  have hHull := sortedWeightBox_rational_subset_hull s hCover hw
  rw [hImage,convexHull_range_eq_exists_affineCombination] at hHull
  obtain ⟨t,ν,hν,hνSum,hνMix⟩ := hHull
  rw [t.affineCombination_eq_linear_combination _ _ hνSum] at hνMix
  let μ (i : Fin m) : ℝ := if i∈t then ν i else 0
  refine ⟨μ,fun i => by dsimp [μ]; split_ifs with hi <;> simp [hν i,hi],?_,?_⟩
  · change ∑ i ∈ Finset.univ, (if i∈t then ν i else 0)=1
    rw [←Finset.sum_subset (Finset.subset_univ t) (fun j _ hj => if_neg hj)]
    simpa using hνSum
  · intro j
    have e : (∑ i ∈ t, ν i*(v i j:ℝ))=w j := by
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun hνMix j
    rw [←e,←Finset.sum_subset (Finset.subset_univ t)
      (fun i _ hi => show μ i*(v i j:ℝ)=0 by simp [μ,hi])]
    exact Finset.sum_congr rfl (fun i hi => by simp [μ,hi])


end HlawkaSchatten.Threshold
end

section
open Set
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def boxBoundValues {n : ℕ} (lo hi : Fin n → ℚ) : Finset ℚ :=
  (Finset.univ.image lo) ∪ (Finset.univ.image hi)

def boxWeightChoices {n : ℕ} (lo hi : Fin n → ℚ) (i : Fin n) : Finset (Option ℚ) :=
  insert none (((boxBoundValues lo hi).filter (fun x => lo i≤x ∧ x≤hi i)).image some)

abbrev OptionsOnFin {n : ℕ} := ∀ i ∈ (Finset.univ : Finset (Fin n)), Option ℚ

def boxWeightPatterns {n : ℕ} (lo hi : Fin n → ℚ) : Finset (@OptionsOnFin n) :=
  Finset.univ.pi (boxWeightChoices lo hi)

def optionWeight {n : ℕ} (mass : ℚ) (t : Fin n → Option ℚ) (i : Fin n) : ℚ :=
  let free (j : Fin n) : ℚ := if (t j).isNone then 1 else 0
  let fixed (j : Fin n) : ℚ := (t j).getD 0
  fixed i + free i * ((mass-∑ j,fixed j)/(∑ j,free j))

def WeightOptionPins {n : ℕ} (lo hi : Fin n → ℚ) (t : Fin n → Option ℚ) (v : Fin n → ℚ) : Prop :=
  ∀ i, match t i with
  | none => True
  | some x => ∃ j, v j=x ∧ (lo j=x ∨ hi j=x)

instance {n : ℕ} (lo hi : Fin n → ℚ) (t : Fin n → Option ℚ) (v : Fin n → ℚ) :
    Decidable (WeightOptionPins lo hi t v) := by
  unfold WeightOptionPins
  have (i : Fin n) : Decidable (match t i with
      | none => True
      | some x => ∃ j, v j=x ∧ (lo j=x ∨ hi j=x)) := by cases t i <;> infer_instance
  infer_instance

theorem boxWeightPatterns_complete {n m : ℕ} {lo hi : Fin n → ℚ} {mass : ℚ}
    (v : Fin m → Fin n → ℚ)
    (complete : ∀ t ∈ boxWeightPatterns lo hi,
      let f := fun i => t i (Finset.mem_univ i)
      let p := optionWeight mass f
      WeightOptionPins lo hi f p → rationalSortedWeightBox lo hi mass p → ∃ j, v j=p) :
    ∀ tags : WeightTags n, tags.Pins lo hi (completedWeight lo hi mass tags) →
      rationalSortedWeightBox lo hi mass (completedWeight lo hi mass tags) →
        ∃ j, v j=completedWeight lo hi mass tags := by
  intro tags hp hBox
  let f (i : Fin n) := (tags i).map (weightAtBound lo hi)
  let t : @OptionsOnFin n := fun i _ => f i
  have hFree (i : Fin n) : (f i).isNone = (tags i).isNone := by
    cases e : tags i <;> simp [f,e]
  have hFixed (i : Fin n) : (f i).getD 0=fixedWeight lo hi tags i := rfl
  have hWeight : optionWeight mass f=completedWeight lo hi mass tags := by
    funext i
    simp only [optionWeight,completedWeight,hFree,hFixed,freeWeight]
  have hAt (i : Fin n) {tag : Fin n × Bool} (e : tags i=some tag) :
      completedWeight lo hi mass tags i = weightAtBound lo hi tag := by
    simp [completedWeight,fixedWeight,freeWeight,e]
  have hMem : t∈boxWeightPatterns lo hi := by
    apply Finset.mem_pi.mpr
    intro i hiMem
    dsimp [t,f]
    cases e : tags i with
    | none => exact Finset.mem_insert_self _ _
    | some tag =>
      have hb := hBox.2.1 i
      rw [hAt i e] at hb
      refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨weightAtBound lo hi tag,?_,rfl⟩)
      refine (Finset.mem_filter (p:=fun y => lo i≤y ∧ y≤hi i)).mpr ⟨?_,hb⟩
      cases h : tag.2
      · simpa only [boxBoundValues,weightAtBound,h,if_false,Bool.false_eq_true] using
          Finset.mem_union_left (Finset.univ.image hi) (Finset.mem_image_of_mem lo (Finset.mem_univ tag.1))
      · simpa only [boxBoundValues,weightAtBound,h,if_true] using
          Finset.mem_union_right (Finset.univ.image lo) (Finset.mem_image_of_mem hi (Finset.mem_univ tag.1))
  have hPins : WeightOptionPins lo hi f (completedWeight lo hi mass tags) := by
    intro i
    have h := hp i
    cases e : tags i with
    | none => simp [f,e]
    | some tag =>
      simp only [e] at h
      change completedWeight lo hi mass tags tag.1=weightAtBound lo hi tag at h
      simp only [f,e,Option.map_some]
      refine ⟨tag.1,h,?_⟩
      cases hh : tag.2 <;> simp [weightAtBound,hh]
  have h := complete t hMem (by simpa only [t,hWeight] using hPins) (by simpa only [t,hWeight] using hBox)
  simpa only [t,hWeight] using h


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 4500000

def reversedZeroWeight {R : Type*} [Ring R] (u : Fin 4 → R) (e : R) : Fin 4 → R :=
  ![(1-e)*u 2,(1-e)*u 1,(1-e)*u 0,e]

def sortedZeroWeight {R : Type*} [Ring R] (u : Fin 4 → R) (e : R) : Fin 4 → R :=
  ![(1-e)*u 0,(1-e)*u 1,(1-e)*u 2,e]

theorem reversedZeroWeight_cast (u : Fin 4 → ℚ) (t : ℚ) (j : Fin 4) :
    ((reversedZeroWeight u t j:ℚ):ℝ)=reversedZeroWeight (fun i => (u i:ℝ)) t j := by
  fin_cases j <;> simp [reversedZeroWeight,Matrix.cons_val_two,Matrix.cons_val_three]

abbrev ExplicitZeroCharts {n : ℕ} (q : ℝ) (P : Fin n → Fin 2 → RayProfile) : Prop :=
  ∀ (main : Fin 3) (x y : ℝ), |x|≤1 → |y|≤1 → ∃ h : ℝ, ∀ i e,
    RayBudget q (fun j => ((P i e).weights j:ℝ)) (fun j => ((P i e).coefficients j:ℝ))
      (rayPoint main x y) h

theorem scalarBudget_swap_zero_two {q A : ℝ} {w : Fin 4 → ℝ}
    (h : ScalarBudget q (![w 2,w 1,w 0,w 3]) A) : ScalarBudget q w A := by
  obtain ⟨a,ha,hSum,charts⟩ := h
  let b : Fin 3 → ℝ := ![a 2,a 1,a 0]
  refine ⟨b,?_ ,?_,?_⟩
  · intro j
    fin_cases j <;> exact ha _
  · rw [Fin.sum_univ_three] at hSum ⊢
    change a 2+a 1+a 0≤A
    linarith only [hSum]
  · intro x
    let y : Fin 3 → ℝ := ![-x 2,x 1,-x 0]
    obtain ⟨s,H⟩ := charts y
    refine ⟨s,?_⟩
    have H0 : signCenters (y 0) (y 1) (y 2) 0=signCenters (x 0) (x 1) (x 2) 2 := by
      change -x 2+x 1-x 0= -x 0+x 1-x 2
      ring
    have H1 : signCenters (y 0) (y 1) (y 2) 1=signCenters (x 0) (x 1) (x 2) 1 := by
      change -x 2-x 1-(-x 0)=x 0-x 1-x 2
      ring
    have H2 : signCenters (y 0) (y 1) (y 2) 2=signCenters (x 0) (x 1) (x 2) 0 := by
      change -(-x 2)+x 1-(-x 0)=x 0+x 1+x 2
      ring
    have H3 : signCenters (y 0) (y 1) (y 2) 3=signCenters (x 0) (x 1) (x 2) 3 := by
      change -(-x 2)-x 1+(-x 0)= -x 0-x 1+x 2
      ring
    rw [Fin.sum_univ_four,Fin.sum_univ_three,H0,H1,H2,H3] at H
    change w 2*moment q _+w 1*moment q _+w 0*moment q _+w 3*moment q _≤
      a 0*moment q (-x 2)+a 1*moment q (x 1)+a 2*moment q (-x 0) at H
    simp only [moment_even] at H
    rw [Fin.sum_univ_four,Fin.sum_univ_three]
    change _≤a 2*moment q (x 0)+a 1*moment q (x 1)+a 0*moment q (x 2)
    linarith only [H]

theorem explicitZero_of_profile_mix {n : ℕ} {q A t E : ℝ} (hq : 0<q) (hE : 0<E)
    (ht : 0≤t) (hTE : t≤E) (V : Fin n → Fin 4 → ℚ) (P : Fin n → Fin 2 → RayProfile)
    (hLeft : ∀ i j, ((P i 0).weights j:ℝ)=reversedZeroWeight (fun k => (V i k:ℝ)) 0 j)
    (hRight : ∀ i j, ((P i 1).weights j:ℝ)=reversedZeroWeight (fun k => (V i k:ℝ)) E j)
    {u : Fin 4 → ℝ} (m : Fin n → ℝ) (hm : ∀ i,0≤m i) (hSum : ∑ i,m i=1)
    (hV : ∀ j,∑ i,m i*(V i j:ℝ)=u j)
    (hNonneg : ∀ i e j,0≤(P i e).coefficients j)
    (hCap : ∀ i e,(∑ j,((P i e).coefficients j:ℝ))≤A)
    (hCharts : ∀ main x y, |x|≤1 → |y|≤1 → ∃ h : ℝ, ∀ i e,
      RayBudget q (fun j => ((P i e).weights j:ℝ)) (fun j => ((P i e).coefficients j:ℝ))
        (rayPoint main x y) h) :
    ScalarBudget q (sortedZeroWeight u t) A := by
  classical
  let e := (Fintype.equivFin (Fin n × Fin 2)).symm
  let θ := t/E
  have hθ : 0≤θ := div_nonneg ht hE.le
  have hθ' : θ≤1 := div_le_one_of_le₀ hTE hE.le
  have hθE : θ*E=t := div_mul_cancel₀ t hE.ne'
  let s : Fin 2 → ℝ := ![1-θ,θ]
  have hS (j : Fin 2) : 0≤s j := by
    fin_cases j
    · exact sub_nonneg.mpr hθ'
    · exact hθ
  let weights (k : Fin n × Fin 2) := m k.1*s k.2
  let profiles (k : Fin _) := P (e k).1 (e k).2
  let μ (k : Fin _) := weights (e k)
  have hMass : (∑ k,μ k)=1 := by
    change (∑ k,weights (e k))=1
    rw [e.sum_comp,Fintype.sum_prod_type]
    simp only [weights,Fin.sum_univ_two]
    have H (i : Fin n) : m i*s 0+m i*s 1=m i := by
      change m i*(1-θ)+m i*θ=m i
      ring
    simpa only [H] using hSum
  have hCover (j : Fin 4) : (∑ k,μ k*((profiles k).weights j:ℝ))=reversedZeroWeight u t j := by
    change (∑ k,weights (e k)*((P (e k).1 (e k).2).weights j:ℝ))=_
    rw [e.sum_comp (fun k => weights k*((P k.1 k.2).weights j:ℝ)),Fintype.sum_prod_type]
    simp only [weights,Fin.sum_univ_two,hLeft,hRight]
    have row (i : Fin n) : m i*s 0*reversedZeroWeight (fun k => (V i k:ℝ)) 0 j+
        m i*s 1*reversedZeroWeight (fun k => (V i k:ℝ)) E j=
          m i*reversedZeroWeight (fun k => (V i k:ℝ)) t j := by
      fin_cases j <;> simp [s,reversedZeroWeight,Matrix.cons_val_two,Matrix.cons_val_three,←hθE] <;> ring
    simp_rw [row]
    have mixed (k : Fin 4) : (∑ i,m i*((1-t)*(V i k:ℝ)))=(1-t)*u k := by
      calc
        _ = ∑ i,(1-t)*(m i*(V i k:ℝ)) := Finset.sum_congr rfl (fun _ _ => by ring)
        _ = _ := by rw [←Finset.mul_sum,hV]
    fin_cases j
    · exact mixed 2
    · exact mixed 1
    · exact mixed 0
    · change (∑ i,m i*t)=t
      rw [←Finset.sum_mul,hSum,one_mul]
  have H := scalarBudget_of_profile_mix hq profiles μ
    (fun k => mul_nonneg (hm (e k).1) (hS (e k).2)) hMass
    (fun k => hNonneg (e k).1 (e k).2) (fun k => hCap (e k).1 (e k).2) (by
      intro main x y hx hy
      obtain ⟨h,hR⟩ := hCharts main x y hx hy
      refine ⟨h,List.forall_iff_forall_mem.mpr ?_⟩
      intro p hp
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
      exact hR (e i).1 (e i).2)
  rw [show (fun j => ∑ k,μ k*((profiles k).weights j:ℝ))=reversedZeroWeight u t from funext hCover] at H
  apply scalarBudget_swap_zero_two
  exact H


end HlawkaSchatten.Threshold
end

section
open Set HlawkaSchatten.Threshold
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

namespace HlawkaExplicitHighZeroBox0

def lower : Fin 4 → ℚ := ![(9/20:ℚ), (0:ℚ), (2/33:ℚ), (0:ℚ)]
def upper : Fin 4 → ℚ := ![(49/99:ℚ), (13/36:ℚ), (1/3:ℚ), (0:ℚ)]
def normalized : Fin 4 → Fin 4 → ℚ := ![![(9/20:ℚ), (11/40:ℚ), (11/40:ℚ), (0:ℚ)], ![(9/20:ℚ), (13/36:ℚ), (17/90:ℚ), (0:ℚ)], ![(49/99:ℚ), (25/99:ℚ), (25/99:ℚ), (0:ℚ)], ![(49/99:ℚ), (13/36:ℚ), (19/132:ℚ), (0:ℚ)]]
def profiles : Fin 4 → Fin 2 → RayProfile := ![![⟨![(11/40:ℚ), (11/40:ℚ), (9/20:ℚ), (0:ℚ)],![(9/20:ℚ), (11/40:ℚ), (11/40:ℚ)]⟩, ⟨![(1089/4000:ℚ), (1089/4000:ℚ), (891/2000:ℚ), (1/100:ℚ)],![(459557793/1048576000:ℚ), (2354357963/8388608000:ℚ), (2357787693/8388608000:ℚ)]⟩], ![⟨![(17/90:ℚ), (13/36:ℚ), (9/20:ℚ), (0:ℚ)],![(9/20:ℚ), (13/36:ℚ), (17/90:ℚ)]⟩, ⟨![(187/1000:ℚ), (143/400:ℚ), (891/2000:ℚ), (1/100:ℚ)],![(919343181/2097152000:ℚ), (306886899/838860800:ℚ), (821183143/4194304000:ℚ)]⟩], ![⟨![(25/99:ℚ), (25/99:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (25/99:ℚ), (25/99:ℚ)]⟩, ⟨![(1/4:ℚ), (1/4:ℚ), (49/100:ℚ), (1/100:ℚ)],![(25310971/52428800:ℚ), (108385573/419430400:ℚ), (108557059/419430400:ℚ)]⟩], ![⟨![(19/132:ℚ), (13/36:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (13/36:ℚ), (19/132:ℚ)]⟩, ⟨![(57/400:ℚ), (143/400:ℚ), (49/100:ℚ), (1/100:ℚ)],![(809971751/1677721600:ℚ), (122776771/335544320:ℚ), (126932997/838860800:ℚ)]⟩]]

private theorem complete : ∀ tags ∈ boxWeightPatterns lower upper,
    let t := fun i => tags i (Finset.mem_univ i)
    let v := optionWeight 1 t
    WeightOptionPins lower upper t v → rationalSortedWeightBox lower upper 1 v →
      ∃ i,normalized i=v := by decide +kernel

private theorem profile_weights (i : Fin 4) (e : Fin 2) (j : Fin 4) :
    (profiles i e).weights j=reversedZeroWeight (normalized i) (if e=0 then 0 else 1/100) j := by
  fin_cases i <;> fin_cases e <;> fin_cases j <;> decide +kernel

theorem budget (charts : ExplicitZeroCharts criticalQ profiles) {u : Fin 4 → ℝ} {e : ℝ}
    (hu : u ∈ sortedWeightBox (fun j => (lower j:ℝ)) (fun j => (upper j:ℝ)) (1:ℚ))
    (h₀ : 0≤e) (h₁ : e≤1/100) : ScalarBudget criticalQ (sortedZeroWeight u e) 1 := by
  obtain ⟨m,hm,hSum,hU⟩ := sortedWeightBox_profile_mix normalized
    (boxWeightPatterns_complete normalized complete) hu
  have hq : 0<criticalQ := (by norm_num : (0:ℝ)<((780239/492276:ℚ):ℝ)).trans_le
    criticalQ_tight_rational_bounds.1
  have nonneg : ∀ i k j,0≤(profiles i k).coefficients j := by decide +kernel
  have cap : ∀ i k,(∑ j,(profiles i k).coefficients j)≤1 := by decide +kernel
  have capR (i : Fin 4) (k : Fin 2) : (∑ j,((profiles i k).coefficients j:ℝ))≤1 := by
    exact_mod_cast cap i k
  apply explicitZero_of_profile_mix hq (E:=1/100) (by norm_num) h₀ h₁ normalized profiles
    (λ i j => ?_) (λ i j => ?_) m hm hSum (fun j => (hU j).symm) nonneg capR charts
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 0 j)
    simpa only [if_pos (show (0:Fin 2)=0 from rfl),ite_true,reversedZeroWeight_cast,Rat.cast_zero] using h
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 1 j)
    simpa only [if_neg (show (1:Fin 2)≠0 by decide),reversedZeroWeight_cast,Rat.cast_div,Rat.cast_ofNat,
      Rat.cast_one] using h


end HlawkaExplicitHighZeroBox0
end

section
open Set HlawkaSchatten.Threshold
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

namespace HlawkaExplicitHighZeroBox10000

def lower : Fin 4 → ℚ := ![(9/20:ℚ), (13/36:ℚ), (2/33:ℚ), (0:ℚ)]
def upper : Fin 4 → ℚ := ![(7309/15840:ℚ), (17/40:ℚ), (247/1980:ℚ), (0:ℚ)]
def normalized : Fin 3 → Fin 4 → ℚ := ![![(1783/3960:ℚ), (17/40:ℚ), (247/1980:ℚ), (0:ℚ)], ![(7309/15840:ℚ), (437/1056:ℚ), (247/1980:ℚ), (0:ℚ)], ![(7309/15840:ℚ), (17/40:ℚ), (1799/15840:ℚ), (0:ℚ)]]
def profiles : Fin 3 → Fin 2 → RayProfile := ![![⟨![(247/1980:ℚ), (17/40:ℚ), (1783/3960:ℚ), (0:ℚ)],![(1783/3960:ℚ), (17/40:ℚ), (247/1980:ℚ)]⟩, ⟨![(247/2000:ℚ), (1683/4000:ℚ), (1783/4000:ℚ), (1/100:ℚ)],![(170345979231779/383328000000000:ℚ), (44187095355767/104544000000000:ℚ), (76444006695613/574992000000000:ℚ)]⟩], ![⟨![(247/1980:ℚ), (437/1056:ℚ), (7309/15840:ℚ), (0:ℚ)],![(7309/15840:ℚ), (437/1056:ℚ), (247/1980:ℚ)]⟩, ⟨![(247/2000:ℚ), (1311/3200:ℚ), (7309/16000:ℚ), (1/100:ℚ)],![(3712212857659777/8177664000000000:ℚ), (6079322645168339/14719795200000000:ℚ), (1224055881902539/9199872000000000:ℚ)]⟩], ![⟨![(1799/15840:ℚ), (17/40:ℚ), (7309/15840:ℚ), (0:ℚ)],![(7309/15840:ℚ), (17/40:ℚ), (1799/15840:ℚ)]⟩, ⟨![(1799/16000:ℚ), (1683/4000:ℚ), (7309/16000:ℚ), (1/100:ℚ)],![(3717428963605781/8177664000000000:ℚ), (708233506412633/1672704000000000:ℚ), (8979841045392119/73598976000000000:ℚ)]⟩]]

private theorem complete : ∀ tags ∈ boxWeightPatterns lower upper,
    let t := fun i => tags i (Finset.mem_univ i)
    let v := optionWeight 1 t
    WeightOptionPins lower upper t v → rationalSortedWeightBox lower upper 1 v →
      ∃ i,normalized i=v := by decide +kernel

private theorem profile_weights (i : Fin 3) (e : Fin 2) (j : Fin 4) :
    (profiles i e).weights j=reversedZeroWeight (normalized i) (if e=0 then 0 else 1/100) j := by
  fin_cases i <;> fin_cases e <;> fin_cases j <;> decide +kernel

theorem budget (charts : ExplicitZeroCharts criticalQ profiles) {u : Fin 4 → ℝ} {e : ℝ}
    (hu : u ∈ sortedWeightBox (fun j => (lower j:ℝ)) (fun j => (upper j:ℝ)) (1:ℚ))
    (h₀ : 0≤e) (h₁ : e≤1/100) : ScalarBudget criticalQ (sortedZeroWeight u e) 1 := by
  obtain ⟨m,hm,hSum,hU⟩ := sortedWeightBox_profile_mix normalized
    (boxWeightPatterns_complete normalized complete) hu
  have hq : 0<criticalQ := (by norm_num : (0:ℝ)<((780239/492276:ℚ):ℝ)).trans_le
    criticalQ_tight_rational_bounds.1
  have nonneg : ∀ i k j,0≤(profiles i k).coefficients j := by decide +kernel
  have cap : ∀ i k,(∑ j,(profiles i k).coefficients j)≤1 := by decide +kernel
  have capR (i : Fin 3) (k : Fin 2) : (∑ j,((profiles i k).coefficients j:ℝ))≤1 := by
    exact_mod_cast cap i k
  apply explicitZero_of_profile_mix hq (E:=1/100) (by norm_num) h₀ h₁ normalized profiles
    (λ i j => ?_) (λ i j => ?_) m hm hSum (fun j => (hU j).symm) nonneg capR charts
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 0 j)
    simpa only [if_pos (show (0:Fin 2)=0 from rfl),ite_true,reversedZeroWeight_cast,Rat.cast_zero] using h
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 1 j)
    simpa only [if_neg (show (1:Fin 2)≠0 by decide),reversedZeroWeight_cast,Rat.cast_div,Rat.cast_ofNat,
      Rat.cast_one] using h


end HlawkaExplicitHighZeroBox10000
end

section
open Set HlawkaSchatten.Threshold
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

namespace HlawkaExplicitHighZeroBox10001

def lower : Fin 4 → ℚ := ![(7309/15840:ℚ), (13/36:ℚ), (2/33:ℚ), (0:ℚ)]
def upper : Fin 4 → ℚ := ![(3743/7920:ℚ), (17/40:ℚ), (247/1980:ℚ), (0:ℚ)]
def normalized : Fin 4 → Fin 4 → ℚ := ![![(7309/15840:ℚ), (437/1056:ℚ), (247/1980:ℚ), (0:ℚ)], ![(7309/15840:ℚ), (17/40:ℚ), (1799/15840:ℚ), (0:ℚ)], ![(3743/7920:ℚ), (1063/2640:ℚ), (247/1980:ℚ), (0:ℚ)], ![(3743/7920:ℚ), (17/40:ℚ), (811/7920:ℚ), (0:ℚ)]]
def profiles : Fin 4 → Fin 2 → RayProfile := ![![⟨![(247/1980:ℚ), (437/1056:ℚ), (7309/15840:ℚ), (0:ℚ)],![(7309/15840:ℚ), (437/1056:ℚ), (247/1980:ℚ)]⟩, ⟨![(247/2000:ℚ), (1311/3200:ℚ), (7309/16000:ℚ), (1/100:ℚ)],![(3712212857659777/8177664000000000:ℚ), (6079322645168339/14719795200000000:ℚ), (1224055881902539/9199872000000000:ℚ)]⟩], ![⟨![(1799/15840:ℚ), (17/40:ℚ), (7309/15840:ℚ), (0:ℚ)],![(7309/15840:ℚ), (17/40:ℚ), (1799/15840:ℚ)]⟩, ⟨![(1799/16000:ℚ), (1683/4000:ℚ), (7309/16000:ℚ), (1/100:ℚ)],![(3717428963605781/8177664000000000:ℚ), (708233506412633/1672704000000000:ℚ), (8979841045392119/73598976000000000:ℚ)]⟩], ![⟨![(247/1980:ℚ), (1063/2640:ℚ), (3743/7920:ℚ), (0:ℚ)],![(3743/7920:ℚ), (1063/2640:ℚ), (247/1980:ℚ)]⟩, ⟨![(247/2000:ℚ), (3189/8000:ℚ), (3743/8000:ℚ), (1/100:ℚ)],![(1421284084966109/3066624000000000:ℚ), (3710428157283341/9199872000000000:ℚ), (306397896954583/2299968000000000:ℚ)]⟩], ![⟨![(811/7920:ℚ), (17/40:ℚ), (3743/7920:ℚ), (0:ℚ)],![(3743/7920:ℚ), (17/40:ℚ), (811/7920:ℚ)]⟩, ⟨![(811/8000:ℚ), (1683/4000:ℚ), (3743/8000:ℚ), (1/100:ℚ)],![(1425152420296391/3066624000000000:ℚ), (177388948999403/418176000000000:ℚ), (1021857861123961/9199872000000000:ℚ)]⟩]]

private theorem complete : ∀ tags ∈ boxWeightPatterns lower upper,
    let t := fun i => tags i (Finset.mem_univ i)
    let v := optionWeight 1 t
    WeightOptionPins lower upper t v → rationalSortedWeightBox lower upper 1 v →
      ∃ i,normalized i=v := by decide +kernel

private theorem profile_weights (i : Fin 4) (e : Fin 2) (j : Fin 4) :
    (profiles i e).weights j=reversedZeroWeight (normalized i) (if e=0 then 0 else 1/100) j := by
  fin_cases i <;> fin_cases e <;> fin_cases j <;> decide +kernel

theorem budget (charts : ExplicitZeroCharts criticalQ profiles) {u : Fin 4 → ℝ} {e : ℝ}
    (hu : u ∈ sortedWeightBox (fun j => (lower j:ℝ)) (fun j => (upper j:ℝ)) (1:ℚ))
    (h₀ : 0≤e) (h₁ : e≤1/100) : ScalarBudget criticalQ (sortedZeroWeight u e) 1 := by
  obtain ⟨m,hm,hSum,hU⟩ := sortedWeightBox_profile_mix normalized
    (boxWeightPatterns_complete normalized complete) hu
  have hq : 0<criticalQ := (by norm_num : (0:ℝ)<((780239/492276:ℚ):ℝ)).trans_le
    criticalQ_tight_rational_bounds.1
  have nonneg : ∀ i k j,0≤(profiles i k).coefficients j := by decide +kernel
  have cap : ∀ i k,(∑ j,(profiles i k).coefficients j)≤1 := by decide +kernel
  have capR (i : Fin 4) (k : Fin 2) : (∑ j,((profiles i k).coefficients j:ℝ))≤1 := by
    exact_mod_cast cap i k
  apply explicitZero_of_profile_mix hq (E:=1/100) (by norm_num) h₀ h₁ normalized profiles
    (λ i j => ?_) (λ i j => ?_) m hm hSum (fun j => (hU j).symm) nonneg capR charts
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 0 j)
    simpa only [if_pos (show (0:Fin 2)=0 from rfl),ite_true,reversedZeroWeight_cast,Rat.cast_zero] using h
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 1 j)
    simpa only [if_neg (show (1:Fin 2)≠0 by decide),reversedZeroWeight_cast,Rat.cast_div,Rat.cast_ofNat,
      Rat.cast_one] using h


end HlawkaExplicitHighZeroBox10001
end

section
open Set HlawkaSchatten.Threshold
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

namespace HlawkaExplicitHighZeroBox100100

def lower : Fin 4 → ℚ := ![(3743/7920:ℚ), (13/36:ℚ), (2/33:ℚ), (0:ℚ)]
def upper : Fin 4 → ℚ := ![(7663/15840:ℚ), (1063/2640:ℚ), (247/1980:ℚ), (0:ℚ)]
def normalized : Fin 3 → Fin 4 → ℚ := ![![(3743/7920:ℚ), (1063/2640:ℚ), (247/1980:ℚ), (0:ℚ)], ![(7663/15840:ℚ), (689/1760:ℚ), (247/1980:ℚ), (0:ℚ)], ![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ), (0:ℚ)]]
def profiles : Fin 3 → Fin 2 → RayProfile := ![![⟨![(247/1980:ℚ), (1063/2640:ℚ), (3743/7920:ℚ), (0:ℚ)],![(3743/7920:ℚ), (1063/2640:ℚ), (247/1980:ℚ)]⟩, ⟨![(247/2000:ℚ), (3189/8000:ℚ), (3743/8000:ℚ), (1/100:ℚ)],![(3889314563/8388608000:ℚ), (423253603/1048576000:ℚ), (1113264613/8388608000:ℚ)]⟩], ![⟨![(247/1980:ℚ), (689/1760:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (689/1760:ℚ), (247/1980:ℚ)]⟩, ⟨![(247/2000:ℚ), (6201/16000:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3963626419/8388608000:ℚ), (3311335473/8388608000:ℚ), (278411527/2097152000:ℚ)]⟩], ![⟨![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)]⟩, ⟨![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(497218793/1048576000:ℚ), (211823579/524288000:ℚ), (127710049/1048576000:ℚ)]⟩]]

private theorem complete : ∀ tags ∈ boxWeightPatterns lower upper,
    let t := fun i => tags i (Finset.mem_univ i)
    let v := optionWeight 1 t
    WeightOptionPins lower upper t v → rationalSortedWeightBox lower upper 1 v →
      ∃ i,normalized i=v := by decide +kernel

private theorem profile_weights (i : Fin 3) (e : Fin 2) (j : Fin 4) :
    (profiles i e).weights j=reversedZeroWeight (normalized i) (if e=0 then 0 else 1/100) j := by
  fin_cases i <;> fin_cases e <;> fin_cases j <;> decide +kernel

theorem budget (charts : ExplicitZeroCharts criticalQ profiles) {u : Fin 4 → ℝ} {e : ℝ}
    (hu : u ∈ sortedWeightBox (fun j => (lower j:ℝ)) (fun j => (upper j:ℝ)) (1:ℚ))
    (h₀ : 0≤e) (h₁ : e≤1/100) : ScalarBudget criticalQ (sortedZeroWeight u e) 1 := by
  obtain ⟨m,hm,hSum,hU⟩ := sortedWeightBox_profile_mix normalized
    (boxWeightPatterns_complete normalized complete) hu
  have hq : 0<criticalQ := (by norm_num : (0:ℝ)<((780239/492276:ℚ):ℝ)).trans_le
    criticalQ_tight_rational_bounds.1
  have nonneg : ∀ i k j,0≤(profiles i k).coefficients j := by decide +kernel
  have cap : ∀ i k,(∑ j,(profiles i k).coefficients j)≤1 := by decide +kernel
  have capR (i : Fin 3) (k : Fin 2) : (∑ j,((profiles i k).coefficients j:ℝ))≤1 := by
    exact_mod_cast cap i k
  apply explicitZero_of_profile_mix hq (E:=1/100) (by norm_num) h₀ h₁ normalized profiles
    (λ i j => ?_) (λ i j => ?_) m hm hSum (fun j => (hU j).symm) nonneg capR charts
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 0 j)
    simpa only [if_pos (show (0:Fin 2)=0 from rfl),ite_true,reversedZeroWeight_cast,Rat.cast_zero] using h
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 1 j)
    simpa only [if_neg (show (1:Fin 2)≠0 by decide),reversedZeroWeight_cast,Rat.cast_div,Rat.cast_ofNat,
      Rat.cast_one] using h


end HlawkaExplicitHighZeroBox100100
end

section
open Set HlawkaSchatten.Threshold
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

namespace HlawkaExplicitHighZeroBox10010100

def lower : Fin 4 → ℚ := ![(7663/15840:ℚ), (13/36:ℚ), (2/33:ℚ), (0:ℚ)]
def upper : Fin 4 → ℚ := ![(15503/31680:ℚ), (689/1760:ℚ), (247/1980:ℚ), (0:ℚ)]
def normalized : Fin 3 → Fin 4 → ℚ := ![![(7663/15840:ℚ), (689/1760:ℚ), (247/1980:ℚ), (0:ℚ)], ![(15503/31680:ℚ), (815/2112:ℚ), (247/1980:ℚ), (0:ℚ)], ![(15503/31680:ℚ), (689/1760:ℚ), (755/6336:ℚ), (0:ℚ)]]
def profiles : Fin 3 → Fin 2 → RayProfile := ![![⟨![(247/1980:ℚ), (689/1760:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (689/1760:ℚ), (247/1980:ℚ)]⟩, ⟨![(247/2000:ℚ), (6201/16000:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(994561061/2097152000:ℚ), (3297550333/8388608000:ℚ), (1112813423/8388608000:ℚ)]⟩], ![⟨![(247/1980:ℚ), (815/2112:ℚ), (15503/31680:ℚ), (0:ℚ)],![(15503/31680:ℚ), (815/2112:ℚ), (247/1980:ℚ)]⟩, ⟨![(247/2000:ℚ), (489/1280:ℚ), (15503/32000:ℚ), (1/100:ℚ)],![(2011959821/4194304000:ℚ), (325176767/838860800:ℚ), (69557543/524288000:ℚ)]⟩], ![⟨![(755/6336:ℚ), (689/1760:ℚ), (15503/31680:ℚ), (0:ℚ)],![(15503/31680:ℚ), (689/1760:ℚ), (755/6336:ℚ)]⟩, ⟨![(151/1280:ℚ), (6201/16000:ℚ), (15503/32000:ℚ), (1/100:ℚ)],![(4019062717/8388608000:ℚ), (1651157849/4194304000:ℚ), (213445917/1677721600:ℚ)]⟩]]

private theorem complete : ∀ tags ∈ boxWeightPatterns lower upper,
    let t := fun i => tags i (Finset.mem_univ i)
    let v := optionWeight 1 t
    WeightOptionPins lower upper t v → rationalSortedWeightBox lower upper 1 v →
      ∃ i,normalized i=v := by decide +kernel

private theorem profile_weights (i : Fin 3) (e : Fin 2) (j : Fin 4) :
    (profiles i e).weights j=reversedZeroWeight (normalized i) (if e=0 then 0 else 1/100) j := by
  fin_cases i <;> fin_cases e <;> fin_cases j <;> decide +kernel

theorem budget (charts : ExplicitZeroCharts criticalQ profiles) {u : Fin 4 → ℝ} {e : ℝ}
    (hu : u ∈ sortedWeightBox (fun j => (lower j:ℝ)) (fun j => (upper j:ℝ)) (1:ℚ))
    (h₀ : 0≤e) (h₁ : e≤1/100) : ScalarBudget criticalQ (sortedZeroWeight u e) 1 := by
  obtain ⟨m,hm,hSum,hU⟩ := sortedWeightBox_profile_mix normalized
    (boxWeightPatterns_complete normalized complete) hu
  have hq : 0<criticalQ := (by norm_num : (0:ℝ)<((780239/492276:ℚ):ℝ)).trans_le
    criticalQ_tight_rational_bounds.1
  have nonneg : ∀ i k j,0≤(profiles i k).coefficients j := by decide +kernel
  have cap : ∀ i k,(∑ j,(profiles i k).coefficients j)≤1 := by decide +kernel
  have capR (i : Fin 3) (k : Fin 2) : (∑ j,((profiles i k).coefficients j:ℝ))≤1 := by
    exact_mod_cast cap i k
  apply explicitZero_of_profile_mix hq (E:=1/100) (by norm_num) h₀ h₁ normalized profiles
    (λ i j => ?_) (λ i j => ?_) m hm hSum (fun j => (hU j).symm) nonneg capR charts
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 0 j)
    simpa only [if_pos (show (0:Fin 2)=0 from rfl),ite_true,reversedZeroWeight_cast,Rat.cast_zero] using h
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 1 j)
    simpa only [if_neg (show (1:Fin 2)≠0 by decide),reversedZeroWeight_cast,Rat.cast_div,Rat.cast_ofNat,
      Rat.cast_one] using h


end HlawkaExplicitHighZeroBox10010100
end

section
open Set HlawkaSchatten.Threshold
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

namespace HlawkaExplicitHighZeroBox10010101

def lower : Fin 4 → ℚ := ![(15503/31680:ℚ), (13/36:ℚ), (2/33:ℚ), (0:ℚ)]
def upper : Fin 4 → ℚ := ![(49/99:ℚ), (689/1760:ℚ), (247/1980:ℚ), (0:ℚ)]
def normalized : Fin 4 → Fin 4 → ℚ := ![![(15503/31680:ℚ), (815/2112:ℚ), (247/1980:ℚ), (0:ℚ)], ![(15503/31680:ℚ), (689/1760:ℚ), (755/6336:ℚ), (0:ℚ)], ![(49/99:ℚ), (251/660:ℚ), (247/1980:ℚ), (0:ℚ)], ![(49/99:ℚ), (689/1760:ℚ), (1799/15840:ℚ), (0:ℚ)]]
def profiles : Fin 4 → Fin 2 → RayProfile := ![![⟨![(247/1980:ℚ), (815/2112:ℚ), (15503/31680:ℚ), (0:ℚ)],![(15503/31680:ℚ), (815/2112:ℚ), (247/1980:ℚ)]⟩, ⟨![(247/2000:ℚ), (489/1280:ℚ), (15503/32000:ℚ), (1/100:ℚ)],![(1004265883/2097152000:ℚ), (65168559/167772160:ℚ), (556558259/4194304000:ℚ)]⟩], ![⟨![(755/6336:ℚ), (689/1760:ℚ), (15503/31680:ℚ), (0:ℚ)],![(15503/31680:ℚ), (689/1760:ℚ), (755/6336:ℚ)]⟩, ⟨![(151/1280:ℚ), (6201/16000:ℚ), (15503/32000:ℚ), (1/100:ℚ)],![(4020147477/8388608000:ℚ), (3302310163/8388608000:ℚ), (26653759/209715200:ℚ)]⟩], ![⟨![(247/1980:ℚ), (251/660:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (251/660:ℚ), (247/1980:ℚ)]⟩, ⟨![(247/2000:ℚ), (753/2000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(162332131/335544320:ℚ), (1608666071/4194304000:ℚ), (1112972583/8388608000:ℚ)]⟩], ![⟨![(1799/15840:ℚ), (689/1760:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (689/1760:ℚ), (1799/15840:ℚ)]⟩, ⟨![(1799/16000:ℚ), (6201/16000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(16253955/33554432:ℚ), (1652401109/4194304000:ℚ), (127539629/1048576000:ℚ)]⟩]]

private theorem complete : ∀ tags ∈ boxWeightPatterns lower upper,
    let t := fun i => tags i (Finset.mem_univ i)
    let v := optionWeight 1 t
    WeightOptionPins lower upper t v → rationalSortedWeightBox lower upper 1 v →
      ∃ i,normalized i=v := by decide +kernel

private theorem profile_weights (i : Fin 4) (e : Fin 2) (j : Fin 4) :
    (profiles i e).weights j=reversedZeroWeight (normalized i) (if e=0 then 0 else 1/100) j := by
  fin_cases i <;> fin_cases e <;> fin_cases j <;> decide +kernel

theorem budget (charts : ExplicitZeroCharts criticalQ profiles) {u : Fin 4 → ℝ} {e : ℝ}
    (hu : u ∈ sortedWeightBox (fun j => (lower j:ℝ)) (fun j => (upper j:ℝ)) (1:ℚ))
    (h₀ : 0≤e) (h₁ : e≤1/100) : ScalarBudget criticalQ (sortedZeroWeight u e) 1 := by
  obtain ⟨m,hm,hSum,hU⟩ := sortedWeightBox_profile_mix normalized
    (boxWeightPatterns_complete normalized complete) hu
  have hq : 0<criticalQ := (by norm_num : (0:ℝ)<((780239/492276:ℚ):ℝ)).trans_le
    criticalQ_tight_rational_bounds.1
  have nonneg : ∀ i k j,0≤(profiles i k).coefficients j := by decide +kernel
  have cap : ∀ i k,(∑ j,(profiles i k).coefficients j)≤1 := by decide +kernel
  have capR (i : Fin 4) (k : Fin 2) : (∑ j,((profiles i k).coefficients j:ℝ))≤1 := by
    exact_mod_cast cap i k
  apply explicitZero_of_profile_mix hq (E:=1/100) (by norm_num) h₀ h₁ normalized profiles
    (λ i j => ?_) (λ i j => ?_) m hm hSum (fun j => (hU j).symm) nonneg capR charts
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 0 j)
    simpa only [if_pos (show (0:Fin 2)=0 from rfl),ite_true,reversedZeroWeight_cast,Rat.cast_zero] using h
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 1 j)
    simpa only [if_neg (show (1:Fin 2)≠0 by decide),reversedZeroWeight_cast,Rat.cast_div,Rat.cast_ofNat,
      Rat.cast_one] using h


end HlawkaExplicitHighZeroBox10010101
end

section
open Set HlawkaSchatten.Threshold
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

namespace HlawkaExplicitHighZeroBox1001011

def lower : Fin 4 → ℚ := ![(7663/15840:ℚ), (689/1760:ℚ), (2/33:ℚ), (0:ℚ)]
def upper : Fin 4 → ℚ := ![(49/99:ℚ), (1063/2640:ℚ), (247/1980:ℚ), (0:ℚ)]
def normalized : Fin 4 → Fin 4 → ℚ := ![![(7663/15840:ℚ), (689/1760:ℚ), (247/1980:ℚ), (0:ℚ)], ![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ), (0:ℚ)], ![(49/99:ℚ), (689/1760:ℚ), (1799/15840:ℚ), (0:ℚ)], ![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ), (0:ℚ)]]
def profiles : Fin 4 → Fin 2 → RayProfile := ![![⟨![(247/1980:ℚ), (689/1760:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (689/1760:ℚ), (247/1980:ℚ)]⟩, ⟨![(247/2000:ℚ), (6201/16000:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3964436539/8388608000:ℚ), (1655235399/4194304000:ℚ), (1113700663/8388608000:ℚ)]⟩], ![⟨![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)]⟩, ⟨![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3973901749/8388608000:ℚ), (3393788019/8388608000:ℚ), (127614779/1048576000:ℚ)]⟩], ![⟨![(1799/15840:ℚ), (689/1760:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (689/1760:ℚ), (1799/15840:ℚ)]⟩, ⟨![(1799/16000:ℚ), (6201/16000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(101588833/209715200:ℚ), (826028517/2097152000:ℚ), (255235153/2097152000:ℚ)]⟩], ![⟨![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)]⟩, ⟨![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(81284857/167772160:ℚ), (53064041/131072000:ℚ), (464133263/4194304000:ℚ)]⟩]]

private theorem complete : ∀ tags ∈ boxWeightPatterns lower upper,
    let t := fun i => tags i (Finset.mem_univ i)
    let v := optionWeight 1 t
    WeightOptionPins lower upper t v → rationalSortedWeightBox lower upper 1 v →
      ∃ i,normalized i=v := by decide +kernel

private theorem profile_weights (i : Fin 4) (e : Fin 2) (j : Fin 4) :
    (profiles i e).weights j=reversedZeroWeight (normalized i) (if e=0 then 0 else 1/100) j := by
  fin_cases i <;> fin_cases e <;> fin_cases j <;> decide +kernel

theorem budget (charts : ExplicitZeroCharts criticalQ profiles) {u : Fin 4 → ℝ} {e : ℝ}
    (hu : u ∈ sortedWeightBox (fun j => (lower j:ℝ)) (fun j => (upper j:ℝ)) (1:ℚ))
    (h₀ : 0≤e) (h₁ : e≤1/100) : ScalarBudget criticalQ (sortedZeroWeight u e) 1 := by
  obtain ⟨m,hm,hSum,hU⟩ := sortedWeightBox_profile_mix normalized
    (boxWeightPatterns_complete normalized complete) hu
  have hq : 0<criticalQ := (by norm_num : (0:ℝ)<((780239/492276:ℚ):ℝ)).trans_le
    criticalQ_tight_rational_bounds.1
  have nonneg : ∀ i k j,0≤(profiles i k).coefficients j := by decide +kernel
  have cap : ∀ i k,(∑ j,(profiles i k).coefficients j)≤1 := by decide +kernel
  have capR (i : Fin 4) (k : Fin 2) : (∑ j,((profiles i k).coefficients j:ℝ))≤1 := by
    exact_mod_cast cap i k
  apply explicitZero_of_profile_mix hq (E:=1/100) (by norm_num) h₀ h₁ normalized profiles
    (λ i j => ?_) (λ i j => ?_) m hm hSum (fun j => (hU j).symm) nonneg capR charts
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 0 j)
    simpa only [if_pos (show (0:Fin 2)=0 from rfl),ite_true,reversedZeroWeight_cast,Rat.cast_zero] using h
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 1 j)
    simpa only [if_neg (show (1:Fin 2)≠0 by decide),reversedZeroWeight_cast,Rat.cast_div,Rat.cast_ofNat,
      Rat.cast_one] using h


end HlawkaExplicitHighZeroBox1001011
end

section
open Set HlawkaSchatten.Threshold
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

namespace HlawkaExplicitHighZeroBox1001100

def lower : Fin 4 → ℚ := ![(3743/7920:ℚ), (1063/2640:ℚ), (2/33:ℚ), (0:ℚ)]
def upper : Fin 4 → ℚ := ![(7663/15840:ℚ), (17/40:ℚ), (811/7920:ℚ), (0:ℚ)]
def normalized : Fin 3 → Fin 4 → ℚ := ![![(3743/7920:ℚ), (17/40:ℚ), (811/7920:ℚ), (0:ℚ)], ![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ), (0:ℚ)], ![(7663/15840:ℚ), (17/40:ℚ), (289/3168:ℚ), (0:ℚ)]]
def profiles : Fin 3 → Fin 2 → RayProfile := ![![⟨![(811/7920:ℚ), (17/40:ℚ), (3743/7920:ℚ), (0:ℚ)],![(3743/7920:ℚ), (17/40:ℚ), (811/7920:ℚ)]⟩, ⟨![(811/8000:ℚ), (1683/4000:ℚ), (3743/8000:ℚ), (1/100:ℚ)],![(971846817/2097152000:ℚ), (3571556151/8388608000:ℚ), (929664581/8388608000:ℚ)]⟩], ![⟨![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)]⟩, ⟨![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(995046561/2097152000:ℚ), (347875717/838860800:ℚ), (464832293/4194304000:ℚ)]⟩], ![⟨![(289/3168:ℚ), (17/40:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (17/40:ℚ), (289/3168:ℚ)]⟩, ⟨![(289/3200:ℚ), (1683/4000:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(995046561/2097152000:ℚ), (1785778073/4194304000:ℚ), (83686561/838860800:ℚ)]⟩]]

private theorem complete : ∀ tags ∈ boxWeightPatterns lower upper,
    let t := fun i => tags i (Finset.mem_univ i)
    let v := optionWeight 1 t
    WeightOptionPins lower upper t v → rationalSortedWeightBox lower upper 1 v →
      ∃ i,normalized i=v := by decide +kernel

private theorem profile_weights (i : Fin 3) (e : Fin 2) (j : Fin 4) :
    (profiles i e).weights j=reversedZeroWeight (normalized i) (if e=0 then 0 else 1/100) j := by
  fin_cases i <;> fin_cases e <;> fin_cases j <;> decide +kernel

theorem budget (charts : ExplicitZeroCharts criticalQ profiles) {u : Fin 4 → ℝ} {e : ℝ}
    (hu : u ∈ sortedWeightBox (fun j => (lower j:ℝ)) (fun j => (upper j:ℝ)) (1:ℚ))
    (h₀ : 0≤e) (h₁ : e≤1/100) : ScalarBudget criticalQ (sortedZeroWeight u e) 1 := by
  obtain ⟨m,hm,hSum,hU⟩ := sortedWeightBox_profile_mix normalized
    (boxWeightPatterns_complete normalized complete) hu
  have hq : 0<criticalQ := (by norm_num : (0:ℝ)<((780239/492276:ℚ):ℝ)).trans_le
    criticalQ_tight_rational_bounds.1
  have nonneg : ∀ i k j,0≤(profiles i k).coefficients j := by decide +kernel
  have cap : ∀ i k,(∑ j,(profiles i k).coefficients j)≤1 := by decide +kernel
  have capR (i : Fin 3) (k : Fin 2) : (∑ j,((profiles i k).coefficients j:ℝ))≤1 := by
    exact_mod_cast cap i k
  apply explicitZero_of_profile_mix hq (E:=1/100) (by norm_num) h₀ h₁ normalized profiles
    (λ i j => ?_) (λ i j => ?_) m hm hSum (fun j => (hU j).symm) nonneg capR charts
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 0 j)
    simpa only [if_pos (show (0:Fin 2)=0 from rfl),ite_true,reversedZeroWeight_cast,Rat.cast_zero] using h
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 1 j)
    simpa only [if_neg (show (1:Fin 2)≠0 by decide),reversedZeroWeight_cast,Rat.cast_div,Rat.cast_ofNat,
      Rat.cast_one] using h


end HlawkaExplicitHighZeroBox1001100
end

section
open Set HlawkaSchatten.Threshold
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

namespace HlawkaExplicitHighZeroBox10011010

def lower : Fin 4 → ℚ := ![(7663/15840:ℚ), (1063/2640:ℚ), (2/33:ℚ), (0:ℚ)]
def upper : Fin 4 → ℚ := ![(49/99:ℚ), (437/1056:ℚ), (811/7920:ℚ), (0:ℚ)]
def normalized : Fin 3 → Fin 4 → ℚ := ![![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ), (0:ℚ)], ![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ), (0:ℚ)], ![(49/99:ℚ), (437/1056:ℚ), (289/3168:ℚ), (0:ℚ)]]
def profiles : Fin 3 → Fin 2 → RayProfile := ![![⟨![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)]⟩, ⟨![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3967933759/8388608000:ℚ), (349043471/838860800:ℚ), (930239531/8388608000:ℚ)]⟩], ![⟨![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)]⟩, ⟨![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(203036637/419430400:ℚ), (3397635729/8388608000:ℚ), (930239531/8388608000:ℚ)]⟩], ![⟨![(289/3168:ℚ), (437/1056:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (437/1056:ℚ), (289/3168:ℚ)]⟩, ⟨![(289/3200:ℚ), (1311/3200:ℚ), (49/100:ℚ), (1/100:ℚ)],![(812058643/1677721600:ℚ), (349076939/838860800:ℚ), (167509079/1677721600:ℚ)]⟩]]

private theorem complete : ∀ tags ∈ boxWeightPatterns lower upper,
    let t := fun i => tags i (Finset.mem_univ i)
    let v := optionWeight 1 t
    WeightOptionPins lower upper t v → rationalSortedWeightBox lower upper 1 v →
      ∃ i,normalized i=v := by decide +kernel

private theorem profile_weights (i : Fin 3) (e : Fin 2) (j : Fin 4) :
    (profiles i e).weights j=reversedZeroWeight (normalized i) (if e=0 then 0 else 1/100) j := by
  fin_cases i <;> fin_cases e <;> fin_cases j <;> decide +kernel

theorem budget (charts : ExplicitZeroCharts criticalQ profiles) {u : Fin 4 → ℝ} {e : ℝ}
    (hu : u ∈ sortedWeightBox (fun j => (lower j:ℝ)) (fun j => (upper j:ℝ)) (1:ℚ))
    (h₀ : 0≤e) (h₁ : e≤1/100) : ScalarBudget criticalQ (sortedZeroWeight u e) 1 := by
  obtain ⟨m,hm,hSum,hU⟩ := sortedWeightBox_profile_mix normalized
    (boxWeightPatterns_complete normalized complete) hu
  have hq : 0<criticalQ := (by norm_num : (0:ℝ)<((780239/492276:ℚ):ℝ)).trans_le
    criticalQ_tight_rational_bounds.1
  have nonneg : ∀ i k j,0≤(profiles i k).coefficients j := by decide +kernel
  have cap : ∀ i k,(∑ j,(profiles i k).coefficients j)≤1 := by decide +kernel
  have capR (i : Fin 3) (k : Fin 2) : (∑ j,((profiles i k).coefficients j:ℝ))≤1 := by
    exact_mod_cast cap i k
  apply explicitZero_of_profile_mix hq (E:=1/100) (by norm_num) h₀ h₁ normalized profiles
    (λ i j => ?_) (λ i j => ?_) m hm hSum (fun j => (hU j).symm) nonneg capR charts
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 0 j)
    simpa only [if_pos (show (0:Fin 2)=0 from rfl),ite_true,reversedZeroWeight_cast,Rat.cast_zero] using h
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 1 j)
    simpa only [if_neg (show (1:Fin 2)≠0 by decide),reversedZeroWeight_cast,Rat.cast_div,Rat.cast_ofNat,
      Rat.cast_one] using h


end HlawkaExplicitHighZeroBox10011010
end

section
open Set HlawkaSchatten.Threshold
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

namespace HlawkaExplicitHighZeroBox10011011

def lower : Fin 4 → ℚ := ![(7663/15840:ℚ), (437/1056:ℚ), (2/33:ℚ), (0:ℚ)]
def upper : Fin 4 → ℚ := ![(49/99:ℚ), (17/40:ℚ), (811/7920:ℚ), (0:ℚ)]
def normalized : Fin 4 → Fin 4 → ℚ := ![![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ), (0:ℚ)], ![(7663/15840:ℚ), (17/40:ℚ), (289/3168:ℚ), (0:ℚ)], ![(49/99:ℚ), (437/1056:ℚ), (289/3168:ℚ), (0:ℚ)], ![(49/99:ℚ), (17/40:ℚ), (317/3960:ℚ), (0:ℚ)]]
def profiles : Fin 4 → Fin 2 → RayProfile := ![![⟨![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)]⟩, ⟨![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3972640069/8388608000:ℚ), (697009273/1677721600:ℚ), (465460783/4194304000:ℚ)]⟩], ![⟨![(289/3168:ℚ), (17/40:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (17/40:ℚ), (289/3168:ℚ)]⟩, ⟨![(289/3200:ℚ), (1683/4000:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(496492903/1048576000:ℚ), (1789220273/4194304000:ℚ), (83822423/838860800:ℚ)]⟩], ![⟨![(289/3168:ℚ), (437/1056:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (437/1056:ℚ), (289/3168:ℚ)]⟩, ⟨![(289/3200:ℚ), (1311/3200:ℚ), (49/100:ℚ), (1/100:ℚ)],![(812941409/1677721600:ℚ), (8714179/20971520:ℚ), (167645871/1677721600:ℚ)]⟩], ![⟨![(317/3960:ℚ), (17/40:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (17/40:ℚ), (317/3960:ℚ)]⟩, ⟨![(317/4000:ℚ), (1683/4000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(25398609/52428800:ℚ), (894816149/2097152000:ℚ), (186391491/2097152000:ℚ)]⟩]]

private theorem complete : ∀ tags ∈ boxWeightPatterns lower upper,
    let t := fun i => tags i (Finset.mem_univ i)
    let v := optionWeight 1 t
    WeightOptionPins lower upper t v → rationalSortedWeightBox lower upper 1 v →
      ∃ i,normalized i=v := by decide +kernel

private theorem profile_weights (i : Fin 4) (e : Fin 2) (j : Fin 4) :
    (profiles i e).weights j=reversedZeroWeight (normalized i) (if e=0 then 0 else 1/100) j := by
  fin_cases i <;> fin_cases e <;> fin_cases j <;> decide +kernel

theorem budget (charts : ExplicitZeroCharts criticalQ profiles) {u : Fin 4 → ℝ} {e : ℝ}
    (hu : u ∈ sortedWeightBox (fun j => (lower j:ℝ)) (fun j => (upper j:ℝ)) (1:ℚ))
    (h₀ : 0≤e) (h₁ : e≤1/100) : ScalarBudget criticalQ (sortedZeroWeight u e) 1 := by
  obtain ⟨m,hm,hSum,hU⟩ := sortedWeightBox_profile_mix normalized
    (boxWeightPatterns_complete normalized complete) hu
  have hq : 0<criticalQ := (by norm_num : (0:ℝ)<((780239/492276:ℚ):ℝ)).trans_le
    criticalQ_tight_rational_bounds.1
  have nonneg : ∀ i k j,0≤(profiles i k).coefficients j := by decide +kernel
  have cap : ∀ i k,(∑ j,(profiles i k).coefficients j)≤1 := by decide +kernel
  have capR (i : Fin 4) (k : Fin 2) : (∑ j,((profiles i k).coefficients j:ℝ))≤1 := by
    exact_mod_cast cap i k
  apply explicitZero_of_profile_mix hq (E:=1/100) (by norm_num) h₀ h₁ normalized profiles
    (λ i j => ?_) (λ i j => ?_) m hm hSum (fun j => (hU j).symm) nonneg capR charts
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 0 j)
    simpa only [if_pos (show (0:Fin 2)=0 from rfl),ite_true,reversedZeroWeight_cast,Rat.cast_zero] using h
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 1 j)
    simpa only [if_neg (show (1:Fin 2)≠0 by decide),reversedZeroWeight_cast,Rat.cast_div,Rat.cast_ofNat,
      Rat.cast_one] using h


end HlawkaExplicitHighZeroBox10011011
end

section
open Set HlawkaSchatten.Threshold
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

namespace HlawkaExplicitHighZeroBox1001110

def lower : Fin 4 → ℚ := ![(3743/7920:ℚ), (1063/2640:ℚ), (811/7920:ℚ), (0:ℚ)]
def upper : Fin 4 → ℚ := ![(7663/15840:ℚ), (17/40:ℚ), (247/1980:ℚ), (0:ℚ)]
def normalized : Fin 4 → Fin 4 → ℚ := ![![(3743/7920:ℚ), (1063/2640:ℚ), (247/1980:ℚ), (0:ℚ)], ![(3743/7920:ℚ), (17/40:ℚ), (811/7920:ℚ), (0:ℚ)], ![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ), (0:ℚ)], ![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ), (0:ℚ)]]
def profiles : Fin 4 → Fin 2 → RayProfile := ![![⟨![(247/1980:ℚ), (1063/2640:ℚ), (3743/7920:ℚ), (0:ℚ)],![(3743/7920:ℚ), (1063/2640:ℚ), (247/1980:ℚ)]⟩, ⟨![(247/2000:ℚ), (3189/8000:ℚ), (3743/8000:ℚ), (1/100:ℚ)],![(972356107/2097152000:ℚ), (1692397807/4194304000:ℚ), (557193979/4194304000:ℚ)]⟩], ![⟨![(811/7920:ℚ), (17/40:ℚ), (3743/7920:ℚ), (0:ℚ)],![(3743/7920:ℚ), (17/40:ℚ), (811/7920:ℚ)]⟩, ⟨![(811/8000:ℚ), (1683/4000:ℚ), (3743/8000:ℚ), (1/100:ℚ)],![(3888204883/8388608000:ℚ), (1785534403/4194304000:ℚ), (929334311/8388608000:ℚ)]⟩], ![⟨![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)]⟩, ⟨![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3980731979/8388608000:ℚ), (3385984359/8388608000:ℚ), (510945831/4194304000:ℚ)]⟩], ![⟨![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)]⟩, ⟨![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3980644919/8388608000:ℚ), (347862877/838860800:ℚ), (929334311/8388608000:ℚ)]⟩]]

private theorem complete : ∀ tags ∈ boxWeightPatterns lower upper,
    let t := fun i => tags i (Finset.mem_univ i)
    let v := optionWeight 1 t
    WeightOptionPins lower upper t v → rationalSortedWeightBox lower upper 1 v →
      ∃ i,normalized i=v := by decide +kernel

private theorem profile_weights (i : Fin 4) (e : Fin 2) (j : Fin 4) :
    (profiles i e).weights j=reversedZeroWeight (normalized i) (if e=0 then 0 else 1/100) j := by
  fin_cases i <;> fin_cases e <;> fin_cases j <;> decide +kernel

theorem budget (charts : ExplicitZeroCharts criticalQ profiles) {u : Fin 4 → ℝ} {e : ℝ}
    (hu : u ∈ sortedWeightBox (fun j => (lower j:ℝ)) (fun j => (upper j:ℝ)) (1:ℚ))
    (h₀ : 0≤e) (h₁ : e≤1/100) : ScalarBudget criticalQ (sortedZeroWeight u e) 1 := by
  obtain ⟨m,hm,hSum,hU⟩ := sortedWeightBox_profile_mix normalized
    (boxWeightPatterns_complete normalized complete) hu
  have hq : 0<criticalQ := (by norm_num : (0:ℝ)<((780239/492276:ℚ):ℝ)).trans_le
    criticalQ_tight_rational_bounds.1
  have nonneg : ∀ i k j,0≤(profiles i k).coefficients j := by decide +kernel
  have cap : ∀ i k,(∑ j,(profiles i k).coefficients j)≤1 := by decide +kernel
  have capR (i : Fin 4) (k : Fin 2) : (∑ j,((profiles i k).coefficients j:ℝ))≤1 := by
    exact_mod_cast cap i k
  apply explicitZero_of_profile_mix hq (E:=1/100) (by norm_num) h₀ h₁ normalized profiles
    (λ i j => ?_) (λ i j => ?_) m hm hSum (fun j => (hU j).symm) nonneg capR charts
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 0 j)
    simpa only [if_pos (show (0:Fin 2)=0 from rfl),ite_true,reversedZeroWeight_cast,Rat.cast_zero] using h
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 1 j)
    simpa only [if_neg (show (1:Fin 2)≠0 by decide),reversedZeroWeight_cast,Rat.cast_div,Rat.cast_ofNat,
      Rat.cast_one] using h


end HlawkaExplicitHighZeroBox1001110
end

section
open Set HlawkaSchatten.Threshold
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

namespace HlawkaExplicitHighZeroBox1001111

def lower : Fin 4 → ℚ := ![(7663/15840:ℚ), (1063/2640:ℚ), (811/7920:ℚ), (0:ℚ)]
def upper : Fin 4 → ℚ := ![(49/99:ℚ), (17/40:ℚ), (247/1980:ℚ), (0:ℚ)]
def normalized : Fin 3 → Fin 4 → ℚ := ![![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ), (0:ℚ)], ![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ), (0:ℚ)], ![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ), (0:ℚ)]]
def profiles : Fin 3 → Fin 2 → RayProfile := ![![⟨![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)]⟩, ⟨![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3975432039/8388608000:ℚ), (106009687/262144000:ℚ), (1020865977/8388608000:ℚ)]⟩], ![⟨![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)]⟩, ⟨![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3974543759/8388608000:ℚ), (348585287/838860800:ℚ), (928211371/8388608000:ℚ)]⟩], ![⟨![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)]⟩, ⟨![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(406717747/838860800:ℚ), (3393192299/8388608000:ℚ), (928238231/8388608000:ℚ)]⟩]]

private theorem complete : ∀ tags ∈ boxWeightPatterns lower upper,
    let t := fun i => tags i (Finset.mem_univ i)
    let v := optionWeight 1 t
    WeightOptionPins lower upper t v → rationalSortedWeightBox lower upper 1 v →
      ∃ i,normalized i=v := by decide +kernel

private theorem profile_weights (i : Fin 3) (e : Fin 2) (j : Fin 4) :
    (profiles i e).weights j=reversedZeroWeight (normalized i) (if e=0 then 0 else 1/100) j := by
  fin_cases i <;> fin_cases e <;> fin_cases j <;> decide +kernel

theorem budget (charts : ExplicitZeroCharts criticalQ profiles) {u : Fin 4 → ℝ} {e : ℝ}
    (hu : u ∈ sortedWeightBox (fun j => (lower j:ℝ)) (fun j => (upper j:ℝ)) (1:ℚ))
    (h₀ : 0≤e) (h₁ : e≤1/100) : ScalarBudget criticalQ (sortedZeroWeight u e) 1 := by
  obtain ⟨m,hm,hSum,hU⟩ := sortedWeightBox_profile_mix normalized
    (boxWeightPatterns_complete normalized complete) hu
  have hq : 0<criticalQ := (by norm_num : (0:ℝ)<((780239/492276:ℚ):ℝ)).trans_le
    criticalQ_tight_rational_bounds.1
  have nonneg : ∀ i k j,0≤(profiles i k).coefficients j := by decide +kernel
  have cap : ∀ i k,(∑ j,(profiles i k).coefficients j)≤1 := by decide +kernel
  have capR (i : Fin 3) (k : Fin 2) : (∑ j,((profiles i k).coefficients j:ℝ))≤1 := by
    exact_mod_cast cap i k
  apply explicitZero_of_profile_mix hq (E:=1/100) (by norm_num) h₀ h₁ normalized profiles
    (λ i j => ?_) (λ i j => ?_) m hm hSum (fun j => (hU j).symm) nonneg capR charts
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 0 j)
    simpa only [if_pos (show (0:Fin 2)=0 from rfl),ite_true,reversedZeroWeight_cast,Rat.cast_zero] using h
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 1 j)
    simpa only [if_neg (show (1:Fin 2)≠0 by decide),reversedZeroWeight_cast,Rat.cast_div,Rat.cast_ofNat,
      Rat.cast_one] using h


end HlawkaExplicitHighZeroBox1001111
end

section
open Set HlawkaSchatten.Threshold
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

namespace HlawkaExplicitHighZeroBox1010000

def lower : Fin 4 → ℚ := ![(9/20:ℚ), (17/40:ℚ), (2/33:ℚ), (0:ℚ)]
def upper : Fin 4 → ℚ := ![(14849/31680:ℚ), (1181/2640:ℚ), (367/3960:ℚ), (0:ℚ)]
def normalized : Fin 3 → Fin 4 → ℚ := ![![(3643/7920:ℚ), (1181/2640:ℚ), (367/3960:ℚ), (0:ℚ)], ![(14849/31680:ℚ), (2779/6336:ℚ), (367/3960:ℚ), (0:ℚ)], ![(14849/31680:ℚ), (1181/2640:ℚ), (2659/31680:ℚ), (0:ℚ)]]
def profiles : Fin 3 → Fin 2 → RayProfile := ![![⟨![(367/3960:ℚ), (1181/2640:ℚ), (3643/7920:ℚ), (0:ℚ)],![(3643/7920:ℚ), (1181/2640:ℚ), (367/3960:ℚ)]⟩, ⟨![(367/4000:ℚ), (3543/8000:ℚ), (3643/8000:ℚ), (1/100:ℚ)],![(1905764399/4194304000:ℚ), (3727673593/8388608000:ℚ), (849405609/8388608000:ℚ)]⟩], ![⟨![(367/3960:ℚ), (2779/6336:ℚ), (14849/31680:ℚ), (0:ℚ)],![(14849/31680:ℚ), (2779/6336:ℚ), (367/3960:ℚ)]⟩, ⟨![(367/4000:ℚ), (2779/6400:ℚ), (14849/32000:ℚ), (1/100:ℚ)],![(3878520561/8388608000:ℚ), (732122677/1677721600:ℚ), (424737027/4194304000:ℚ)]⟩], ![⟨![(2659/31680:ℚ), (1181/2640:ℚ), (14849/31680:ℚ), (0:ℚ)],![(14849/31680:ℚ), (1181/2640:ℚ), (2659/31680:ℚ)]⟩, ⟨![(2659/32000:ℚ), (3543/8000:ℚ), (14849/32000:ℚ), (1/100:ℚ)],![(1939542223/4194304000:ℚ), (933166517/2097152000:ℚ), (388428743/4194304000:ℚ)]⟩]]

private theorem complete : ∀ tags ∈ boxWeightPatterns lower upper,
    let t := fun i => tags i (Finset.mem_univ i)
    let v := optionWeight 1 t
    WeightOptionPins lower upper t v → rationalSortedWeightBox lower upper 1 v →
      ∃ i,normalized i=v := by decide +kernel

private theorem profile_weights (i : Fin 3) (e : Fin 2) (j : Fin 4) :
    (profiles i e).weights j=reversedZeroWeight (normalized i) (if e=0 then 0 else 1/100) j := by
  fin_cases i <;> fin_cases e <;> fin_cases j <;> decide +kernel

theorem budget (charts : ExplicitZeroCharts criticalQ profiles) {u : Fin 4 → ℝ} {e : ℝ}
    (hu : u ∈ sortedWeightBox (fun j => (lower j:ℝ)) (fun j => (upper j:ℝ)) (1:ℚ))
    (h₀ : 0≤e) (h₁ : e≤1/100) : ScalarBudget criticalQ (sortedZeroWeight u e) 1 := by
  obtain ⟨m,hm,hSum,hU⟩ := sortedWeightBox_profile_mix normalized
    (boxWeightPatterns_complete normalized complete) hu
  have hq : 0<criticalQ := (by norm_num : (0:ℝ)<((780239/492276:ℚ):ℝ)).trans_le
    criticalQ_tight_rational_bounds.1
  have nonneg : ∀ i k j,0≤(profiles i k).coefficients j := by decide +kernel
  have cap : ∀ i k,(∑ j,(profiles i k).coefficients j)≤1 := by decide +kernel
  have capR (i : Fin 3) (k : Fin 2) : (∑ j,((profiles i k).coefficients j:ℝ))≤1 := by
    exact_mod_cast cap i k
  apply explicitZero_of_profile_mix hq (E:=1/100) (by norm_num) h₀ h₁ normalized profiles
    (λ i j => ?_) (λ i j => ?_) m hm hSum (fun j => (hU j).symm) nonneg capR charts
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 0 j)
    simpa only [if_pos (show (0:Fin 2)=0 from rfl),ite_true,reversedZeroWeight_cast,Rat.cast_zero] using h
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 1 j)
    simpa only [if_neg (show (1:Fin 2)≠0 by decide),reversedZeroWeight_cast,Rat.cast_div,Rat.cast_ofNat,
      Rat.cast_one] using h


end HlawkaExplicitHighZeroBox1010000
end

section
open Set HlawkaSchatten.Threshold
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

namespace HlawkaExplicitHighZeroBox10100010

def lower : Fin 4 → ℚ := ![(14849/31680:ℚ), (17/40:ℚ), (2/33:ℚ), (0:ℚ)]
def upper : Fin 4 → ℚ := ![(2521/5280:ℚ), (2779/6336:ℚ), (367/3960:ℚ), (0:ℚ)]
def normalized : Fin 3 → Fin 4 → ℚ := ![![(14849/31680:ℚ), (2779/6336:ℚ), (367/3960:ℚ), (0:ℚ)], ![(2521/5280:ℚ), (619/1440:ℚ), (367/3960:ℚ), (0:ℚ)], ![(2521/5280:ℚ), (2779/6336:ℚ), (2659/31680:ℚ), (0:ℚ)]]
def profiles : Fin 3 → Fin 2 → RayProfile := ![![⟨![(367/3960:ℚ), (2779/6336:ℚ), (14849/31680:ℚ), (0:ℚ)],![(14849/31680:ℚ), (2779/6336:ℚ), (367/3960:ℚ)]⟩, ⟨![(367/4000:ℚ), (2779/6400:ℚ), (14849/32000:ℚ), (1/100:ℚ)],![(3869095301/8388608000:ℚ), (29361945/67108864:ℚ), (424634787/4194304000:ℚ)]⟩], ![⟨![(367/3960:ℚ), (619/1440:ℚ), (2521/5280:ℚ), (0:ℚ)],![(2521/5280:ℚ), (619/1440:ℚ), (367/3960:ℚ)]⟩, ⟨![(367/4000:ℚ), (6809/16000:ℚ), (7563/16000:ℚ), (1/100:ℚ)],![(1970854597/4194304000:ℚ), (3597629237/8388608000:ℚ), (849269569/8388608000:ℚ)]⟩], ![⟨![(2659/31680:ℚ), (2779/6336:ℚ), (2521/5280:ℚ), (0:ℚ)],![(2521/5280:ℚ), (2779/6336:ℚ), (2659/31680:ℚ)]⟩, ⟨![(2659/32000:ℚ), (2779/6400:ℚ), (7563/16000:ℚ), (1/100:ℚ)],![(3941709189/8388608000:ℚ), (29361945/67108864:ℚ), (388327843/4194304000:ℚ)]⟩]]

private theorem complete : ∀ tags ∈ boxWeightPatterns lower upper,
    let t := fun i => tags i (Finset.mem_univ i)
    let v := optionWeight 1 t
    WeightOptionPins lower upper t v → rationalSortedWeightBox lower upper 1 v →
      ∃ i,normalized i=v := by decide +kernel

private theorem profile_weights (i : Fin 3) (e : Fin 2) (j : Fin 4) :
    (profiles i e).weights j=reversedZeroWeight (normalized i) (if e=0 then 0 else 1/100) j := by
  fin_cases i <;> fin_cases e <;> fin_cases j <;> decide +kernel

theorem budget (charts : ExplicitZeroCharts criticalQ profiles) {u : Fin 4 → ℝ} {e : ℝ}
    (hu : u ∈ sortedWeightBox (fun j => (lower j:ℝ)) (fun j => (upper j:ℝ)) (1:ℚ))
    (h₀ : 0≤e) (h₁ : e≤1/100) : ScalarBudget criticalQ (sortedZeroWeight u e) 1 := by
  obtain ⟨m,hm,hSum,hU⟩ := sortedWeightBox_profile_mix normalized
    (boxWeightPatterns_complete normalized complete) hu
  have hq : 0<criticalQ := (by norm_num : (0:ℝ)<((780239/492276:ℚ):ℝ)).trans_le
    criticalQ_tight_rational_bounds.1
  have nonneg : ∀ i k j,0≤(profiles i k).coefficients j := by decide +kernel
  have cap : ∀ i k,(∑ j,(profiles i k).coefficients j)≤1 := by decide +kernel
  have capR (i : Fin 3) (k : Fin 2) : (∑ j,((profiles i k).coefficients j:ℝ))≤1 := by
    exact_mod_cast cap i k
  apply explicitZero_of_profile_mix hq (E:=1/100) (by norm_num) h₀ h₁ normalized profiles
    (λ i j => ?_) (λ i j => ?_) m hm hSum (fun j => (hU j).symm) nonneg capR charts
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 0 j)
    simpa only [if_pos (show (0:Fin 2)=0 from rfl),ite_true,reversedZeroWeight_cast,Rat.cast_zero] using h
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 1 j)
    simpa only [if_neg (show (1:Fin 2)≠0 by decide),reversedZeroWeight_cast,Rat.cast_div,Rat.cast_ofNat,
      Rat.cast_one] using h


end HlawkaExplicitHighZeroBox10100010
end

section
open Set HlawkaSchatten.Threshold
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

namespace HlawkaExplicitHighZeroBox10100011

def lower : Fin 4 → ℚ := ![(14849/31680:ℚ), (2779/6336:ℚ), (2/33:ℚ), (0:ℚ)]
def upper : Fin 4 → ℚ := ![(2521/5280:ℚ), (1181/2640:ℚ), (367/3960:ℚ), (0:ℚ)]
def normalized : Fin 4 → Fin 4 → ℚ := ![![(14849/31680:ℚ), (2779/6336:ℚ), (367/3960:ℚ), (0:ℚ)], ![(14849/31680:ℚ), (1181/2640:ℚ), (2659/31680:ℚ), (0:ℚ)], ![(2521/5280:ℚ), (2779/6336:ℚ), (2659/31680:ℚ), (0:ℚ)], ![(2521/5280:ℚ), (1181/2640:ℚ), (397/5280:ℚ), (0:ℚ)]]
def profiles : Fin 4 → Fin 2 → RayProfile := ![![⟨![(367/3960:ℚ), (2779/6336:ℚ), (14849/31680:ℚ), (0:ℚ)],![(14849/31680:ℚ), (2779/6336:ℚ), (367/3960:ℚ)]⟩, ⟨![(367/4000:ℚ), (2779/6400:ℚ), (14849/32000:ℚ), (1/100:ℚ)],![(1936897853/4194304000:ℚ), (732679081/1677721600:ℚ), (851416889/8388608000:ℚ)]⟩], ![⟨![(2659/31680:ℚ), (1181/2640:ℚ), (14849/31680:ℚ), (0:ℚ)],![(14849/31680:ℚ), (1181/2640:ℚ), (2659/31680:ℚ)]⟩, ⟨![(2659/32000:ℚ), (3543/8000:ℚ), (14849/32000:ℚ), (1/100:ℚ)],![(1936897853/4194304000:ℚ), (1868004649/4194304000:ℚ), (194700749/2097152000:ℚ)]⟩], ![⟨![(2659/31680:ℚ), (2779/6336:ℚ), (2521/5280:ℚ), (0:ℚ)],![(2521/5280:ℚ), (2779/6336:ℚ), (2659/31680:ℚ)]⟩, ⟨![(2659/32000:ℚ), (2779/6400:ℚ), (7563/16000:ℚ), (1/100:ℚ)],![(1972790847/4194304000:ℚ), (732844381/1677721600:ℚ), (778804401/8388608000:ℚ)]⟩], ![⟨![(397/5280:ℚ), (1181/2640:ℚ), (2521/5280:ℚ), (0:ℚ)],![(2521/5280:ℚ), (1181/2640:ℚ), (397/5280:ℚ)]⟩, ⟨![(1191/16000:ℚ), (3543/8000:ℚ), (7563/16000:ℚ), (1/100:ℚ)],![(3945829549/8388608000:ℚ), (3736376623/8388608000:ℚ), (176600457/2097152000:ℚ)]⟩]]

private theorem complete : ∀ tags ∈ boxWeightPatterns lower upper,
    let t := fun i => tags i (Finset.mem_univ i)
    let v := optionWeight 1 t
    WeightOptionPins lower upper t v → rationalSortedWeightBox lower upper 1 v →
      ∃ i,normalized i=v := by decide +kernel

private theorem profile_weights (i : Fin 4) (e : Fin 2) (j : Fin 4) :
    (profiles i e).weights j=reversedZeroWeight (normalized i) (if e=0 then 0 else 1/100) j := by
  fin_cases i <;> fin_cases e <;> fin_cases j <;> decide +kernel

theorem budget (charts : ExplicitZeroCharts criticalQ profiles) {u : Fin 4 → ℝ} {e : ℝ}
    (hu : u ∈ sortedWeightBox (fun j => (lower j:ℝ)) (fun j => (upper j:ℝ)) (1:ℚ))
    (h₀ : 0≤e) (h₁ : e≤1/100) : ScalarBudget criticalQ (sortedZeroWeight u e) 1 := by
  obtain ⟨m,hm,hSum,hU⟩ := sortedWeightBox_profile_mix normalized
    (boxWeightPatterns_complete normalized complete) hu
  have hq : 0<criticalQ := (by norm_num : (0:ℝ)<((780239/492276:ℚ):ℝ)).trans_le
    criticalQ_tight_rational_bounds.1
  have nonneg : ∀ i k j,0≤(profiles i k).coefficients j := by decide +kernel
  have cap : ∀ i k,(∑ j,(profiles i k).coefficients j)≤1 := by decide +kernel
  have capR (i : Fin 4) (k : Fin 2) : (∑ j,((profiles i k).coefficients j:ℝ))≤1 := by
    exact_mod_cast cap i k
  apply explicitZero_of_profile_mix hq (E:=1/100) (by norm_num) h₀ h₁ normalized profiles
    (λ i j => ?_) (λ i j => ?_) m hm hSum (fun j => (hU j).symm) nonneg capR charts
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 0 j)
    simpa only [if_pos (show (0:Fin 2)=0 from rfl),ite_true,reversedZeroWeight_cast,Rat.cast_zero] using h
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 1 j)
    simpa only [if_neg (show (1:Fin 2)≠0 by decide),reversedZeroWeight_cast,Rat.cast_div,Rat.cast_ofNat,
      Rat.cast_one] using h


end HlawkaExplicitHighZeroBox10100011
end

section
open Set HlawkaSchatten.Threshold
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

namespace HlawkaExplicitHighZeroBox10100100

def lower : Fin 4 → ℚ := ![(2521/5280:ℚ), (17/40:ℚ), (2/33:ℚ), (0:ℚ)]
def upper : Fin 4 → ℚ := ![(49/99:ℚ), (289/660:ℚ), (607/7920:ℚ), (0:ℚ)]
def normalized : Fin 3 → Fin 4 → ℚ := ![![(769/1584:ℚ), (289/660:ℚ), (607/7920:ℚ), (0:ℚ)], ![(49/99:ℚ), (377/880:ℚ), (607/7920:ℚ), (0:ℚ)], ![(49/99:ℚ), (289/660:ℚ), (133/1980:ℚ), (0:ℚ)]]
def profiles : Fin 3 → Fin 2 → RayProfile := ![![⟨![(607/7920:ℚ), (289/660:ℚ), (769/1584:ℚ), (0:ℚ)],![(769/1584:ℚ), (289/660:ℚ), (607/7920:ℚ)]⟩, ⟨![(607/8000:ℚ), (867/2000:ℚ), (769/1600:ℚ), (1/100:ℚ)],![(79713567/167772160:ℚ), (1842401379/4194304000:ℚ), (179531723/2097152000:ℚ)]⟩], ![⟨![(607/7920:ℚ), (377/880:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (377/880:ℚ), (607/7920:ℚ)]⟩, ⟨![(607/8000:ℚ), (3393/8000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(81286431/167772160:ℚ), (3606159563/8388608000:ℚ), (718126887/8388608000:ℚ)]⟩], ![⟨![(133/1980:ℚ), (289/660:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (289/660:ℚ), (133/1980:ℚ)]⟩, ⟨![(133/2000:ℚ), (867/2000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(162544517/335544320:ℚ), (3685416163/8388608000:ℚ), (19986841/262144000:ℚ)]⟩]]

private theorem complete : ∀ tags ∈ boxWeightPatterns lower upper,
    let t := fun i => tags i (Finset.mem_univ i)
    let v := optionWeight 1 t
    WeightOptionPins lower upper t v → rationalSortedWeightBox lower upper 1 v →
      ∃ i,normalized i=v := by decide +kernel

private theorem profile_weights (i : Fin 3) (e : Fin 2) (j : Fin 4) :
    (profiles i e).weights j=reversedZeroWeight (normalized i) (if e=0 then 0 else 1/100) j := by
  fin_cases i <;> fin_cases e <;> fin_cases j <;> decide +kernel

theorem budget (charts : ExplicitZeroCharts criticalQ profiles) {u : Fin 4 → ℝ} {e : ℝ}
    (hu : u ∈ sortedWeightBox (fun j => (lower j:ℝ)) (fun j => (upper j:ℝ)) (1:ℚ))
    (h₀ : 0≤e) (h₁ : e≤1/100) : ScalarBudget criticalQ (sortedZeroWeight u e) 1 := by
  obtain ⟨m,hm,hSum,hU⟩ := sortedWeightBox_profile_mix normalized
    (boxWeightPatterns_complete normalized complete) hu
  have hq : 0<criticalQ := (by norm_num : (0:ℝ)<((780239/492276:ℚ):ℝ)).trans_le
    criticalQ_tight_rational_bounds.1
  have nonneg : ∀ i k j,0≤(profiles i k).coefficients j := by decide +kernel
  have cap : ∀ i k,(∑ j,(profiles i k).coefficients j)≤1 := by decide +kernel
  have capR (i : Fin 3) (k : Fin 2) : (∑ j,((profiles i k).coefficients j:ℝ))≤1 := by
    exact_mod_cast cap i k
  apply explicitZero_of_profile_mix hq (E:=1/100) (by norm_num) h₀ h₁ normalized profiles
    (λ i j => ?_) (λ i j => ?_) m hm hSum (fun j => (hU j).symm) nonneg capR charts
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 0 j)
    simpa only [if_pos (show (0:Fin 2)=0 from rfl),ite_true,reversedZeroWeight_cast,Rat.cast_zero] using h
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 1 j)
    simpa only [if_neg (show (1:Fin 2)≠0 by decide),reversedZeroWeight_cast,Rat.cast_div,Rat.cast_ofNat,
      Rat.cast_one] using h


end HlawkaExplicitHighZeroBox10100100
end

section
open Set HlawkaSchatten.Threshold
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

namespace HlawkaExplicitHighZeroBox10100101

def lower : Fin 4 → ℚ := ![(2521/5280:ℚ), (289/660:ℚ), (2/33:ℚ), (0:ℚ)]
def upper : Fin 4 → ℚ := ![(49/99:ℚ), (1181/2640:ℚ), (607/7920:ℚ), (0:ℚ)]
def normalized : Fin 6 → Fin 4 → ℚ := ![![(2521/5280:ℚ), (7063/15840:ℚ), (607/7920:ℚ), (0:ℚ)], ![(2521/5280:ℚ), (1181/2640:ℚ), (397/5280:ℚ), (0:ℚ)], ![(769/1584:ℚ), (289/660:ℚ), (607/7920:ℚ), (0:ℚ)], ![(433/880:ℚ), (1181/2640:ℚ), (2/33:ℚ), (0:ℚ)], ![(49/99:ℚ), (289/660:ℚ), (133/1980:ℚ), (0:ℚ)], ![(49/99:ℚ), (4/9:ℚ), (2/33:ℚ), (0:ℚ)]]
def profiles : Fin 6 → Fin 2 → RayProfile := ![![⟨![(607/7920:ℚ), (7063/15840:ℚ), (2521/5280:ℚ), (0:ℚ)],![(2521/5280:ℚ), (7063/15840:ℚ), (607/7920:ℚ)]⟩, ⟨![(607/8000:ℚ), (7063/16000:ℚ), (7563/16000:ℚ), (1/100:ℚ)],![(980836051/2097152000:ℚ), (3746779099/8388608000:ℚ), (718484697/8388608000:ℚ)]⟩], ![⟨![(397/5280:ℚ), (1181/2640:ℚ), (2521/5280:ℚ), (0:ℚ)],![(2521/5280:ℚ), (1181/2640:ℚ), (397/5280:ℚ)]⟩, ⟨![(1191/16000:ℚ), (3543/8000:ℚ), (7563/16000:ℚ), (1/100:ℚ)],![(3923300739/8388608000:ℚ), (3758875833/8388608000:ℚ), (176607857/2097152000:ℚ)]⟩], ![⟨![(607/7920:ℚ), (289/660:ℚ), (769/1584:ℚ), (0:ℚ)],![(769/1584:ℚ), (289/660:ℚ), (607/7920:ℚ)]⟩, ⟨![(607/8000:ℚ), (867/2000:ℚ), (769/1600:ℚ), (1/100:ℚ)],![(15946669/33554432:ℚ), (460418741/1048576000:ℚ), (359295411/4194304000:ℚ)]⟩], ![⟨![(2/33:ℚ), (1181/2640:ℚ), (433/880:ℚ), (0:ℚ)],![(433/880:ℚ), (1181/2640:ℚ), (2/33:ℚ)]⟩, ⟨![(3/50:ℚ), (3543/8000:ℚ), (3897/8000:ℚ), (1/100:ℚ)],![(4043582207/8388608000:ℚ), (3759604123/8388608000:ℚ), (58542167/838860800:ℚ)]⟩], ![⟨![(133/1980:ℚ), (289/660:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (289/660:ℚ), (133/1980:ℚ)]⟩, ⟨![(133/2000:ℚ), (867/2000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(16233509/33554432:ℚ), (3690283133/8388608000:ℚ), (639947617/8388608000:ℚ)]⟩], ![⟨![(2/33:ℚ), (4/9:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (4/9:ℚ), (2/33:ℚ)]⟩, ⟨![(3/50:ℚ), (11/25:ℚ), (49/100:ℚ), (1/100:ℚ)],![(32541689/67108864:ℚ), (747095041/1677721600:ℚ), (58542167/838860800:ℚ)]⟩]]

private theorem complete : ∀ tags ∈ boxWeightPatterns lower upper,
    let t := fun i => tags i (Finset.mem_univ i)
    let v := optionWeight 1 t
    WeightOptionPins lower upper t v → rationalSortedWeightBox lower upper 1 v →
      ∃ i,normalized i=v := by decide +kernel

private theorem profile_weights (i : Fin 6) (e : Fin 2) (j : Fin 4) :
    (profiles i e).weights j=reversedZeroWeight (normalized i) (if e=0 then 0 else 1/100) j := by
  fin_cases i <;> fin_cases e <;> fin_cases j <;> decide +kernel

theorem budget (charts : ExplicitZeroCharts criticalQ profiles) {u : Fin 4 → ℝ} {e : ℝ}
    (hu : u ∈ sortedWeightBox (fun j => (lower j:ℝ)) (fun j => (upper j:ℝ)) (1:ℚ))
    (h₀ : 0≤e) (h₁ : e≤1/100) : ScalarBudget criticalQ (sortedZeroWeight u e) 1 := by
  obtain ⟨m,hm,hSum,hU⟩ := sortedWeightBox_profile_mix normalized
    (boxWeightPatterns_complete normalized complete) hu
  have hq : 0<criticalQ := (by norm_num : (0:ℝ)<((780239/492276:ℚ):ℝ)).trans_le
    criticalQ_tight_rational_bounds.1
  have nonneg : ∀ i k j,0≤(profiles i k).coefficients j := by decide +kernel
  have cap : ∀ i k,(∑ j,(profiles i k).coefficients j)≤1 := by decide +kernel
  have capR (i : Fin 6) (k : Fin 2) : (∑ j,((profiles i k).coefficients j:ℝ))≤1 := by
    exact_mod_cast cap i k
  apply explicitZero_of_profile_mix hq (E:=1/100) (by norm_num) h₀ h₁ normalized profiles
    (λ i j => ?_) (λ i j => ?_) m hm hSum (fun j => (hU j).symm) nonneg capR charts
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 0 j)
    simpa only [if_pos (show (0:Fin 2)=0 from rfl),ite_true,reversedZeroWeight_cast,Rat.cast_zero] using h
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 1 j)
    simpa only [if_neg (show (1:Fin 2)≠0 by decide),reversedZeroWeight_cast,Rat.cast_div,Rat.cast_ofNat,
      Rat.cast_one] using h


end HlawkaExplicitHighZeroBox10100101
end

section
open Set HlawkaSchatten.Threshold
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

namespace HlawkaExplicitHighZeroBox10100110

def lower : Fin 4 → ℚ := ![(2521/5280:ℚ), (17/40:ℚ), (607/7920:ℚ), (0:ℚ)]
def upper : Fin 4 → ℚ := ![(49/99:ℚ), (2759/6336:ℚ), (367/3960:ℚ), (0:ℚ)]
def normalized : Fin 6 → Fin 4 → ℚ := ![![(2521/5280:ℚ), (619/1440:ℚ), (367/3960:ℚ), (0:ℚ)], ![(2521/5280:ℚ), (2759/6336:ℚ), (2759/31680:ℚ), (0:ℚ)], ![(191/396:ℚ), (17/40:ℚ), (367/3960:ℚ), (0:ℚ)], ![(15457/31680:ℚ), (2759/6336:ℚ), (607/7920:ℚ), (0:ℚ)], ![(49/99:ℚ), (17/40:ℚ), (317/3960:ℚ), (0:ℚ)], ![(49/99:ℚ), (377/880:ℚ), (607/7920:ℚ), (0:ℚ)]]
def profiles : Fin 6 → Fin 2 → RayProfile := ![![⟨![(367/3960:ℚ), (619/1440:ℚ), (2521/5280:ℚ), (0:ℚ)],![(2521/5280:ℚ), (619/1440:ℚ), (367/3960:ℚ)]⟩, ⟨![(367/4000:ℚ), (6809/16000:ℚ), (7563/16000:ℚ), (1/100:ℚ)],![(1960565197/4194304000:ℚ), (3616728207/8388608000:ℚ), (850749399/8388608000:ℚ)]⟩], ![⟨![(2759/31680:ℚ), (2759/6336:ℚ), (2521/5280:ℚ), (0:ℚ)],![(2521/5280:ℚ), (2759/6336:ℚ), (2759/31680:ℚ)]⟩, ⟨![(2759/32000:ℚ), (2759/6400:ℚ), (7563/16000:ℚ), (1/100:ℚ)],![(1960565197/4194304000:ℚ), (732625539/1677721600:ℚ), (804349911/8388608000:ℚ)]⟩], ![⟨![(367/3960:ℚ), (17/40:ℚ), (191/396:ℚ), (0:ℚ)],![(191/396:ℚ), (17/40:ℚ), (367/3960:ℚ)]⟩, ⟨![(367/4000:ℚ), (1683/4000:ℚ), (191/400:ℚ), (1/100:ℚ)],![(396150057/838860800:ℚ), (3576358031/8388608000:ℚ), (850749399/8388608000:ℚ)]⟩], ![⟨![(607/7920:ℚ), (2759/6336:ℚ), (15457/31680:ℚ), (0:ℚ)],![(15457/31680:ℚ), (2759/6336:ℚ), (607/7920:ℚ)]⟩, ⟨![(607/8000:ℚ), (2759/6400:ℚ), (15457/32000:ℚ), (1/100:ℚ)],![(4007279843/8388608000:ℚ), (366366533/838860800:ℚ), (717662827/8388608000:ℚ)]⟩], ![⟨![(317/3960:ℚ), (17/40:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (17/40:ℚ), (317/3960:ℚ)]⟩, ⟨![(317/4000:ℚ), (1683/4000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(50824691/104857600:ℚ), (3576740271/8388608000:ℚ), (745892449/8388608000:ℚ)]⟩], ![⟨![(607/7920:ℚ), (377/880:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (377/880:ℚ), (607/7920:ℚ)]⟩, ⟨![(607/8000:ℚ), (3393/8000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(813135299/1677721600:ℚ), (3605260493/8388608000:ℚ), (179417753/2097152000:ℚ)]⟩]]

private theorem complete : ∀ tags ∈ boxWeightPatterns lower upper,
    let t := fun i => tags i (Finset.mem_univ i)
    let v := optionWeight 1 t
    WeightOptionPins lower upper t v → rationalSortedWeightBox lower upper 1 v →
      ∃ i,normalized i=v := by decide +kernel

private theorem profile_weights (i : Fin 6) (e : Fin 2) (j : Fin 4) :
    (profiles i e).weights j=reversedZeroWeight (normalized i) (if e=0 then 0 else 1/100) j := by
  fin_cases i <;> fin_cases e <;> fin_cases j <;> decide +kernel

theorem budget (charts : ExplicitZeroCharts criticalQ profiles) {u : Fin 4 → ℝ} {e : ℝ}
    (hu : u ∈ sortedWeightBox (fun j => (lower j:ℝ)) (fun j => (upper j:ℝ)) (1:ℚ))
    (h₀ : 0≤e) (h₁ : e≤1/100) : ScalarBudget criticalQ (sortedZeroWeight u e) 1 := by
  obtain ⟨m,hm,hSum,hU⟩ := sortedWeightBox_profile_mix normalized
    (boxWeightPatterns_complete normalized complete) hu
  have hq : 0<criticalQ := (by norm_num : (0:ℝ)<((780239/492276:ℚ):ℝ)).trans_le
    criticalQ_tight_rational_bounds.1
  have nonneg : ∀ i k j,0≤(profiles i k).coefficients j := by decide +kernel
  have cap : ∀ i k,(∑ j,(profiles i k).coefficients j)≤1 := by decide +kernel
  have capR (i : Fin 6) (k : Fin 2) : (∑ j,((profiles i k).coefficients j:ℝ))≤1 := by
    exact_mod_cast cap i k
  apply explicitZero_of_profile_mix hq (E:=1/100) (by norm_num) h₀ h₁ normalized profiles
    (λ i j => ?_) (λ i j => ?_) m hm hSum (fun j => (hU j).symm) nonneg capR charts
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 0 j)
    simpa only [if_pos (show (0:Fin 2)=0 from rfl),ite_true,reversedZeroWeight_cast,Rat.cast_zero] using h
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 1 j)
    simpa only [if_neg (show (1:Fin 2)≠0 by decide),reversedZeroWeight_cast,Rat.cast_div,Rat.cast_ofNat,
      Rat.cast_one] using h


end HlawkaExplicitHighZeroBox10100110
end

section
open Set HlawkaSchatten.Threshold
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

namespace HlawkaExplicitHighZeroBox10100111

def lower : Fin 4 → ℚ := ![(2521/5280:ℚ), (2759/6336:ℚ), (607/7920:ℚ), (0:ℚ)]
def upper : Fin 4 → ℚ := ![(49/99:ℚ), (1181/2640:ℚ), (367/3960:ℚ), (0:ℚ)]
def normalized : Fin 3 → Fin 4 → ℚ := ![![(2521/5280:ℚ), (2759/6336:ℚ), (2759/31680:ℚ), (0:ℚ)], ![(2521/5280:ℚ), (7063/15840:ℚ), (607/7920:ℚ), (0:ℚ)], ![(15457/31680:ℚ), (2759/6336:ℚ), (607/7920:ℚ), (0:ℚ)]]
def profiles : Fin 3 → Fin 2 → RayProfile := ![![⟨![(2759/31680:ℚ), (2759/6336:ℚ), (2521/5280:ℚ), (0:ℚ)],![(2521/5280:ℚ), (2759/6336:ℚ), (2759/31680:ℚ)]⟩, ⟨![(2759/32000:ℚ), (2759/6400:ℚ), (7563/16000:ℚ), (1/100:ℚ)],![(30668663/65536000:ℚ), (182905261/419430400:ℚ), (201228479/2097152000:ℚ)]⟩], ![⟨![(607/7920:ℚ), (7063/15840:ℚ), (2521/5280:ℚ), (0:ℚ)],![(2521/5280:ℚ), (7063/15840:ℚ), (607/7920:ℚ)]⟩, ⟨![(607/8000:ℚ), (7063/16000:ℚ), (7563/16000:ℚ), (1/100:ℚ)],![(1962794947/4194304000:ℚ), (3744876269/8388608000:ℚ), (718141837/8388608000:ℚ)]⟩], ![⟨![(607/7920:ℚ), (2759/6336:ℚ), (15457/31680:ℚ), (0:ℚ)],![(15457/31680:ℚ), (2759/6336:ℚ), (607/7920:ℚ)]⟩, ⟨![(607/8000:ℚ), (2759/6400:ℚ), (15457/32000:ℚ), (1/100:ℚ)],![(4016372323/8388608000:ℚ), (45676109/104857600:ℚ), (718146957/8388608000:ℚ)]⟩]]

private theorem complete : ∀ tags ∈ boxWeightPatterns lower upper,
    let t := fun i => tags i (Finset.mem_univ i)
    let v := optionWeight 1 t
    WeightOptionPins lower upper t v → rationalSortedWeightBox lower upper 1 v →
      ∃ i,normalized i=v := by decide +kernel

private theorem profile_weights (i : Fin 3) (e : Fin 2) (j : Fin 4) :
    (profiles i e).weights j=reversedZeroWeight (normalized i) (if e=0 then 0 else 1/100) j := by
  fin_cases i <;> fin_cases e <;> fin_cases j <;> decide +kernel

theorem budget (charts : ExplicitZeroCharts criticalQ profiles) {u : Fin 4 → ℝ} {e : ℝ}
    (hu : u ∈ sortedWeightBox (fun j => (lower j:ℝ)) (fun j => (upper j:ℝ)) (1:ℚ))
    (h₀ : 0≤e) (h₁ : e≤1/100) : ScalarBudget criticalQ (sortedZeroWeight u e) 1 := by
  obtain ⟨m,hm,hSum,hU⟩ := sortedWeightBox_profile_mix normalized
    (boxWeightPatterns_complete normalized complete) hu
  have hq : 0<criticalQ := (by norm_num : (0:ℝ)<((780239/492276:ℚ):ℝ)).trans_le
    criticalQ_tight_rational_bounds.1
  have nonneg : ∀ i k j,0≤(profiles i k).coefficients j := by decide +kernel
  have cap : ∀ i k,(∑ j,(profiles i k).coefficients j)≤1 := by decide +kernel
  have capR (i : Fin 3) (k : Fin 2) : (∑ j,((profiles i k).coefficients j:ℝ))≤1 := by
    exact_mod_cast cap i k
  apply explicitZero_of_profile_mix hq (E:=1/100) (by norm_num) h₀ h₁ normalized profiles
    (λ i j => ?_) (λ i j => ?_) m hm hSum (fun j => (hU j).symm) nonneg capR charts
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 0 j)
    simpa only [if_pos (show (0:Fin 2)=0 from rfl),ite_true,reversedZeroWeight_cast,Rat.cast_zero] using h
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 1 j)
    simpa only [if_neg (show (1:Fin 2)≠0 by decide),reversedZeroWeight_cast,Rat.cast_div,Rat.cast_ofNat,
      Rat.cast_one] using h


end HlawkaExplicitHighZeroBox10100111
end

section
open Set HlawkaSchatten.Threshold
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

namespace HlawkaExplicitHighZeroBox10101000

def lower : Fin 4 → ℚ := ![(9/20:ℚ), (1181/2640:ℚ), (2/33:ℚ), (0:ℚ)]
def upper : Fin 4 → ℚ := ![(749/1584:ℚ), (911/1980:ℚ), (607/7920:ℚ), (0:ℚ)]
def normalized : Fin 3 → Fin 4 → ℚ := ![![(1223/2640:ℚ), (911/1980:ℚ), (607/7920:ℚ), (0:ℚ)], ![(749/1584:ℚ), (223/495:ℚ), (607/7920:ℚ), (0:ℚ)], ![(749/1584:ℚ), (911/1980:ℚ), (59/880:ℚ), (0:ℚ)]]
def profiles : Fin 3 → Fin 2 → RayProfile := ![![⟨![(607/7920:ℚ), (911/1980:ℚ), (1223/2640:ℚ), (0:ℚ)],![(1223/2640:ℚ), (911/1980:ℚ), (607/7920:ℚ)]⟩, ⟨![(607/8000:ℚ), (911/2000:ℚ), (3669/8000:ℚ), (1/100:ℚ)],![(3836451009/8388608000:ℚ), (3833388159/8388608000:ℚ), (11230763/131072000:ℚ)]⟩], ![⟨![(607/7920:ℚ), (223/495:ℚ), (749/1584:ℚ), (0:ℚ)],![(749/1584:ℚ), (223/495:ℚ), (607/7920:ℚ)]⟩, ⟨![(607/8000:ℚ), (223/500:ℚ), (749/1600:ℚ), (1/100:ℚ)],![(783258211/1677721600:ℚ), (3753548233/8388608000:ℚ), (89846089/1048576000:ℚ)]⟩], ![⟨![(59/880:ℚ), (911/1980:ℚ), (749/1584:ℚ), (0:ℚ)],![(749/1584:ℚ), (911/1980:ℚ), (59/880:ℚ)]⟩, ⟨![(531/8000:ℚ), (911/2000:ℚ), (749/1600:ℚ), (1/100:ℚ)],![(391578927/838860800:ℚ), (3833614649/8388608000:ℚ), (639204081/8388608000:ℚ)]⟩]]

private theorem complete : ∀ tags ∈ boxWeightPatterns lower upper,
    let t := fun i => tags i (Finset.mem_univ i)
    let v := optionWeight 1 t
    WeightOptionPins lower upper t v → rationalSortedWeightBox lower upper 1 v →
      ∃ i,normalized i=v := by decide +kernel

private theorem profile_weights (i : Fin 3) (e : Fin 2) (j : Fin 4) :
    (profiles i e).weights j=reversedZeroWeight (normalized i) (if e=0 then 0 else 1/100) j := by
  fin_cases i <;> fin_cases e <;> fin_cases j <;> decide +kernel

theorem budget (charts : ExplicitZeroCharts criticalQ profiles) {u : Fin 4 → ℝ} {e : ℝ}
    (hu : u ∈ sortedWeightBox (fun j => (lower j:ℝ)) (fun j => (upper j:ℝ)) (1:ℚ))
    (h₀ : 0≤e) (h₁ : e≤1/100) : ScalarBudget criticalQ (sortedZeroWeight u e) 1 := by
  obtain ⟨m,hm,hSum,hU⟩ := sortedWeightBox_profile_mix normalized
    (boxWeightPatterns_complete normalized complete) hu
  have hq : 0<criticalQ := (by norm_num : (0:ℝ)<((780239/492276:ℚ):ℝ)).trans_le
    criticalQ_tight_rational_bounds.1
  have nonneg : ∀ i k j,0≤(profiles i k).coefficients j := by decide +kernel
  have cap : ∀ i k,(∑ j,(profiles i k).coefficients j)≤1 := by decide +kernel
  have capR (i : Fin 3) (k : Fin 2) : (∑ j,((profiles i k).coefficients j:ℝ))≤1 := by
    exact_mod_cast cap i k
  apply explicitZero_of_profile_mix hq (E:=1/100) (by norm_num) h₀ h₁ normalized profiles
    (λ i j => ?_) (λ i j => ?_) m hm hSum (fun j => (hU j).symm) nonneg capR charts
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 0 j)
    simpa only [if_pos (show (0:Fin 2)=0 from rfl),ite_true,reversedZeroWeight_cast,Rat.cast_zero] using h
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 1 j)
    simpa only [if_neg (show (1:Fin 2)≠0 by decide),reversedZeroWeight_cast,Rat.cast_div,Rat.cast_ofNat,
      Rat.cast_one] using h


end HlawkaExplicitHighZeroBox10101000
end

section
open Set HlawkaSchatten.Threshold
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

namespace HlawkaExplicitHighZeroBox10101001

def lower : Fin 4 → ℚ := ![(9/20:ℚ), (911/1980:ℚ), (2/33:ℚ), (0:ℚ)]
def upper : Fin 4 → ℚ := ![(749/1584:ℚ), (1/2:ℚ), (607/7920:ℚ), (0:ℚ)]
def normalized : Fin 5 → Fin 4 → ℚ := ![![(7313/15840:ℚ), (7313/15840:ℚ), (607/7920:ℚ), (0:ℚ)], ![(1223/2640:ℚ), (911/1980:ℚ), (607/7920:ℚ), (0:ℚ)], ![(31/66:ℚ), (31/66:ℚ), (2/33:ℚ), (0:ℚ)], ![(749/1584:ℚ), (911/1980:ℚ), (59/880:ℚ), (0:ℚ)], ![(749/1584:ℚ), (739/1584:ℚ), (2/33:ℚ), (0:ℚ)]]
def profiles : Fin 5 → Fin 2 → RayProfile := ![![⟨![(607/7920:ℚ), (7313/15840:ℚ), (7313/15840:ℚ), (0:ℚ)],![(7313/15840:ℚ), (7313/15840:ℚ), (607/7920:ℚ)]⟩, ⟨![(607/8000:ℚ), (7313/16000:ℚ), (7313/16000:ℚ), (1/100:ℚ)],![(1919855117/4194304000:ℚ), (3829845719/8388608000:ℚ), (719052047/8388608000:ℚ)]⟩], ![⟨![(607/7920:ℚ), (911/1980:ℚ), (1223/2640:ℚ), (0:ℚ)],![(1223/2640:ℚ), (911/1980:ℚ), (607/7920:ℚ)]⟩, ⟨![(607/8000:ℚ), (911/2000:ℚ), (3669/8000:ℚ), (1/100:ℚ)],![(3849423029/8388608000:ℚ), (955033231/2097152000:ℚ), (719052047/8388608000:ℚ)]⟩], ![⟨![(2/33:ℚ), (31/66:ℚ), (31/66:ℚ), (0:ℚ)],![(31/66:ℚ), (31/66:ℚ), (2/33:ℚ)]⟩, ⟨![(3/50:ℚ), (93/200:ℚ), (93/200:ℚ), (1/100:ℚ)],![(97453499/209715200:ℚ), (780897163/1677721600:ℚ), (23439289/335544320:ℚ)]⟩], ![⟨![(59/880:ℚ), (911/1980:ℚ), (749/1584:ℚ), (0:ℚ)],![(749/1584:ℚ), (911/1980:ℚ), (59/880:ℚ)]⟩, ⟨![(531/8000:ℚ), (911/2000:ℚ), (749/1600:ℚ), (1/100:ℚ)],![(782755681/1677721600:ℚ), (1917686237/4194304000:ℚ), (639457121/8388608000:ℚ)]⟩], ![⟨![(2/33:ℚ), (739/1584:ℚ), (749/1584:ℚ), (0:ℚ)],![(749/1584:ℚ), (739/1584:ℚ), (2/33:ℚ)]⟩, ⟨![(3/50:ℚ), (739/1600:ℚ), (749/1600:ℚ), (1/100:ℚ)],![(157026887/335544320:ℚ), (775390709/1677721600:ℚ), (14649557/209715200:ℚ)]⟩]]

private theorem complete : ∀ tags ∈ boxWeightPatterns lower upper,
    let t := fun i => tags i (Finset.mem_univ i)
    let v := optionWeight 1 t
    WeightOptionPins lower upper t v → rationalSortedWeightBox lower upper 1 v →
      ∃ i,normalized i=v := by decide +kernel

private theorem profile_weights (i : Fin 5) (e : Fin 2) (j : Fin 4) :
    (profiles i e).weights j=reversedZeroWeight (normalized i) (if e=0 then 0 else 1/100) j := by
  fin_cases i <;> fin_cases e <;> fin_cases j <;> decide +kernel

theorem budget (charts : ExplicitZeroCharts criticalQ profiles) {u : Fin 4 → ℝ} {e : ℝ}
    (hu : u ∈ sortedWeightBox (fun j => (lower j:ℝ)) (fun j => (upper j:ℝ)) (1:ℚ))
    (h₀ : 0≤e) (h₁ : e≤1/100) : ScalarBudget criticalQ (sortedZeroWeight u e) 1 := by
  obtain ⟨m,hm,hSum,hU⟩ := sortedWeightBox_profile_mix normalized
    (boxWeightPatterns_complete normalized complete) hu
  have hq : 0<criticalQ := (by norm_num : (0:ℝ)<((780239/492276:ℚ):ℝ)).trans_le
    criticalQ_tight_rational_bounds.1
  have nonneg : ∀ i k j,0≤(profiles i k).coefficients j := by decide +kernel
  have cap : ∀ i k,(∑ j,(profiles i k).coefficients j)≤1 := by decide +kernel
  have capR (i : Fin 5) (k : Fin 2) : (∑ j,((profiles i k).coefficients j:ℝ))≤1 := by
    exact_mod_cast cap i k
  apply explicitZero_of_profile_mix hq (E:=1/100) (by norm_num) h₀ h₁ normalized profiles
    (λ i j => ?_) (λ i j => ?_) m hm hSum (fun j => (hU j).symm) nonneg capR charts
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 0 j)
    simpa only [if_pos (show (0:Fin 2)=0 from rfl),ite_true,reversedZeroWeight_cast,Rat.cast_zero] using h
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 1 j)
    simpa only [if_neg (show (1:Fin 2)≠0 by decide),reversedZeroWeight_cast,Rat.cast_div,Rat.cast_ofNat,
      Rat.cast_one] using h


end HlawkaExplicitHighZeroBox10101001
end

section
open Set HlawkaSchatten.Threshold
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

namespace HlawkaExplicitHighZeroBox10101010

def lower : Fin 4 → ℚ := ![(9/20:ℚ), (1181/2640:ℚ), (607/7920:ℚ), (0:ℚ)]
def upper : Fin 4 → ℚ := ![(1223/2640:ℚ), (1/2:ℚ), (367/3960:ℚ), (0:ℚ)]
def normalized : Fin 5 → Fin 4 → ℚ := ![![(3593/7920:ℚ), (3593/7920:ℚ), (367/3960:ℚ), (0:ℚ)], ![(3643/7920:ℚ), (1181/2640:ℚ), (367/3960:ℚ), (0:ℚ)], ![(7313/15840:ℚ), (7313/15840:ℚ), (607/7920:ℚ), (0:ℚ)], ![(1223/2640:ℚ), (1181/2640:ℚ), (59/660:ℚ), (0:ℚ)], ![(1223/2640:ℚ), (911/1980:ℚ), (607/7920:ℚ), (0:ℚ)]]
def profiles : Fin 5 → Fin 2 → RayProfile := ![![⟨![(367/3960:ℚ), (3593/7920:ℚ), (3593/7920:ℚ), (0:ℚ)],![(3593/7920:ℚ), (3593/7920:ℚ), (367/3960:ℚ)]⟩, ⟨![(367/4000:ℚ), (3593/8000:ℚ), (3593/8000:ℚ), (1/100:ℚ)],![(3760388803/8388608000:ℚ), (3776740193/8388608000:ℚ), (212869751/2097152000:ℚ)]⟩], ![⟨![(367/3960:ℚ), (1181/2640:ℚ), (3643/7920:ℚ), (0:ℚ)],![(3643/7920:ℚ), (1181/2640:ℚ), (367/3960:ℚ)]⟩, ⟨![(367/4000:ℚ), (3543/8000:ℚ), (3643/8000:ℚ), (1/100:ℚ)],![(3810649263/8388608000:ℚ), (1863238109/4194304000:ℚ), (851482519/8388608000:ℚ)]⟩], ![⟨![(607/7920:ℚ), (7313/15840:ℚ), (7313/15840:ℚ), (0:ℚ)],![(7313/15840:ℚ), (7313/15840:ℚ), (607/7920:ℚ)]⟩, ⟨![(607/8000:ℚ), (7313/16000:ℚ), (7313/16000:ℚ), (1/100:ℚ)],![(3825510609/8388608000:ℚ), (3844615349/8388608000:ℚ), (359241021/4194304000:ℚ)]⟩], ![⟨![(59/660:ℚ), (1181/2640:ℚ), (1223/2640:ℚ), (0:ℚ)],![(1223/2640:ℚ), (1181/2640:ℚ), (59/660:ℚ)]⟩, ⟨![(177/2000:ℚ), (3543/8000:ℚ), (3669/8000:ℚ), (1/100:ℚ)],![(3837909879/8388608000:ℚ), (3726473823/8388608000:ℚ), (412112149/4194304000:ℚ)]⟩], ![⟨![(607/7920:ℚ), (911/1980:ℚ), (1223/2640:ℚ), (0:ℚ)],![(1223/2640:ℚ), (911/1980:ℚ), (607/7920:ℚ)]⟩, ⟨![(607/8000:ℚ), (911/2000:ℚ), (3669/8000:ℚ), (1/100:ℚ)],![(3838635829/8388608000:ℚ), (3831488159/8388608000:ℚ), (179621003/2097152000:ℚ)]⟩]]

private theorem complete : ∀ tags ∈ boxWeightPatterns lower upper,
    let t := fun i => tags i (Finset.mem_univ i)
    let v := optionWeight 1 t
    WeightOptionPins lower upper t v → rationalSortedWeightBox lower upper 1 v →
      ∃ i,normalized i=v := by decide +kernel

private theorem profile_weights (i : Fin 5) (e : Fin 2) (j : Fin 4) :
    (profiles i e).weights j=reversedZeroWeight (normalized i) (if e=0 then 0 else 1/100) j := by
  fin_cases i <;> fin_cases e <;> fin_cases j <;> decide +kernel

theorem budget (charts : ExplicitZeroCharts criticalQ profiles) {u : Fin 4 → ℝ} {e : ℝ}
    (hu : u ∈ sortedWeightBox (fun j => (lower j:ℝ)) (fun j => (upper j:ℝ)) (1:ℚ))
    (h₀ : 0≤e) (h₁ : e≤1/100) : ScalarBudget criticalQ (sortedZeroWeight u e) 1 := by
  obtain ⟨m,hm,hSum,hU⟩ := sortedWeightBox_profile_mix normalized
    (boxWeightPatterns_complete normalized complete) hu
  have hq : 0<criticalQ := (by norm_num : (0:ℝ)<((780239/492276:ℚ):ℝ)).trans_le
    criticalQ_tight_rational_bounds.1
  have nonneg : ∀ i k j,0≤(profiles i k).coefficients j := by decide +kernel
  have cap : ∀ i k,(∑ j,(profiles i k).coefficients j)≤1 := by decide +kernel
  have capR (i : Fin 5) (k : Fin 2) : (∑ j,((profiles i k).coefficients j:ℝ))≤1 := by
    exact_mod_cast cap i k
  apply explicitZero_of_profile_mix hq (E:=1/100) (by norm_num) h₀ h₁ normalized profiles
    (λ i j => ?_) (λ i j => ?_) m hm hSum (fun j => (hU j).symm) nonneg capR charts
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 0 j)
    simpa only [if_pos (show (0:Fin 2)=0 from rfl),ite_true,reversedZeroWeight_cast,Rat.cast_zero] using h
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 1 j)
    simpa only [if_neg (show (1:Fin 2)≠0 by decide),reversedZeroWeight_cast,Rat.cast_div,Rat.cast_ofNat,
      Rat.cast_one] using h


end HlawkaExplicitHighZeroBox10101010
end

section
open Set HlawkaSchatten.Threshold
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

namespace HlawkaExplicitHighZeroBox10101011

def lower : Fin 4 → ℚ := ![(1223/2640:ℚ), (1181/2640:ℚ), (607/7920:ℚ), (0:ℚ)]
def upper : Fin 4 → ℚ := ![(749/1584:ℚ), (1/2:ℚ), (367/3960:ℚ), (0:ℚ)]
def normalized : Fin 4 → Fin 4 → ℚ := ![![(1223/2640:ℚ), (1181/2640:ℚ), (59/660:ℚ), (0:ℚ)], ![(1223/2640:ℚ), (911/1980:ℚ), (607/7920:ℚ), (0:ℚ)], ![(749/1584:ℚ), (1181/2640:ℚ), (79/990:ℚ), (0:ℚ)], ![(749/1584:ℚ), (223/495:ℚ), (607/7920:ℚ), (0:ℚ)]]
def profiles : Fin 4 → Fin 2 → RayProfile := ![![⟨![(59/660:ℚ), (1181/2640:ℚ), (1223/2640:ℚ), (0:ℚ)],![(1223/2640:ℚ), (1181/2640:ℚ), (59/660:ℚ)]⟩, ⟨![(177/2000:ℚ), (3543/8000:ℚ), (3669/8000:ℚ), (1/100:ℚ)],![(959314121/2097152000:ℚ), (1863544699/4194304000:ℚ), (412131059/4194304000:ℚ)]⟩], ![⟨![(607/7920:ℚ), (911/1980:ℚ), (1223/2640:ℚ), (0:ℚ)],![(1223/2640:ℚ), (911/1980:ℚ), (607/7920:ℚ)]⟩, ⟨![(607/8000:ℚ), (911/2000:ℚ), (3669/8000:ℚ), (1/100:ℚ)],![(959179381/2097152000:ℚ), (3833441279/8388608000:ℚ), (718449197/8388608000:ℚ)]⟩], ![⟨![(79/990:ℚ), (1181/2640:ℚ), (749/1584:ℚ), (0:ℚ)],![(749/1584:ℚ), (1181/2640:ℚ), (79/990:ℚ)]⟩, ⟨![(79/1000:ℚ), (3543/8000:ℚ), (749/1600:ℚ), (1/100:ℚ)],![(195780809/419430400:ℚ), (3728410983/8388608000:ℚ), (744580837/8388608000:ℚ)]⟩], ![⟨![(607/7920:ℚ), (223/495:ℚ), (749/1584:ℚ), (0:ℚ)],![(749/1584:ℚ), (223/495:ℚ), (607/7920:ℚ)]⟩, ⟨![(607/8000:ℚ), (223/500:ℚ), (749/1600:ℚ), (1/100:ℚ)],![(78339883/167772160:ℚ), (3753153393/8388608000:ℚ), (718460457/8388608000:ℚ)]⟩]]

private theorem complete : ∀ tags ∈ boxWeightPatterns lower upper,
    let t := fun i => tags i (Finset.mem_univ i)
    let v := optionWeight 1 t
    WeightOptionPins lower upper t v → rationalSortedWeightBox lower upper 1 v →
      ∃ i,normalized i=v := by decide +kernel

private theorem profile_weights (i : Fin 4) (e : Fin 2) (j : Fin 4) :
    (profiles i e).weights j=reversedZeroWeight (normalized i) (if e=0 then 0 else 1/100) j := by
  fin_cases i <;> fin_cases e <;> fin_cases j <;> decide +kernel

theorem budget (charts : ExplicitZeroCharts criticalQ profiles) {u : Fin 4 → ℝ} {e : ℝ}
    (hu : u ∈ sortedWeightBox (fun j => (lower j:ℝ)) (fun j => (upper j:ℝ)) (1:ℚ))
    (h₀ : 0≤e) (h₁ : e≤1/100) : ScalarBudget criticalQ (sortedZeroWeight u e) 1 := by
  obtain ⟨m,hm,hSum,hU⟩ := sortedWeightBox_profile_mix normalized
    (boxWeightPatterns_complete normalized complete) hu
  have hq : 0<criticalQ := (by norm_num : (0:ℝ)<((780239/492276:ℚ):ℝ)).trans_le
    criticalQ_tight_rational_bounds.1
  have nonneg : ∀ i k j,0≤(profiles i k).coefficients j := by decide +kernel
  have cap : ∀ i k,(∑ j,(profiles i k).coefficients j)≤1 := by decide +kernel
  have capR (i : Fin 4) (k : Fin 2) : (∑ j,((profiles i k).coefficients j:ℝ))≤1 := by
    exact_mod_cast cap i k
  apply explicitZero_of_profile_mix hq (E:=1/100) (by norm_num) h₀ h₁ normalized profiles
    (λ i j => ?_) (λ i j => ?_) m hm hSum (fun j => (hU j).symm) nonneg capR charts
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 0 j)
    simpa only [if_pos (show (0:Fin 2)=0 from rfl),ite_true,reversedZeroWeight_cast,Rat.cast_zero] using h
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 1 j)
    simpa only [if_neg (show (1:Fin 2)≠0 by decide),reversedZeroWeight_cast,Rat.cast_div,Rat.cast_ofNat,
      Rat.cast_one] using h


end HlawkaExplicitHighZeroBox10101011
end

section
open Set HlawkaSchatten.Threshold
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

namespace HlawkaExplicitHighZeroBox10101100

def lower : Fin 4 → ℚ := ![(749/1584:ℚ), (1181/2640:ℚ), (2/33:ℚ), (0:ℚ)]
def upper : Fin 4 → ℚ := ![(3821/7920:ℚ), (329/720:ℚ), (367/3960:ℚ), (0:ℚ)]
def normalized : Fin 4 → Fin 4 → ℚ := ![![(749/1584:ℚ), (1181/2640:ℚ), (79/990:ℚ), (0:ℚ)], ![(749/1584:ℚ), (329/720:ℚ), (139/1980:ℚ), (0:ℚ)], ![(3821/7920:ℚ), (1181/2640:ℚ), (139/1980:ℚ), (0:ℚ)], ![(3821/7920:ℚ), (329/720:ℚ), (2/33:ℚ), (0:ℚ)]]
def profiles : Fin 4 → Fin 2 → RayProfile := ![![⟨![(79/990:ℚ), (1181/2640:ℚ), (749/1584:ℚ), (0:ℚ)],![(749/1584:ℚ), (1181/2640:ℚ), (79/990:ℚ)]⟩, ⟨![(79/1000:ℚ), (3543/8000:ℚ), (749/1600:ℚ), (1/100:ℚ)],![(781640309/1677721600:ℚ), (3735236193/8388608000:ℚ), (372585131/4194304000:ℚ)]⟩], ![⟨![(139/1980:ℚ), (329/720:ℚ), (749/1584:ℚ), (0:ℚ)],![(749/1584:ℚ), (329/720:ℚ), (139/1980:ℚ)]⟩, ⟨![(139/2000:ℚ), (3619/8000:ℚ), (749/1600:ℚ), (1/100:ℚ)],![(390666829/838860800:ℚ), (238525019/524288000:ℚ), (332769703/4194304000:ℚ)]⟩], ![⟨![(139/1980:ℚ), (1181/2640:ℚ), (3821/7920:ℚ), (0:ℚ)],![(3821/7920:ℚ), (1181/2640:ℚ), (139/1980:ℚ)]⟩, ⟨![(139/2000:ℚ), (3543/8000:ℚ), (3821/8000:ℚ), (1/100:ℚ)],![(1983678693/4194304000:ℚ), (3755711203/8388608000:ℚ), (665539411/8388608000:ℚ)]⟩], ![⟨![(2/33:ℚ), (329/720:ℚ), (3821/7920:ℚ), (0:ℚ)],![(3821/7920:ℚ), (329/720:ℚ), (2/33:ℚ)]⟩, ⟨![(3/50:ℚ), (3619/8000:ℚ), (3821/8000:ℚ), (1/100:ℚ)],![(3986617501/8388608000:ℚ), (477009773/1048576000:ℚ), (117182463/1677721600:ℚ)]⟩]]

private theorem complete : ∀ tags ∈ boxWeightPatterns lower upper,
    let t := fun i => tags i (Finset.mem_univ i)
    let v := optionWeight 1 t
    WeightOptionPins lower upper t v → rationalSortedWeightBox lower upper 1 v →
      ∃ i,normalized i=v := by decide +kernel

private theorem profile_weights (i : Fin 4) (e : Fin 2) (j : Fin 4) :
    (profiles i e).weights j=reversedZeroWeight (normalized i) (if e=0 then 0 else 1/100) j := by
  fin_cases i <;> fin_cases e <;> fin_cases j <;> decide +kernel

theorem budget (charts : ExplicitZeroCharts criticalQ profiles) {u : Fin 4 → ℝ} {e : ℝ}
    (hu : u ∈ sortedWeightBox (fun j => (lower j:ℝ)) (fun j => (upper j:ℝ)) (1:ℚ))
    (h₀ : 0≤e) (h₁ : e≤1/100) : ScalarBudget criticalQ (sortedZeroWeight u e) 1 := by
  obtain ⟨m,hm,hSum,hU⟩ := sortedWeightBox_profile_mix normalized
    (boxWeightPatterns_complete normalized complete) hu
  have hq : 0<criticalQ := (by norm_num : (0:ℝ)<((780239/492276:ℚ):ℝ)).trans_le
    criticalQ_tight_rational_bounds.1
  have nonneg : ∀ i k j,0≤(profiles i k).coefficients j := by decide +kernel
  have cap : ∀ i k,(∑ j,(profiles i k).coefficients j)≤1 := by decide +kernel
  have capR (i : Fin 4) (k : Fin 2) : (∑ j,((profiles i k).coefficients j:ℝ))≤1 := by
    exact_mod_cast cap i k
  apply explicitZero_of_profile_mix hq (E:=1/100) (by norm_num) h₀ h₁ normalized profiles
    (λ i j => ?_) (λ i j => ?_) m hm hSum (fun j => (hU j).symm) nonneg capR charts
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 0 j)
    simpa only [if_pos (show (0:Fin 2)=0 from rfl),ite_true,reversedZeroWeight_cast,Rat.cast_zero] using h
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 1 j)
    simpa only [if_neg (show (1:Fin 2)≠0 by decide),reversedZeroWeight_cast,Rat.cast_div,Rat.cast_ofNat,
      Rat.cast_one] using h


end HlawkaExplicitHighZeroBox10101100
end

section
open Set HlawkaSchatten.Threshold
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

namespace HlawkaExplicitHighZeroBox10101101

def lower : Fin 4 → ℚ := ![(749/1584:ℚ), (329/720:ℚ), (2/33:ℚ), (0:ℚ)]
def upper : Fin 4 → ℚ := ![(3821/7920:ℚ), (1/2:ℚ), (367/3960:ℚ), (0:ℚ)]
def normalized : Fin 3 → Fin 4 → ℚ := ![![(749/1584:ℚ), (329/720:ℚ), (139/1980:ℚ), (0:ℚ)], ![(749/1584:ℚ), (739/1584:ℚ), (2/33:ℚ), (0:ℚ)], ![(3821/7920:ℚ), (329/720:ℚ), (2/33:ℚ), (0:ℚ)]]
def profiles : Fin 3 → Fin 2 → RayProfile := ![![⟨![(139/1980:ℚ), (329/720:ℚ), (749/1584:ℚ), (0:ℚ)],![(749/1584:ℚ), (329/720:ℚ), (139/1980:ℚ)]⟩, ⟨![(139/2000:ℚ), (3619/8000:ℚ), (749/1600:ℚ), (1/100:ℚ)],![(783564807/1677721600:ℚ), (3805216919/8388608000:ℚ), (332783523/4194304000:ℚ)]⟩], ![⟨![(2/33:ℚ), (739/1584:ℚ), (749/1584:ℚ), (0:ℚ)],![(749/1584:ℚ), (739/1584:ℚ), (2/33:ℚ)]⟩, ⟨![(3/50:ℚ), (739/1600:ℚ), (749/1600:ℚ), (1/100:ℚ)],![(783090579/1677721600:ℚ), (48590197/104857600:ℚ), (117187869/1677721600:ℚ)]⟩], ![⟨![(2/33:ℚ), (329/720:ℚ), (3821/7920:ℚ), (0:ℚ)],![(3821/7920:ℚ), (329/720:ℚ), (2/33:ℚ)]⟩, ⟨![(3/50:ℚ), (3619/8000:ℚ), (3821/8000:ℚ), (1/100:ℚ)],![(997841699/2097152000:ℚ), (476412733/1048576000:ℚ), (29296967/419430400:ℚ)]⟩]]

private theorem complete : ∀ tags ∈ boxWeightPatterns lower upper,
    let t := fun i => tags i (Finset.mem_univ i)
    let v := optionWeight 1 t
    WeightOptionPins lower upper t v → rationalSortedWeightBox lower upper 1 v →
      ∃ i,normalized i=v := by decide +kernel

private theorem profile_weights (i : Fin 3) (e : Fin 2) (j : Fin 4) :
    (profiles i e).weights j=reversedZeroWeight (normalized i) (if e=0 then 0 else 1/100) j := by
  fin_cases i <;> fin_cases e <;> fin_cases j <;> decide +kernel

theorem budget (charts : ExplicitZeroCharts criticalQ profiles) {u : Fin 4 → ℝ} {e : ℝ}
    (hu : u ∈ sortedWeightBox (fun j => (lower j:ℝ)) (fun j => (upper j:ℝ)) (1:ℚ))
    (h₀ : 0≤e) (h₁ : e≤1/100) : ScalarBudget criticalQ (sortedZeroWeight u e) 1 := by
  obtain ⟨m,hm,hSum,hU⟩ := sortedWeightBox_profile_mix normalized
    (boxWeightPatterns_complete normalized complete) hu
  have hq : 0<criticalQ := (by norm_num : (0:ℝ)<((780239/492276:ℚ):ℝ)).trans_le
    criticalQ_tight_rational_bounds.1
  have nonneg : ∀ i k j,0≤(profiles i k).coefficients j := by decide +kernel
  have cap : ∀ i k,(∑ j,(profiles i k).coefficients j)≤1 := by decide +kernel
  have capR (i : Fin 3) (k : Fin 2) : (∑ j,((profiles i k).coefficients j:ℝ))≤1 := by
    exact_mod_cast cap i k
  apply explicitZero_of_profile_mix hq (E:=1/100) (by norm_num) h₀ h₁ normalized profiles
    (λ i j => ?_) (λ i j => ?_) m hm hSum (fun j => (hU j).symm) nonneg capR charts
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 0 j)
    simpa only [if_pos (show (0:Fin 2)=0 from rfl),ite_true,reversedZeroWeight_cast,Rat.cast_zero] using h
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 1 j)
    simpa only [if_neg (show (1:Fin 2)≠0 by decide),reversedZeroWeight_cast,Rat.cast_div,Rat.cast_ofNat,
      Rat.cast_one] using h


end HlawkaExplicitHighZeroBox10101101
end

section
open Set HlawkaSchatten.Threshold
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

namespace HlawkaExplicitHighZeroBox10101110

def lower : Fin 4 → ℚ := ![(3821/7920:ℚ), (1181/2640:ℚ), (2/33:ℚ), (0:ℚ)]
def upper : Fin 4 → ℚ := ![(3859/7920:ℚ), (1/2:ℚ), (367/3960:ℚ), (0:ℚ)]
def normalized : Fin 4 → Fin 4 → ℚ := ![![(3821/7920:ℚ), (1181/2640:ℚ), (139/1980:ℚ), (0:ℚ)], ![(3821/7920:ℚ), (329/720:ℚ), (2/33:ℚ), (0:ℚ)], ![(3859/7920:ℚ), (1181/2640:ℚ), (259/3960:ℚ), (0:ℚ)], ![(3859/7920:ℚ), (3581/7920:ℚ), (2/33:ℚ), (0:ℚ)]]
def profiles : Fin 4 → Fin 2 → RayProfile := ![![⟨![(139/1980:ℚ), (1181/2640:ℚ), (3821/7920:ℚ), (0:ℚ)],![(3821/7920:ℚ), (1181/2640:ℚ), (139/1980:ℚ)]⟩, ⟨![(139/2000:ℚ), (3543/8000:ℚ), (3821/8000:ℚ), (1/100:ℚ)],![(3980134131/8388608000:ℚ), (3742997933/8388608000:ℚ), (20796123/262144000:ℚ)]⟩], ![⟨![(2/33:ℚ), (329/720:ℚ), (3821/7920:ℚ), (0:ℚ)],![(3821/7920:ℚ), (329/720:ℚ), (2/33:ℚ)]⟩, ⟨![(3/50:ℚ), (3619/8000:ℚ), (3821/8000:ℚ), (1/100:ℚ)],![(3980245521/8388608000:ℚ), (3822521829/8388608000:ℚ), (11716813/167772160:ℚ)]⟩], ![⟨![(259/3960:ℚ), (1181/2640:ℚ), (3859/7920:ℚ), (0:ℚ)],![(3859/7920:ℚ), (1181/2640:ℚ), (259/3960:ℚ)]⟩, ⟨![(259/4000:ℚ), (3543/8000:ℚ), (3859/8000:ℚ), (1/100:ℚ)],![(1002064191/2097152000:ℚ), (3754690473/8388608000:ℚ), (625660763/8388608000:ℚ)]⟩], ![⟨![(2/33:ℚ), (3581/7920:ℚ), (3859/7920:ℚ), (0:ℚ)],![(3859/7920:ℚ), (3581/7920:ℚ), (2/33:ℚ)]⟩, ⟨![(3/50:ℚ), (3581/8000:ℚ), (3859/8000:ℚ), (1/100:ℚ)],![(4020089069/8388608000:ℚ), (1891339023/4194304000:ℚ), (117168177/1677721600:ℚ)]⟩]]

private theorem complete : ∀ tags ∈ boxWeightPatterns lower upper,
    let t := fun i => tags i (Finset.mem_univ i)
    let v := optionWeight 1 t
    WeightOptionPins lower upper t v → rationalSortedWeightBox lower upper 1 v →
      ∃ i,normalized i=v := by decide +kernel

private theorem profile_weights (i : Fin 4) (e : Fin 2) (j : Fin 4) :
    (profiles i e).weights j=reversedZeroWeight (normalized i) (if e=0 then 0 else 1/100) j := by
  fin_cases i <;> fin_cases e <;> fin_cases j <;> decide +kernel

theorem budget (charts : ExplicitZeroCharts criticalQ profiles) {u : Fin 4 → ℝ} {e : ℝ}
    (hu : u ∈ sortedWeightBox (fun j => (lower j:ℝ)) (fun j => (upper j:ℝ)) (1:ℚ))
    (h₀ : 0≤e) (h₁ : e≤1/100) : ScalarBudget criticalQ (sortedZeroWeight u e) 1 := by
  obtain ⟨m,hm,hSum,hU⟩ := sortedWeightBox_profile_mix normalized
    (boxWeightPatterns_complete normalized complete) hu
  have hq : 0<criticalQ := (by norm_num : (0:ℝ)<((780239/492276:ℚ):ℝ)).trans_le
    criticalQ_tight_rational_bounds.1
  have nonneg : ∀ i k j,0≤(profiles i k).coefficients j := by decide +kernel
  have cap : ∀ i k,(∑ j,(profiles i k).coefficients j)≤1 := by decide +kernel
  have capR (i : Fin 4) (k : Fin 2) : (∑ j,((profiles i k).coefficients j:ℝ))≤1 := by
    exact_mod_cast cap i k
  apply explicitZero_of_profile_mix hq (E:=1/100) (by norm_num) h₀ h₁ normalized profiles
    (λ i j => ?_) (λ i j => ?_) m hm hSum (fun j => (hU j).symm) nonneg capR charts
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 0 j)
    simpa only [if_pos (show (0:Fin 2)=0 from rfl),ite_true,reversedZeroWeight_cast,Rat.cast_zero] using h
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 1 j)
    simpa only [if_neg (show (1:Fin 2)≠0 by decide),reversedZeroWeight_cast,Rat.cast_div,Rat.cast_ofNat,
      Rat.cast_one] using h


end HlawkaExplicitHighZeroBox10101110
end

section
open Set HlawkaSchatten.Threshold
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

namespace HlawkaExplicitHighZeroBox10101111

def lower : Fin 4 → ℚ := ![(3859/7920:ℚ), (1181/2640:ℚ), (2/33:ℚ), (0:ℚ)]
def upper : Fin 4 → ℚ := ![(49/99:ℚ), (1/2:ℚ), (367/3960:ℚ), (0:ℚ)]
def normalized : Fin 3 → Fin 4 → ℚ := ![![(3859/7920:ℚ), (1181/2640:ℚ), (259/3960:ℚ), (0:ℚ)], ![(3859/7920:ℚ), (3581/7920:ℚ), (2/33:ℚ), (0:ℚ)], ![(433/880:ℚ), (1181/2640:ℚ), (2/33:ℚ), (0:ℚ)]]
def profiles : Fin 3 → Fin 2 → RayProfile := ![![⟨![(259/3960:ℚ), (1181/2640:ℚ), (3859/7920:ℚ), (0:ℚ)],![(3859/7920:ℚ), (1181/2640:ℚ), (259/3960:ℚ)]⟩, ⟨![(259/4000:ℚ), (3543/8000:ℚ), (3859/8000:ℚ), (1/100:ℚ)],![(4007337509/8388608000:ℚ), (3755753653/8388608000:ℚ), (312758419/4194304000:ℚ)]⟩], ![⟨![(2/33:ℚ), (3581/7920:ℚ), (3859/7920:ℚ), (0:ℚ)],![(3859/7920:ℚ), (3581/7920:ℚ), (2/33:ℚ)]⟩, ⟨![(3/50:ℚ), (3581/8000:ℚ), (3859/8000:ℚ), (1/100:ℚ)],![(1002374361/2097152000:ℚ), (3793431041/8388608000:ℚ), (117135903/1677721600:ℚ)]⟩], ![⟨![(2/33:ℚ), (1181/2640:ℚ), (433/880:ℚ), (0:ℚ)],![(433/880:ℚ), (1181/2640:ℚ), (2/33:ℚ)]⟩, ⟨![(3/50:ℚ), (3543/8000:ℚ), (3897/8000:ℚ), (1/100:ℚ)],![(4051225827/8388608000:ℚ), (3751702563/8388608000:ℚ), (58567961/838860800:ℚ)]⟩]]

private theorem complete : ∀ tags ∈ boxWeightPatterns lower upper,
    let t := fun i => tags i (Finset.mem_univ i)
    let v := optionWeight 1 t
    WeightOptionPins lower upper t v → rationalSortedWeightBox lower upper 1 v →
      ∃ i,normalized i=v := by decide +kernel

private theorem profile_weights (i : Fin 3) (e : Fin 2) (j : Fin 4) :
    (profiles i e).weights j=reversedZeroWeight (normalized i) (if e=0 then 0 else 1/100) j := by
  fin_cases i <;> fin_cases e <;> fin_cases j <;> decide +kernel

theorem budget (charts : ExplicitZeroCharts criticalQ profiles) {u : Fin 4 → ℝ} {e : ℝ}
    (hu : u ∈ sortedWeightBox (fun j => (lower j:ℝ)) (fun j => (upper j:ℝ)) (1:ℚ))
    (h₀ : 0≤e) (h₁ : e≤1/100) : ScalarBudget criticalQ (sortedZeroWeight u e) 1 := by
  obtain ⟨m,hm,hSum,hU⟩ := sortedWeightBox_profile_mix normalized
    (boxWeightPatterns_complete normalized complete) hu
  have hq : 0<criticalQ := (by norm_num : (0:ℝ)<((780239/492276:ℚ):ℝ)).trans_le
    criticalQ_tight_rational_bounds.1
  have nonneg : ∀ i k j,0≤(profiles i k).coefficients j := by decide +kernel
  have cap : ∀ i k,(∑ j,(profiles i k).coefficients j)≤1 := by decide +kernel
  have capR (i : Fin 3) (k : Fin 2) : (∑ j,((profiles i k).coefficients j:ℝ))≤1 := by
    exact_mod_cast cap i k
  apply explicitZero_of_profile_mix hq (E:=1/100) (by norm_num) h₀ h₁ normalized profiles
    (λ i j => ?_) (λ i j => ?_) m hm hSum (fun j => (hU j).symm) nonneg capR charts
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 0 j)
    simpa only [if_pos (show (0:Fin 2)=0 from rfl),ite_true,reversedZeroWeight_cast,Rat.cast_zero] using h
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 1 j)
    simpa only [if_neg (show (1:Fin 2)≠0 by decide),reversedZeroWeight_cast,Rat.cast_div,Rat.cast_ofNat,
      Rat.cast_one] using h


end HlawkaExplicitHighZeroBox10101111
end

section
open Set HlawkaSchatten.Threshold
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

namespace HlawkaExplicitHighZeroBox1011

def lower : Fin 4 → ℚ := ![(9/20:ℚ), (17/40:ℚ), (367/3960:ℚ), (0:ℚ)]
def upper : Fin 4 → ℚ := ![(49/99:ℚ), (1/2:ℚ), (247/1980:ℚ), (0:ℚ)]
def normalized : Fin 5 → Fin 4 → ℚ := ![![(9/20:ℚ), (421/990:ℚ), (247/1980:ℚ), (0:ℚ)], ![(9/20:ℚ), (9/20:ℚ), (1/10:ℚ), (0:ℚ)], ![(1783/3960:ℚ), (17/40:ℚ), (247/1980:ℚ), (0:ℚ)], ![(3593/7920:ℚ), (3593/7920:ℚ), (367/3960:ℚ), (0:ℚ)], ![(191/396:ℚ), (17/40:ℚ), (367/3960:ℚ), (0:ℚ)]]
def profiles : Fin 5 → Fin 2 → RayProfile := ![![⟨![(247/1980:ℚ), (421/990:ℚ), (9/20:ℚ), (0:ℚ)],![(9/20:ℚ), (421/990:ℚ), (247/1980:ℚ)]⟩, ⟨![(247/2000:ℚ), (421/1000:ℚ), (891/2000:ℚ), (1/100:ℚ)],![(3719587329/8388608000:ℚ), (1777070519/4194304000:ℚ), (1114879633/8388608000:ℚ)]⟩], ![⟨![(1/10:ℚ), (9/20:ℚ), (9/20:ℚ), (0:ℚ)],![(9/20:ℚ), (9/20:ℚ), (1/10:ℚ)]⟩, ⟨![(99/1000:ℚ), (891/2000:ℚ), (891/2000:ℚ), (1/100:ℚ)],![(1859797497/4194304000:ℚ), (3759655069/8388608000:ℚ), (909357937/8388608000:ℚ)]⟩], ![⟨![(247/1980:ℚ), (17/40:ℚ), (1783/3960:ℚ), (0:ℚ)],![(1783/3960:ℚ), (17/40:ℚ), (247/1980:ℚ)]⟩, ⟨![(247/2000:ℚ), (1683/4000:ℚ), (1783/4000:ℚ), (1/100:ℚ)],![(465210407/1048576000:ℚ), (3552044981/8388608000:ℚ), (1114879763/8388608000:ℚ)]⟩], ![⟨![(367/3960:ℚ), (3593/7920:ℚ), (3593/7920:ℚ), (0:ℚ)],![(3593/7920:ℚ), (3593/7920:ℚ), (367/3960:ℚ)]⟩, ⟨![(367/4000:ℚ), (3593/8000:ℚ), (3593/8000:ℚ), (1/100:ℚ)],![(1874924979/4194304000:ℚ), (3790215093/8388608000:ℚ), (848542949/8388608000:ℚ)]⟩], ![⟨![(367/3960:ℚ), (17/40:ℚ), (191/396:ℚ), (0:ℚ)],![(191/396:ℚ), (17/40:ℚ), (367/3960:ℚ)]⟩, ⟨![(367/4000:ℚ), (1683/4000:ℚ), (191/400:ℚ), (1/100:ℚ)],![(398027719/838860800:ℚ), (3559694561/8388608000:ℚ), (848636249/8388608000:ℚ)]⟩]]

private theorem complete : ∀ tags ∈ boxWeightPatterns lower upper,
    let t := fun i => tags i (Finset.mem_univ i)
    let v := optionWeight 1 t
    WeightOptionPins lower upper t v → rationalSortedWeightBox lower upper 1 v →
      ∃ i,normalized i=v := by decide +kernel

private theorem profile_weights (i : Fin 5) (e : Fin 2) (j : Fin 4) :
    (profiles i e).weights j=reversedZeroWeight (normalized i) (if e=0 then 0 else 1/100) j := by
  fin_cases i <;> fin_cases e <;> fin_cases j <;> decide +kernel

theorem budget (charts : ExplicitZeroCharts criticalQ profiles) {u : Fin 4 → ℝ} {e : ℝ}
    (hu : u ∈ sortedWeightBox (fun j => (lower j:ℝ)) (fun j => (upper j:ℝ)) (1:ℚ))
    (h₀ : 0≤e) (h₁ : e≤1/100) : ScalarBudget criticalQ (sortedZeroWeight u e) 1 := by
  obtain ⟨m,hm,hSum,hU⟩ := sortedWeightBox_profile_mix normalized
    (boxWeightPatterns_complete normalized complete) hu
  have hq : 0<criticalQ := (by norm_num : (0:ℝ)<((780239/492276:ℚ):ℝ)).trans_le
    criticalQ_tight_rational_bounds.1
  have nonneg : ∀ i k j,0≤(profiles i k).coefficients j := by decide +kernel
  have cap : ∀ i k,(∑ j,(profiles i k).coefficients j)≤1 := by decide +kernel
  have capR (i : Fin 5) (k : Fin 2) : (∑ j,((profiles i k).coefficients j:ℝ))≤1 := by
    exact_mod_cast cap i k
  apply explicitZero_of_profile_mix hq (E:=1/100) (by norm_num) h₀ h₁ normalized profiles
    (λ i j => ?_) (λ i j => ?_) m hm hSum (fun j => (hU j).symm) nonneg capR charts
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 0 j)
    simpa only [if_pos (show (0:Fin 2)=0 from rfl),ite_true,reversedZeroWeight_cast,Rat.cast_zero] using h
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 1 j)
    simpa only [if_neg (show (1:Fin 2)≠0 by decide),reversedZeroWeight_cast,Rat.cast_div,Rat.cast_ofNat,
      Rat.cast_one] using h


end HlawkaExplicitHighZeroBox1011
end

section
open Set HlawkaSchatten.Threshold
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

namespace HlawkaExplicitHighZeroBox11000

def lower : Fin 4 → ℚ := ![(9/20:ℚ), (13/36:ℚ), (247/1980:ℚ), (0:ℚ)]
def upper : Fin 4 → ℚ := ![(1871/3960:ℚ), (173/440:ℚ), (69/440:ℚ), (0:ℚ)]
def normalized : Fin 3 → Fin 4 → ℚ := ![![(9/20:ℚ), (173/440:ℚ), (69/440:ℚ), (0:ℚ)], ![(1871/3960:ℚ), (367/990:ℚ), (69/440:ℚ), (0:ℚ)], ![(1871/3960:ℚ), (173/440:ℚ), (133/990:ℚ), (0:ℚ)]]
def profiles : Fin 3 → Fin 2 → RayProfile := ![![⟨![(69/440:ℚ), (173/440:ℚ), (9/20:ℚ), (0:ℚ)],![(9/20:ℚ), (173/440:ℚ), (69/440:ℚ)]⟩, ⟨![(621/4000:ℚ), (1557/4000:ℚ), (891/2000:ℚ), (1/100:ℚ)],![(2570128394551/5808000000000:ℚ), (50211045713647/127776000000000:ℚ), (21022129606231/127776000000000:ℚ)]⟩], ![⟨![(69/440:ℚ), (367/990:ℚ), (1871/3960:ℚ), (0:ℚ)],![(1871/3960:ℚ), (367/990:ℚ), (69/440:ℚ)]⟩, ⟨![(621/4000:ℚ), (367/1000:ℚ), (1871/4000:ℚ), (1/100:ℚ)],![(531152530375451/1149984000000000:ℚ), (35760327525029/95832000000000:ℚ), (189707539324201/1149984000000000:ℚ)]⟩], ![⟨![(133/990:ℚ), (173/440:ℚ), (1871/3960:ℚ), (0:ℚ)],![(1871/3960:ℚ), (173/440:ℚ), (133/990:ℚ)]⟩, ⟨![(133/1000:ℚ), (1557/4000:ℚ), (1871/4000:ℚ), (1/100:ℚ)],![(532301084858579/1149984000000000:ℚ), (453556338774073/1149984000000000:ℚ), (13677214697279/95832000000000:ℚ)]⟩]]

private theorem complete : ∀ tags ∈ boxWeightPatterns lower upper,
    let t := fun i => tags i (Finset.mem_univ i)
    let v := optionWeight 1 t
    WeightOptionPins lower upper t v → rationalSortedWeightBox lower upper 1 v →
      ∃ i,normalized i=v := by decide +kernel

private theorem profile_weights (i : Fin 3) (e : Fin 2) (j : Fin 4) :
    (profiles i e).weights j=reversedZeroWeight (normalized i) (if e=0 then 0 else 1/100) j := by
  fin_cases i <;> fin_cases e <;> fin_cases j <;> decide +kernel

theorem budget (charts : ExplicitZeroCharts criticalQ profiles) {u : Fin 4 → ℝ} {e : ℝ}
    (hu : u ∈ sortedWeightBox (fun j => (lower j:ℝ)) (fun j => (upper j:ℝ)) (1:ℚ))
    (h₀ : 0≤e) (h₁ : e≤1/100) : ScalarBudget criticalQ (sortedZeroWeight u e) 1 := by
  obtain ⟨m,hm,hSum,hU⟩ := sortedWeightBox_profile_mix normalized
    (boxWeightPatterns_complete normalized complete) hu
  have hq : 0<criticalQ := (by norm_num : (0:ℝ)<((780239/492276:ℚ):ℝ)).trans_le
    criticalQ_tight_rational_bounds.1
  have nonneg : ∀ i k j,0≤(profiles i k).coefficients j := by decide +kernel
  have cap : ∀ i k,(∑ j,(profiles i k).coefficients j)≤1 := by decide +kernel
  have capR (i : Fin 3) (k : Fin 2) : (∑ j,((profiles i k).coefficients j:ℝ))≤1 := by
    exact_mod_cast cap i k
  apply explicitZero_of_profile_mix hq (E:=1/100) (by norm_num) h₀ h₁ normalized profiles
    (λ i j => ?_) (λ i j => ?_) m hm hSum (fun j => (hU j).symm) nonneg capR charts
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 0 j)
    simpa only [if_pos (show (0:Fin 2)=0 from rfl),ite_true,reversedZeroWeight_cast,Rat.cast_zero] using h
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 1 j)
    simpa only [if_neg (show (1:Fin 2)≠0 by decide),reversedZeroWeight_cast,Rat.cast_div,Rat.cast_ofNat,
      Rat.cast_one] using h


end HlawkaExplicitHighZeroBox11000
end

section
open Set HlawkaSchatten.Threshold
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

namespace HlawkaExplicitHighZeroBox11001000

def lower : Fin 4 → ℚ := ![(1871/3960:ℚ), (13/36:ℚ), (247/1980:ℚ), (0:ℚ)]
def upper : Fin 4 → ℚ := ![(15451/31680:ℚ), (2987/7920:ℚ), (41/288:ℚ), (0:ℚ)]
def normalized : Fin 3 → Fin 4 → ℚ := ![![(2537/5280:ℚ), (2987/7920:ℚ), (41/288:ℚ), (0:ℚ)], ![(15451/31680:ℚ), (11719/31680:ℚ), (41/288:ℚ), (0:ℚ)], ![(15451/31680:ℚ), (2987/7920:ℚ), (1427/10560:ℚ), (0:ℚ)]]
def profiles : Fin 3 → Fin 2 → RayProfile := ![![⟨![(41/288:ℚ), (2987/7920:ℚ), (2537/5280:ℚ), (0:ℚ)],![(2537/5280:ℚ), (2987/7920:ℚ), (41/288:ℚ)]⟩, ⟨![(451/3200:ℚ), (2987/8000:ℚ), (7611/16000:ℚ), (1/100:ℚ)],![(3941827953/8388608000:ℚ), (797565953/2097152000:ℚ), (251303247/1677721600:ℚ)]⟩], ![⟨![(41/288:ℚ), (11719/31680:ℚ), (15451/31680:ℚ), (0:ℚ)],![(15451/31680:ℚ), (11719/31680:ℚ), (41/288:ℚ)]⟩, ⟨![(451/3200:ℚ), (11719/32000:ℚ), (15451/32000:ℚ), (1/100:ℚ)],![(2002933437/4194304000:ℚ), (3126155031/8388608000:ℚ), (251317219/1677721600:ℚ)]⟩], ![⟨![(1427/10560:ℚ), (2987/7920:ℚ), (15451/31680:ℚ), (0:ℚ)],![(15451/31680:ℚ), (2987/7920:ℚ), (1427/10560:ℚ)]⟩, ⟨![(4281/32000:ℚ), (2987/8000:ℚ), (15451/32000:ℚ), (1/100:ℚ)],![(2004147747/4194304000:ℚ), (1591162461/4194304000:ℚ), (4679639/32768000:ℚ)]⟩]]

private theorem complete : ∀ tags ∈ boxWeightPatterns lower upper,
    let t := fun i => tags i (Finset.mem_univ i)
    let v := optionWeight 1 t
    WeightOptionPins lower upper t v → rationalSortedWeightBox lower upper 1 v →
      ∃ i,normalized i=v := by decide +kernel

private theorem profile_weights (i : Fin 3) (e : Fin 2) (j : Fin 4) :
    (profiles i e).weights j=reversedZeroWeight (normalized i) (if e=0 then 0 else 1/100) j := by
  fin_cases i <;> fin_cases e <;> fin_cases j <;> decide +kernel

theorem budget (charts : ExplicitZeroCharts criticalQ profiles) {u : Fin 4 → ℝ} {e : ℝ}
    (hu : u ∈ sortedWeightBox (fun j => (lower j:ℝ)) (fun j => (upper j:ℝ)) (1:ℚ))
    (h₀ : 0≤e) (h₁ : e≤1/100) : ScalarBudget criticalQ (sortedZeroWeight u e) 1 := by
  obtain ⟨m,hm,hSum,hU⟩ := sortedWeightBox_profile_mix normalized
    (boxWeightPatterns_complete normalized complete) hu
  have hq : 0<criticalQ := (by norm_num : (0:ℝ)<((780239/492276:ℚ):ℝ)).trans_le
    criticalQ_tight_rational_bounds.1
  have nonneg : ∀ i k j,0≤(profiles i k).coefficients j := by decide +kernel
  have cap : ∀ i k,(∑ j,(profiles i k).coefficients j)≤1 := by decide +kernel
  have capR (i : Fin 3) (k : Fin 2) : (∑ j,((profiles i k).coefficients j:ℝ))≤1 := by
    exact_mod_cast cap i k
  apply explicitZero_of_profile_mix hq (E:=1/100) (by norm_num) h₀ h₁ normalized profiles
    (λ i j => ?_) (λ i j => ?_) m hm hSum (fun j => (hU j).symm) nonneg capR charts
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 0 j)
    simpa only [if_pos (show (0:Fin 2)=0 from rfl),ite_true,reversedZeroWeight_cast,Rat.cast_zero] using h
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 1 j)
    simpa only [if_neg (show (1:Fin 2)≠0 by decide),reversedZeroWeight_cast,Rat.cast_div,Rat.cast_ofNat,
      Rat.cast_one] using h


end HlawkaExplicitHighZeroBox11001000
end

section
open Set HlawkaSchatten.Threshold
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

namespace HlawkaExplicitHighZeroBox11001001

def lower : Fin 4 → ℚ := ![(15451/31680:ℚ), (13/36:ℚ), (247/1980:ℚ), (0:ℚ)]
def upper : Fin 4 → ℚ := ![(49/99:ℚ), (2987/7920:ℚ), (41/288:ℚ), (0:ℚ)]
def normalized : Fin 4 → Fin 4 → ℚ := ![![(15451/31680:ℚ), (11719/31680:ℚ), (41/288:ℚ), (0:ℚ)], ![(15451/31680:ℚ), (2987/7920:ℚ), (1427/10560:ℚ), (0:ℚ)], ![(49/99:ℚ), (383/1056:ℚ), (41/288:ℚ), (0:ℚ)], ![(49/99:ℚ), (2987/7920:ℚ), (1013/7920:ℚ), (0:ℚ)]]
def profiles : Fin 4 → Fin 2 → RayProfile := ![![⟨![(41/288:ℚ), (11719/31680:ℚ), (15451/31680:ℚ), (0:ℚ)],![(15451/31680:ℚ), (11719/31680:ℚ), (41/288:ℚ)]⟩, ⟨![(451/3200:ℚ), (11719/32000:ℚ), (15451/32000:ℚ), (1/100:ℚ)],![(3999944889/8388608000:ℚ), (782582789/2097152000:ℚ), (251666391/1677721600:ℚ)]⟩], ![⟨![(1427/10560:ℚ), (2987/7920:ℚ), (15451/31680:ℚ), (0:ℚ)],![(15451/31680:ℚ), (2987/7920:ℚ), (1427/10560:ℚ)]⟩, ⟨![(4281/32000:ℚ), (2987/8000:ℚ), (15451/32000:ℚ), (1/100:ℚ)],![(999999161/2097152000:ℚ), (3190309647/8388608000:ℚ), (1198301709/8388608000:ℚ)]⟩], ![⟨![(41/288:ℚ), (383/1056:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (383/1056:ℚ), (41/288:ℚ)]⟩, ⟨![(451/3200:ℚ), (1149/3200:ℚ), (49/100:ℚ), (1/100:ℚ)],![(812486039/1677721600:ℚ), (306788097/838860800:ℚ), (251659367/1677721600:ℚ)]⟩], ![⟨![(1013/7920:ℚ), (2987/7920:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (2987/7920:ℚ), (1013/7920:ℚ)]⟩, ⟨![(1013/8000:ℚ), (2987/8000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(203133563/419430400:ℚ), (3187625077/8388608000:ℚ), (1138311663/8388608000:ℚ)]⟩]]

private theorem complete : ∀ tags ∈ boxWeightPatterns lower upper,
    let t := fun i => tags i (Finset.mem_univ i)
    let v := optionWeight 1 t
    WeightOptionPins lower upper t v → rationalSortedWeightBox lower upper 1 v →
      ∃ i,normalized i=v := by decide +kernel

private theorem profile_weights (i : Fin 4) (e : Fin 2) (j : Fin 4) :
    (profiles i e).weights j=reversedZeroWeight (normalized i) (if e=0 then 0 else 1/100) j := by
  fin_cases i <;> fin_cases e <;> fin_cases j <;> decide +kernel

theorem budget (charts : ExplicitZeroCharts criticalQ profiles) {u : Fin 4 → ℝ} {e : ℝ}
    (hu : u ∈ sortedWeightBox (fun j => (lower j:ℝ)) (fun j => (upper j:ℝ)) (1:ℚ))
    (h₀ : 0≤e) (h₁ : e≤1/100) : ScalarBudget criticalQ (sortedZeroWeight u e) 1 := by
  obtain ⟨m,hm,hSum,hU⟩ := sortedWeightBox_profile_mix normalized
    (boxWeightPatterns_complete normalized complete) hu
  have hq : 0<criticalQ := (by norm_num : (0:ℝ)<((780239/492276:ℚ):ℝ)).trans_le
    criticalQ_tight_rational_bounds.1
  have nonneg : ∀ i k j,0≤(profiles i k).coefficients j := by decide +kernel
  have cap : ∀ i k,(∑ j,(profiles i k).coefficients j)≤1 := by decide +kernel
  have capR (i : Fin 4) (k : Fin 2) : (∑ j,((profiles i k).coefficients j:ℝ))≤1 := by
    exact_mod_cast cap i k
  apply explicitZero_of_profile_mix hq (E:=1/100) (by norm_num) h₀ h₁ normalized profiles
    (λ i j => ?_) (λ i j => ?_) m hm hSum (fun j => (hU j).symm) nonneg capR charts
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 0 j)
    simpa only [if_pos (show (0:Fin 2)=0 from rfl),ite_true,reversedZeroWeight_cast,Rat.cast_zero] using h
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 1 j)
    simpa only [if_neg (show (1:Fin 2)≠0 by decide),reversedZeroWeight_cast,Rat.cast_div,Rat.cast_ofNat,
      Rat.cast_one] using h


end HlawkaExplicitHighZeroBox11001001
end

section
open Set HlawkaSchatten.Threshold
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

namespace HlawkaExplicitHighZeroBox11001010

def lower : Fin 4 → ℚ := ![(1871/3960:ℚ), (13/36:ℚ), (41/288:ℚ), (0:ℚ)]
def upper : Fin 4 → ℚ := ![(1277/2640:ℚ), (2987/7920:ℚ), (69/440:ℚ), (0:ℚ)]
def normalized : Fin 6 → Fin 4 → ℚ := ![![(1871/3960:ℚ), (367/990:ℚ), (69/440:ℚ), (0:ℚ)], ![(1871/3960:ℚ), (2987/7920:ℚ), (397/2640:ℚ), (0:ℚ)], ![(2537/5280:ℚ), (2987/7920:ℚ), (41/288:ℚ), (0:ℚ)], ![(1909/3960:ℚ), (13/36:ℚ), (69/440:ℚ), (0:ℚ)], ![(1277/2640:ℚ), (13/36:ℚ), (1229/7920:ℚ), (0:ℚ)], ![(1277/2640:ℚ), (5923/15840:ℚ), (41/288:ℚ), (0:ℚ)]]
def profiles : Fin 6 → Fin 2 → RayProfile := ![![⟨![(69/440:ℚ), (367/990:ℚ), (1871/3960:ℚ), (0:ℚ)],![(1871/3960:ℚ), (367/990:ℚ), (69/440:ℚ)]⟩, ⟨![(621/4000:ℚ), (367/1000:ℚ), (1871/4000:ℚ), (1/100:ℚ)],![(3883027647/8388608000:ℚ), (1564553393/4194304000:ℚ), (1376473567/8388608000:ℚ)]⟩], ![⟨![(397/2640:ℚ), (2987/7920:ℚ), (1871/3960:ℚ), (0:ℚ)],![(1871/3960:ℚ), (2987/7920:ℚ), (397/2640:ℚ)]⟩, ⟨![(1191/8000:ℚ), (2987/8000:ℚ), (1871/4000:ℚ), (1/100:ℚ)],![(3883027557/8388608000:ℚ), (397823029/1048576000:ℚ), (1322996211/8388608000:ℚ)]⟩], ![⟨![(41/288:ℚ), (2987/7920:ℚ), (2537/5280:ℚ), (0:ℚ)],![(2537/5280:ℚ), (2987/7920:ℚ), (41/288:ℚ)]⟩, ⟨![(451/3200:ℚ), (2987/8000:ℚ), (7611/16000:ℚ), (1/100:ℚ)],![(3945336203/8388608000:ℚ), (3186223767/8388608000:ℚ), (125704803/838860800:ℚ)]⟩], ![⟨![(69/440:ℚ), (13/36:ℚ), (1909/3960:ℚ), (0:ℚ)],![(1909/3960:ℚ), (13/36:ℚ), (69/440:ℚ)]⟩, ⟨![(621/4000:ℚ), (143/400:ℚ), (1909/4000:ℚ), (1/100:ℚ)],![(3962718843/8388608000:ℚ), (19058847/52428800:ℚ), (1376473637/8388608000:ℚ)]⟩], ![⟨![(1229/7920:ℚ), (13/36:ℚ), (1277/2640:ℚ), (0:ℚ)],![(1277/2640:ℚ), (13/36:ℚ), (1229/7920:ℚ)]⟩, ⟨![(1229/8000:ℚ), (143/400:ℚ), (3831/8000:ℚ), (1/100:ℚ)],![(3976297371/8388608000:ℚ), (609892141/1677721600:ℚ), (340712481/2097152000:ℚ)]⟩], ![⟨![(41/288:ℚ), (5923/15840:ℚ), (1277/2640:ℚ), (0:ℚ)],![(1277/2640:ℚ), (5923/15840:ℚ), (41/288:ℚ)]⟩, ⟨![(451/3200:ℚ), (5923/16000:ℚ), (3831/8000:ℚ), (1/100:ℚ)],![(3971115041/8388608000:ℚ), (3160304939/8388608000:ℚ), (62859401/419430400:ℚ)]⟩]]

private theorem complete : ∀ tags ∈ boxWeightPatterns lower upper,
    let t := fun i => tags i (Finset.mem_univ i)
    let v := optionWeight 1 t
    WeightOptionPins lower upper t v → rationalSortedWeightBox lower upper 1 v →
      ∃ i,normalized i=v := by decide +kernel

private theorem profile_weights (i : Fin 6) (e : Fin 2) (j : Fin 4) :
    (profiles i e).weights j=reversedZeroWeight (normalized i) (if e=0 then 0 else 1/100) j := by
  fin_cases i <;> fin_cases e <;> fin_cases j <;> decide +kernel

theorem budget (charts : ExplicitZeroCharts criticalQ profiles) {u : Fin 4 → ℝ} {e : ℝ}
    (hu : u ∈ sortedWeightBox (fun j => (lower j:ℝ)) (fun j => (upper j:ℝ)) (1:ℚ))
    (h₀ : 0≤e) (h₁ : e≤1/100) : ScalarBudget criticalQ (sortedZeroWeight u e) 1 := by
  obtain ⟨m,hm,hSum,hU⟩ := sortedWeightBox_profile_mix normalized
    (boxWeightPatterns_complete normalized complete) hu
  have hq : 0<criticalQ := (by norm_num : (0:ℝ)<((780239/492276:ℚ):ℝ)).trans_le
    criticalQ_tight_rational_bounds.1
  have nonneg : ∀ i k j,0≤(profiles i k).coefficients j := by decide +kernel
  have cap : ∀ i k,(∑ j,(profiles i k).coefficients j)≤1 := by decide +kernel
  have capR (i : Fin 6) (k : Fin 2) : (∑ j,((profiles i k).coefficients j:ℝ))≤1 := by
    exact_mod_cast cap i k
  apply explicitZero_of_profile_mix hq (E:=1/100) (by norm_num) h₀ h₁ normalized profiles
    (λ i j => ?_) (λ i j => ?_) m hm hSum (fun j => (hU j).symm) nonneg capR charts
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 0 j)
    simpa only [if_pos (show (0:Fin 2)=0 from rfl),ite_true,reversedZeroWeight_cast,Rat.cast_zero] using h
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 1 j)
    simpa only [if_neg (show (1:Fin 2)≠0 by decide),reversedZeroWeight_cast,Rat.cast_div,Rat.cast_ofNat,
      Rat.cast_one] using h


end HlawkaExplicitHighZeroBox11001010
end

section
open Set HlawkaSchatten.Threshold
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

namespace HlawkaExplicitHighZeroBox11001011

def lower : Fin 4 → ℚ := ![(1277/2640:ℚ), (13/36:ℚ), (41/288:ℚ), (0:ℚ)]
def upper : Fin 4 → ℚ := ![(49/99:ℚ), (2987/7920:ℚ), (69/440:ℚ), (0:ℚ)]
def normalized : Fin 4 → Fin 4 → ℚ := ![![(1277/2640:ℚ), (13/36:ℚ), (1229/7920:ℚ), (0:ℚ)], ![(1277/2640:ℚ), (5923/15840:ℚ), (41/288:ℚ), (0:ℚ)], ![(49/99:ℚ), (13/36:ℚ), (19/132:ℚ), (0:ℚ)], ![(49/99:ℚ), (383/1056:ℚ), (41/288:ℚ), (0:ℚ)]]
def profiles : Fin 4 → Fin 2 → RayProfile := ![![⟨![(1229/7920:ℚ), (13/36:ℚ), (1277/2640:ℚ), (0:ℚ)],![(1277/2640:ℚ), (13/36:ℚ), (1229/7920:ℚ)]⟩, ⟨![(1229/8000:ℚ), (143/400:ℚ), (3831/8000:ℚ), (1/100:ℚ)],![(3964786881/8388608000:ℚ), (612160819/1677721600:ℚ), (21297141/131072000:ℚ)]⟩], ![⟨![(41/288:ℚ), (5923/15840:ℚ), (1277/2640:ℚ), (0:ℚ)],![(1277/2640:ℚ), (5923/15840:ℚ), (41/288:ℚ)]⟩, ⟨![(451/3200:ℚ), (5923/16000:ℚ), (3831/8000:ℚ), (1/100:ℚ)],![(1984053293/4194304000:ℚ), (3163806569/8388608000:ℚ), (251338969/1677721600:ℚ)]⟩], ![⟨![(19/132:ℚ), (13/36:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (13/36:ℚ), (19/132:ℚ)]⟩, ⟨![(57/400:ℚ), (143/400:ℚ), (49/100:ℚ), (1/100:ℚ)],![(203036449/419430400:ℚ), (122323079/335544320:ℚ), (253960409/1677721600:ℚ)]⟩], ![⟨![(41/288:ℚ), (383/1056:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (383/1056:ℚ), (41/288:ℚ)]⟩, ⟨![(451/3200:ℚ), (1149/3200:ℚ), (49/100:ℚ), (1/100:ℚ)],![(406541103/838860800:ℚ), (76662553/209715200:ℚ), (25133897/167772160:ℚ)]⟩]]

private theorem complete : ∀ tags ∈ boxWeightPatterns lower upper,
    let t := fun i => tags i (Finset.mem_univ i)
    let v := optionWeight 1 t
    WeightOptionPins lower upper t v → rationalSortedWeightBox lower upper 1 v →
      ∃ i,normalized i=v := by decide +kernel

private theorem profile_weights (i : Fin 4) (e : Fin 2) (j : Fin 4) :
    (profiles i e).weights j=reversedZeroWeight (normalized i) (if e=0 then 0 else 1/100) j := by
  fin_cases i <;> fin_cases e <;> fin_cases j <;> decide +kernel

theorem budget (charts : ExplicitZeroCharts criticalQ profiles) {u : Fin 4 → ℝ} {e : ℝ}
    (hu : u ∈ sortedWeightBox (fun j => (lower j:ℝ)) (fun j => (upper j:ℝ)) (1:ℚ))
    (h₀ : 0≤e) (h₁ : e≤1/100) : ScalarBudget criticalQ (sortedZeroWeight u e) 1 := by
  obtain ⟨m,hm,hSum,hU⟩ := sortedWeightBox_profile_mix normalized
    (boxWeightPatterns_complete normalized complete) hu
  have hq : 0<criticalQ := (by norm_num : (0:ℝ)<((780239/492276:ℚ):ℝ)).trans_le
    criticalQ_tight_rational_bounds.1
  have nonneg : ∀ i k j,0≤(profiles i k).coefficients j := by decide +kernel
  have cap : ∀ i k,(∑ j,(profiles i k).coefficients j)≤1 := by decide +kernel
  have capR (i : Fin 4) (k : Fin 2) : (∑ j,((profiles i k).coefficients j:ℝ))≤1 := by
    exact_mod_cast cap i k
  apply explicitZero_of_profile_mix hq (E:=1/100) (by norm_num) h₀ h₁ normalized profiles
    (λ i j => ?_) (λ i j => ?_) m hm hSum (fun j => (hU j).symm) nonneg capR charts
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 0 j)
    simpa only [if_pos (show (0:Fin 2)=0 from rfl),ite_true,reversedZeroWeight_cast,Rat.cast_zero] using h
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 1 j)
    simpa only [if_neg (show (1:Fin 2)≠0 by decide),reversedZeroWeight_cast,Rat.cast_div,Rat.cast_ofNat,
      Rat.cast_one] using h


end HlawkaExplicitHighZeroBox11001011
end

section
open Set HlawkaSchatten.Threshold
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

namespace HlawkaExplicitHighZeroBox11001100

def lower : Fin 4 → ℚ := ![(1871/3960:ℚ), (2987/7920:ℚ), (247/1980:ℚ), (0:ℚ)]
def upper : Fin 4 → ℚ := ![(1277/2640:ℚ), (173/440:ℚ), (2179/15840:ℚ), (0:ℚ)]
def normalized : Fin 5 → Fin 4 → ℚ := ![![(1871/3960:ℚ), (2059/5280:ℚ), (2179/15840:ℚ), (0:ℚ)], ![(1871/3960:ℚ), (173/440:ℚ), (133/990:ℚ), (0:ℚ)], ![(1909/3960:ℚ), (173/440:ℚ), (247/1980:ℚ), (0:ℚ)], ![(1277/2640:ℚ), (5999/15840:ℚ), (2179/15840:ℚ), (0:ℚ)], ![(1277/2640:ℚ), (3101/7920:ℚ), (247/1980:ℚ), (0:ℚ)]]
def profiles : Fin 5 → Fin 2 → RayProfile := ![![⟨![(2179/15840:ℚ), (2059/5280:ℚ), (1871/3960:ℚ), (0:ℚ)],![(1871/3960:ℚ), (2059/5280:ℚ), (2179/15840:ℚ)]⟩, ⟨![(2179/16000:ℚ), (6177/16000:ℚ), (1871/4000:ℚ), (1/100:ℚ)],![(1937395441/4194304000:ℚ), (3295396141/8388608000:ℚ), (1218420977/8388608000:ℚ)]⟩], ![⟨![(133/990:ℚ), (173/440:ℚ), (1871/3960:ℚ), (0:ℚ)],![(1871/3960:ℚ), (173/440:ℚ), (133/990:ℚ)]⟩, ⟨![(133/1000:ℚ), (1557/4000:ℚ), (1871/4000:ℚ), (1/100:ℚ)],![(3876110747/8388608000:ℚ), (3320356039/8388608000:ℚ), (596070607/4194304000:ℚ)]⟩], ![⟨![(247/1980:ℚ), (173/440:ℚ), (1909/3960:ℚ), (0:ℚ)],![(1909/3960:ℚ), (173/440:ℚ), (247/1980:ℚ)]⟩, ⟨![(247/2000:ℚ), (1557/4000:ℚ), (1909/4000:ℚ), (1/100:ℚ)],![(1980851259/4194304000:ℚ), (414196993/1048576000:ℚ), (556664769/4194304000:ℚ)]⟩], ![⟨![(2179/15840:ℚ), (5999/15840:ℚ), (1277/2640:ℚ), (0:ℚ)],![(1277/2640:ℚ), (5999/15840:ℚ), (2179/15840:ℚ)]⟩, ⟨![(2179/16000:ℚ), (5999/16000:ℚ), (3831/8000:ℚ), (1/100:ℚ)],![(992209529/2097152000:ℚ), (1600554811/4194304000:ℚ), (609330131/4194304000:ℚ)]⟩], ![⟨![(247/1980:ℚ), (3101/7920:ℚ), (1277/2640:ℚ), (0:ℚ)],![(1277/2640:ℚ), (3101/7920:ℚ), (247/1980:ℚ)]⟩, ⟨![(247/2000:ℚ), (3101/8000:ℚ), (3831/8000:ℚ), (1/100:ℚ)],![(994005829/2097152000:ℚ), (3299242381/8388608000:ℚ), (1113342303/8388608000:ℚ)]⟩]]

private theorem complete : ∀ tags ∈ boxWeightPatterns lower upper,
    let t := fun i => tags i (Finset.mem_univ i)
    let v := optionWeight 1 t
    WeightOptionPins lower upper t v → rationalSortedWeightBox lower upper 1 v →
      ∃ i,normalized i=v := by decide +kernel

private theorem profile_weights (i : Fin 5) (e : Fin 2) (j : Fin 4) :
    (profiles i e).weights j=reversedZeroWeight (normalized i) (if e=0 then 0 else 1/100) j := by
  fin_cases i <;> fin_cases e <;> fin_cases j <;> decide +kernel

theorem budget (charts : ExplicitZeroCharts criticalQ profiles) {u : Fin 4 → ℝ} {e : ℝ}
    (hu : u ∈ sortedWeightBox (fun j => (lower j:ℝ)) (fun j => (upper j:ℝ)) (1:ℚ))
    (h₀ : 0≤e) (h₁ : e≤1/100) : ScalarBudget criticalQ (sortedZeroWeight u e) 1 := by
  obtain ⟨m,hm,hSum,hU⟩ := sortedWeightBox_profile_mix normalized
    (boxWeightPatterns_complete normalized complete) hu
  have hq : 0<criticalQ := (by norm_num : (0:ℝ)<((780239/492276:ℚ):ℝ)).trans_le
    criticalQ_tight_rational_bounds.1
  have nonneg : ∀ i k j,0≤(profiles i k).coefficients j := by decide +kernel
  have cap : ∀ i k,(∑ j,(profiles i k).coefficients j)≤1 := by decide +kernel
  have capR (i : Fin 5) (k : Fin 2) : (∑ j,((profiles i k).coefficients j:ℝ))≤1 := by
    exact_mod_cast cap i k
  apply explicitZero_of_profile_mix hq (E:=1/100) (by norm_num) h₀ h₁ normalized profiles
    (λ i j => ?_) (λ i j => ?_) m hm hSum (fun j => (hU j).symm) nonneg capR charts
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 0 j)
    simpa only [if_pos (show (0:Fin 2)=0 from rfl),ite_true,reversedZeroWeight_cast,Rat.cast_zero] using h
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 1 j)
    simpa only [if_neg (show (1:Fin 2)≠0 by decide),reversedZeroWeight_cast,Rat.cast_div,Rat.cast_ofNat,
      Rat.cast_one] using h


end HlawkaExplicitHighZeroBox11001100
end

section
open Set HlawkaSchatten.Threshold
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

namespace HlawkaExplicitHighZeroBox11001101

def lower : Fin 4 → ℚ := ![(1277/2640:ℚ), (2987/7920:ℚ), (247/1980:ℚ), (0:ℚ)]
def upper : Fin 4 → ℚ := ![(49/99:ℚ), (173/440:ℚ), (2179/15840:ℚ), (0:ℚ)]
def normalized : Fin 5 → Fin 4 → ℚ := ![![(1277/2640:ℚ), (5999/15840:ℚ), (2179/15840:ℚ), (0:ℚ)], ![(1277/2640:ℚ), (3101/7920:ℚ), (247/1980:ℚ), (0:ℚ)], ![(7687/15840:ℚ), (2987/7920:ℚ), (2179/15840:ℚ), (0:ℚ)], ![(49/99:ℚ), (2987/7920:ℚ), (1013/7920:ℚ), (0:ℚ)], ![(49/99:ℚ), (251/660:ℚ), (247/1980:ℚ), (0:ℚ)]]
def profiles : Fin 5 → Fin 2 → RayProfile := ![![⟨![(2179/15840:ℚ), (5999/15840:ℚ), (1277/2640:ℚ), (0:ℚ)],![(1277/2640:ℚ), (5999/15840:ℚ), (2179/15840:ℚ)]⟩, ⟨![(2179/16000:ℚ), (5999/16000:ℚ), (3831/8000:ℚ), (1/100:ℚ)],![(3965348441/8388608000:ℚ), (801014413/2097152000:ℚ), (1219201907/8388608000:ℚ)]⟩], ![⟨![(247/1980:ℚ), (3101/7920:ℚ), (1277/2640:ℚ), (0:ℚ)],![(1277/2640:ℚ), (3101/7920:ℚ), (247/1980:ℚ)]⟩, ⟨![(247/2000:ℚ), (3101/8000:ℚ), (3831/8000:ℚ), (1/100:ℚ)],![(247836271/524288000:ℚ), (3310462831/8388608000:ℚ), (1112764833/8388608000:ℚ)]⟩], ![⟨![(2179/15840:ℚ), (2987/7920:ℚ), (7687/15840:ℚ), (0:ℚ)],![(7687/15840:ℚ), (2987/7920:ℚ), (2179/15840:ℚ)]⟩, ⟨![(2179/16000:ℚ), (2987/8000:ℚ), (7687/16000:ℚ), (1/100:ℚ)],![(497319787/1048576000:ℚ), (3190854087/8388608000:ℚ), (1219195617/8388608000:ℚ)]⟩], ![⟨![(1013/7920:ℚ), (2987/7920:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (2987/7920:ℚ), (1013/7920:ℚ)]⟩, ⟨![(1013/8000:ℚ), (2987/8000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(813399703/1677721600:ℚ), (3182887477/8388608000:ℚ), (142340251/1048576000:ℚ)]⟩], ![⟨![(247/1980:ℚ), (251/660:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (251/660:ℚ), (247/1980:ℚ)]⟩, ⟨![(247/2000:ℚ), (753/2000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(20332571/41943040:ℚ), (3209495437/8388608000:ℚ), (1112598363/8388608000:ℚ)]⟩]]

private theorem complete : ∀ tags ∈ boxWeightPatterns lower upper,
    let t := fun i => tags i (Finset.mem_univ i)
    let v := optionWeight 1 t
    WeightOptionPins lower upper t v → rationalSortedWeightBox lower upper 1 v →
      ∃ i,normalized i=v := by decide +kernel

private theorem profile_weights (i : Fin 5) (e : Fin 2) (j : Fin 4) :
    (profiles i e).weights j=reversedZeroWeight (normalized i) (if e=0 then 0 else 1/100) j := by
  fin_cases i <;> fin_cases e <;> fin_cases j <;> decide +kernel

theorem budget (charts : ExplicitZeroCharts criticalQ profiles) {u : Fin 4 → ℝ} {e : ℝ}
    (hu : u ∈ sortedWeightBox (fun j => (lower j:ℝ)) (fun j => (upper j:ℝ)) (1:ℚ))
    (h₀ : 0≤e) (h₁ : e≤1/100) : ScalarBudget criticalQ (sortedZeroWeight u e) 1 := by
  obtain ⟨m,hm,hSum,hU⟩ := sortedWeightBox_profile_mix normalized
    (boxWeightPatterns_complete normalized complete) hu
  have hq : 0<criticalQ := (by norm_num : (0:ℝ)<((780239/492276:ℚ):ℝ)).trans_le
    criticalQ_tight_rational_bounds.1
  have nonneg : ∀ i k j,0≤(profiles i k).coefficients j := by decide +kernel
  have cap : ∀ i k,(∑ j,(profiles i k).coefficients j)≤1 := by decide +kernel
  have capR (i : Fin 5) (k : Fin 2) : (∑ j,((profiles i k).coefficients j:ℝ))≤1 := by
    exact_mod_cast cap i k
  apply explicitZero_of_profile_mix hq (E:=1/100) (by norm_num) h₀ h₁ normalized profiles
    (λ i j => ?_) (λ i j => ?_) m hm hSum (fun j => (hU j).symm) nonneg capR charts
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 0 j)
    simpa only [if_pos (show (0:Fin 2)=0 from rfl),ite_true,reversedZeroWeight_cast,Rat.cast_zero] using h
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 1 j)
    simpa only [if_neg (show (1:Fin 2)≠0 by decide),reversedZeroWeight_cast,Rat.cast_div,Rat.cast_ofNat,
      Rat.cast_one] using h


end HlawkaExplicitHighZeroBox11001101
end

section
open Set HlawkaSchatten.Threshold
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

namespace HlawkaExplicitHighZeroBox1100111

def lower : Fin 4 → ℚ := ![(1871/3960:ℚ), (2987/7920:ℚ), (2179/15840:ℚ), (0:ℚ)]
def upper : Fin 4 → ℚ := ![(49/99:ℚ), (173/440:ℚ), (69/440:ℚ), (0:ℚ)]
def normalized : Fin 3 → Fin 4 → ℚ := ![![(1871/3960:ℚ), (2987/7920:ℚ), (397/2640:ℚ), (0:ℚ)], ![(1871/3960:ℚ), (2059/5280:ℚ), (2179/15840:ℚ), (0:ℚ)], ![(7687/15840:ℚ), (2987/7920:ℚ), (2179/15840:ℚ), (0:ℚ)]]
def profiles : Fin 3 → Fin 2 → RayProfile := ![![⟨![(397/2640:ℚ), (2987/7920:ℚ), (1871/3960:ℚ), (0:ℚ)],![(1871/3960:ℚ), (2987/7920:ℚ), (397/2640:ℚ)]⟩, ⟨![(1191/8000:ℚ), (2987/8000:ℚ), (1871/4000:ℚ), (1/100:ℚ)],![(1940317701/4194304000:ℚ), (1592384681/4194304000:ℚ), (330800809/2097152000:ℚ)]⟩], ![⟨![(2179/15840:ℚ), (2059/5280:ℚ), (1871/3960:ℚ), (0:ℚ)],![(1871/3960:ℚ), (2059/5280:ℚ), (2179/15840:ℚ)]⟩, ⟨![(2179/16000:ℚ), (6177/16000:ℚ), (1871/4000:ℚ), (1/100:ℚ)],![(3884035197/8388608000:ℚ), (821607689/2097152000:ℚ), (1218142047/8388608000:ℚ)]⟩], ![⟨![(2179/15840:ℚ), (2987/7920:ℚ), (7687/15840:ℚ), (0:ℚ)],![(7687/15840:ℚ), (2987/7920:ℚ), (2179/15840:ℚ)]⟩, ⟨![(2179/16000:ℚ), (2987/8000:ℚ), (7687/16000:ℚ), (1/100:ℚ)],![(124621213/262144000:ℚ), (397820329/1048576000:ℚ), (152270819/1048576000:ℚ)]⟩]]

private theorem complete : ∀ tags ∈ boxWeightPatterns lower upper,
    let t := fun i => tags i (Finset.mem_univ i)
    let v := optionWeight 1 t
    WeightOptionPins lower upper t v → rationalSortedWeightBox lower upper 1 v →
      ∃ i,normalized i=v := by decide +kernel

private theorem profile_weights (i : Fin 3) (e : Fin 2) (j : Fin 4) :
    (profiles i e).weights j=reversedZeroWeight (normalized i) (if e=0 then 0 else 1/100) j := by
  fin_cases i <;> fin_cases e <;> fin_cases j <;> decide +kernel

theorem budget (charts : ExplicitZeroCharts criticalQ profiles) {u : Fin 4 → ℝ} {e : ℝ}
    (hu : u ∈ sortedWeightBox (fun j => (lower j:ℝ)) (fun j => (upper j:ℝ)) (1:ℚ))
    (h₀ : 0≤e) (h₁ : e≤1/100) : ScalarBudget criticalQ (sortedZeroWeight u e) 1 := by
  obtain ⟨m,hm,hSum,hU⟩ := sortedWeightBox_profile_mix normalized
    (boxWeightPatterns_complete normalized complete) hu
  have hq : 0<criticalQ := (by norm_num : (0:ℝ)<((780239/492276:ℚ):ℝ)).trans_le
    criticalQ_tight_rational_bounds.1
  have nonneg : ∀ i k j,0≤(profiles i k).coefficients j := by decide +kernel
  have cap : ∀ i k,(∑ j,(profiles i k).coefficients j)≤1 := by decide +kernel
  have capR (i : Fin 3) (k : Fin 2) : (∑ j,((profiles i k).coefficients j:ℝ))≤1 := by
    exact_mod_cast cap i k
  apply explicitZero_of_profile_mix hq (E:=1/100) (by norm_num) h₀ h₁ normalized profiles
    (λ i j => ?_) (λ i j => ?_) m hm hSum (fun j => (hU j).symm) nonneg capR charts
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 0 j)
    simpa only [if_pos (show (0:Fin 2)=0 from rfl),ite_true,reversedZeroWeight_cast,Rat.cast_zero] using h
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 1 j)
    simpa only [if_neg (show (1:Fin 2)≠0 by decide),reversedZeroWeight_cast,Rat.cast_div,Rat.cast_ofNat,
      Rat.cast_one] using h


end HlawkaExplicitHighZeroBox1100111
end

section
open Set HlawkaSchatten.Threshold
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

namespace HlawkaExplicitHighZeroBox1101

def lower : Fin 4 → ℚ := ![(9/20:ℚ), (13/36:ℚ), (69/440:ℚ), (0:ℚ)]
def upper : Fin 4 → ℚ := ![(49/99:ℚ), (173/440:ℚ), (1/3:ℚ), (0:ℚ)]
def normalized : Fin 3 → Fin 4 → ℚ := ![![(9/20:ℚ), (13/36:ℚ), (17/90:ℚ), (0:ℚ)], ![(9/20:ℚ), (173/440:ℚ), (69/440:ℚ), (0:ℚ)], ![(1909/3960:ℚ), (13/36:ℚ), (69/440:ℚ), (0:ℚ)]]
def profiles : Fin 3 → Fin 2 → RayProfile := ![![⟨![(17/90:ℚ), (13/36:ℚ), (9/20:ℚ), (0:ℚ)],![(9/20:ℚ), (13/36:ℚ), (17/90:ℚ)]⟩, ⟨![(187/1000:ℚ), (143/400:ℚ), (891/2000:ℚ), (1/100:ℚ)],![(28891003/65536000:ℚ), (609604679/1677721600:ℚ), (1642536221/8388608000:ℚ)]⟩], ![⟨![(69/440:ℚ), (173/440:ℚ), (9/20:ℚ), (0:ℚ)],![(9/20:ℚ), (173/440:ℚ), (69/440:ℚ)]⟩, ⟨![(621/4000:ℚ), (1557/4000:ℚ), (891/2000:ℚ), (1/100:ℚ)],![(115563997/262144000:ℚ), (1657181087/4194304000:ℚ), (688098961/4194304000:ℚ)]⟩], ![⟨![(69/440:ℚ), (13/36:ℚ), (1909/3960:ℚ), (0:ℚ)],![(1909/3960:ℚ), (13/36:ℚ), (69/440:ℚ)]⟩, ⟨![(621/4000:ℚ), (143/400:ℚ), (1909/4000:ℚ), (1/100:ℚ)],![(3963534373/8388608000:ℚ), (304887571/838860800:ℚ), (1376197917/8388608000:ℚ)]⟩]]

private theorem complete : ∀ tags ∈ boxWeightPatterns lower upper,
    let t := fun i => tags i (Finset.mem_univ i)
    let v := optionWeight 1 t
    WeightOptionPins lower upper t v → rationalSortedWeightBox lower upper 1 v →
      ∃ i,normalized i=v := by decide +kernel

private theorem profile_weights (i : Fin 3) (e : Fin 2) (j : Fin 4) :
    (profiles i e).weights j=reversedZeroWeight (normalized i) (if e=0 then 0 else 1/100) j := by
  fin_cases i <;> fin_cases e <;> fin_cases j <;> decide +kernel

theorem budget (charts : ExplicitZeroCharts criticalQ profiles) {u : Fin 4 → ℝ} {e : ℝ}
    (hu : u ∈ sortedWeightBox (fun j => (lower j:ℝ)) (fun j => (upper j:ℝ)) (1:ℚ))
    (h₀ : 0≤e) (h₁ : e≤1/100) : ScalarBudget criticalQ (sortedZeroWeight u e) 1 := by
  obtain ⟨m,hm,hSum,hU⟩ := sortedWeightBox_profile_mix normalized
    (boxWeightPatterns_complete normalized complete) hu
  have hq : 0<criticalQ := (by norm_num : (0:ℝ)<((780239/492276:ℚ):ℝ)).trans_le
    criticalQ_tight_rational_bounds.1
  have nonneg : ∀ i k j,0≤(profiles i k).coefficients j := by decide +kernel
  have cap : ∀ i k,(∑ j,(profiles i k).coefficients j)≤1 := by decide +kernel
  have capR (i : Fin 3) (k : Fin 2) : (∑ j,((profiles i k).coefficients j:ℝ))≤1 := by
    exact_mod_cast cap i k
  apply explicitZero_of_profile_mix hq (E:=1/100) (by norm_num) h₀ h₁ normalized profiles
    (λ i j => ?_) (λ i j => ?_) m hm hSum (fun j => (hU j).symm) nonneg capR charts
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 0 j)
    simpa only [if_pos (show (0:Fin 2)=0 from rfl),ite_true,reversedZeroWeight_cast,Rat.cast_zero] using h
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 1 j)
    simpa only [if_neg (show (1:Fin 2)≠0 by decide),reversedZeroWeight_cast,Rat.cast_div,Rat.cast_ofNat,
      Rat.cast_one] using h


end HlawkaExplicitHighZeroBox1101
end

section
open Set HlawkaSchatten.Threshold
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

namespace HlawkaExplicitHighZeroBox11100

def lower : Fin 4 → ℚ := ![(9/20:ℚ), (173/440:ℚ), (247/1980:ℚ), (0:ℚ)]
def upper : Fin 4 → ℚ := ![(3691/7920:ℚ), (3241/7920:ℚ), (1/3:ℚ), (0:ℚ)]
def normalized : Fin 4 → Fin 4 → ℚ := ![![(9/20:ℚ), (173/440:ℚ), (69/440:ℚ), (0:ℚ)], ![(9/20:ℚ), (3241/7920:ℚ), (223/1584:ℚ), (0:ℚ)], ![(3691/7920:ℚ), (173/440:ℚ), (223/1584:ℚ), (0:ℚ)], ![(3691/7920:ℚ), (3241/7920:ℚ), (247/1980:ℚ), (0:ℚ)]]
def profiles : Fin 4 → Fin 2 → RayProfile := ![![⟨![(69/440:ℚ), (173/440:ℚ), (9/20:ℚ), (0:ℚ)],![(9/20:ℚ), (173/440:ℚ), (69/440:ℚ)]⟩, ⟨![(621/4000:ℚ), (1557/4000:ℚ), (891/2000:ℚ), (1/100:ℚ)],![(2570128394551/5808000000000:ℚ), (50211045713647/127776000000000:ℚ), (21022129606231/127776000000000:ℚ)]⟩], ![⟨![(223/1584:ℚ), (3241/7920:ℚ), (9/20:ℚ), (0:ℚ)],![(9/20:ℚ), (3241/7920:ℚ), (223/1584:ℚ)]⟩, ⟨![(223/1600:ℚ), (3241/8000:ℚ), (891/2000:ℚ), (1/100:ℚ)],![(92687343880297/209088000000000:ℚ), (3753241301741497/9199872000000000:ℚ), (91225837835029/613324800000000:ℚ)]⟩], ![⟨![(223/1584:ℚ), (173/440:ℚ), (3691/7920:ℚ), (0:ℚ)],![(3691/7920:ℚ), (173/440:ℚ), (223/1584:ℚ)]⟩, ⟨![(223/1600:ℚ), (1557/4000:ℚ), (3691/8000:ℚ), (1/100:ℚ)],![(4204919725757197/9199872000000000:ℚ), (1812229937966059/4599936000000000:ℚ), (91366159887379/613324800000000:ℚ)]⟩], ![⟨![(247/1980:ℚ), (3241/7920:ℚ), (3691/7920:ℚ), (0:ℚ)],![(3691/7920:ℚ), (3241/7920:ℚ), (247/1980:ℚ)]⟩, ⟨![(247/2000:ℚ), (3241/8000:ℚ), (3691/8000:ℚ), (1/100:ℚ)],![(468045949639619/1022208000000000:ℚ), (418093328169569/1022208000000000:ℚ), (34017180547703/255552000000000:ℚ)]⟩]]

private theorem complete : ∀ tags ∈ boxWeightPatterns lower upper,
    let t := fun i => tags i (Finset.mem_univ i)
    let v := optionWeight 1 t
    WeightOptionPins lower upper t v → rationalSortedWeightBox lower upper 1 v →
      ∃ i,normalized i=v := by decide +kernel

private theorem profile_weights (i : Fin 4) (e : Fin 2) (j : Fin 4) :
    (profiles i e).weights j=reversedZeroWeight (normalized i) (if e=0 then 0 else 1/100) j := by
  fin_cases i <;> fin_cases e <;> fin_cases j <;> decide +kernel

theorem budget (charts : ExplicitZeroCharts criticalQ profiles) {u : Fin 4 → ℝ} {e : ℝ}
    (hu : u ∈ sortedWeightBox (fun j => (lower j:ℝ)) (fun j => (upper j:ℝ)) (1:ℚ))
    (h₀ : 0≤e) (h₁ : e≤1/100) : ScalarBudget criticalQ (sortedZeroWeight u e) 1 := by
  obtain ⟨m,hm,hSum,hU⟩ := sortedWeightBox_profile_mix normalized
    (boxWeightPatterns_complete normalized complete) hu
  have hq : 0<criticalQ := (by norm_num : (0:ℝ)<((780239/492276:ℚ):ℝ)).trans_le
    criticalQ_tight_rational_bounds.1
  have nonneg : ∀ i k j,0≤(profiles i k).coefficients j := by decide +kernel
  have cap : ∀ i k,(∑ j,(profiles i k).coefficients j)≤1 := by decide +kernel
  have capR (i : Fin 4) (k : Fin 2) : (∑ j,((profiles i k).coefficients j:ℝ))≤1 := by
    exact_mod_cast cap i k
  apply explicitZero_of_profile_mix hq (E:=1/100) (by norm_num) h₀ h₁ normalized profiles
    (λ i j => ?_) (λ i j => ?_) m hm hSum (fun j => (hU j).symm) nonneg capR charts
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 0 j)
    simpa only [if_pos (show (0:Fin 2)=0 from rfl),ite_true,reversedZeroWeight_cast,Rat.cast_zero] using h
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 1 j)
    simpa only [if_neg (show (1:Fin 2)≠0 by decide),reversedZeroWeight_cast,Rat.cast_div,Rat.cast_ofNat,
      Rat.cast_one] using h


end HlawkaExplicitHighZeroBox11100
end

section
open Set HlawkaSchatten.Threshold
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

namespace HlawkaExplicitHighZeroBox11101

def lower : Fin 4 → ℚ := ![(9/20:ℚ), (3241/7920:ℚ), (247/1980:ℚ), (0:ℚ)]
def upper : Fin 4 → ℚ := ![(3691/7920:ℚ), (1/2:ℚ), (1/3:ℚ), (0:ℚ)]
def normalized : Fin 3 → Fin 4 → ℚ := ![![(9/20:ℚ), (3241/7920:ℚ), (223/1584:ℚ), (0:ℚ)], ![(9/20:ℚ), (421/990:ℚ), (247/1980:ℚ), (0:ℚ)], ![(3691/7920:ℚ), (3241/7920:ℚ), (247/1980:ℚ), (0:ℚ)]]
def profiles : Fin 3 → Fin 2 → RayProfile := ![![⟨![(223/1584:ℚ), (3241/7920:ℚ), (9/20:ℚ), (0:ℚ)],![(9/20:ℚ), (3241/7920:ℚ), (223/1584:ℚ)]⟩, ⟨![(223/1600:ℚ), (3241/8000:ℚ), (891/2000:ℚ), (1/100:ℚ)],![(92687343880297/209088000000000:ℚ), (3753241301741497/9199872000000000:ℚ), (91225837835029/613324800000000:ℚ)]⟩], ![⟨![(247/1980:ℚ), (421/990:ℚ), (9/20:ℚ), (0:ℚ)],![(9/20:ℚ), (421/990:ℚ), (247/1980:ℚ)]⟩, ⟨![(247/2000:ℚ), (421/1000:ℚ), (891/2000:ℚ), (1/100:ℚ)],![(5804421346729/13068000000000:ℚ), (10131432360953/23958000000000:ℚ), (19110771020263/143748000000000:ℚ)]⟩], ![⟨![(247/1980:ℚ), (3241/7920:ℚ), (3691/7920:ℚ), (0:ℚ)],![(3691/7920:ℚ), (3241/7920:ℚ), (247/1980:ℚ)]⟩, ⟨![(247/2000:ℚ), (3241/8000:ℚ), (3691/8000:ℚ), (1/100:ℚ)],![(468045949639619/1022208000000000:ℚ), (418093328169569/1022208000000000:ℚ), (34017180547703/255552000000000:ℚ)]⟩]]

private theorem complete : ∀ tags ∈ boxWeightPatterns lower upper,
    let t := fun i => tags i (Finset.mem_univ i)
    let v := optionWeight 1 t
    WeightOptionPins lower upper t v → rationalSortedWeightBox lower upper 1 v →
      ∃ i,normalized i=v := by decide +kernel

private theorem profile_weights (i : Fin 3) (e : Fin 2) (j : Fin 4) :
    (profiles i e).weights j=reversedZeroWeight (normalized i) (if e=0 then 0 else 1/100) j := by
  fin_cases i <;> fin_cases e <;> fin_cases j <;> decide +kernel

theorem budget (charts : ExplicitZeroCharts criticalQ profiles) {u : Fin 4 → ℝ} {e : ℝ}
    (hu : u ∈ sortedWeightBox (fun j => (lower j:ℝ)) (fun j => (upper j:ℝ)) (1:ℚ))
    (h₀ : 0≤e) (h₁ : e≤1/100) : ScalarBudget criticalQ (sortedZeroWeight u e) 1 := by
  obtain ⟨m,hm,hSum,hU⟩ := sortedWeightBox_profile_mix normalized
    (boxWeightPatterns_complete normalized complete) hu
  have hq : 0<criticalQ := (by norm_num : (0:ℝ)<((780239/492276:ℚ):ℝ)).trans_le
    criticalQ_tight_rational_bounds.1
  have nonneg : ∀ i k j,0≤(profiles i k).coefficients j := by decide +kernel
  have cap : ∀ i k,(∑ j,(profiles i k).coefficients j)≤1 := by decide +kernel
  have capR (i : Fin 3) (k : Fin 2) : (∑ j,((profiles i k).coefficients j:ℝ))≤1 := by
    exact_mod_cast cap i k
  apply explicitZero_of_profile_mix hq (E:=1/100) (by norm_num) h₀ h₁ normalized profiles
    (λ i j => ?_) (λ i j => ?_) m hm hSum (fun j => (hU j).symm) nonneg capR charts
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 0 j)
    simpa only [if_pos (show (0:Fin 2)=0 from rfl),ite_true,reversedZeroWeight_cast,Rat.cast_zero] using h
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 1 j)
    simpa only [if_neg (show (1:Fin 2)≠0 by decide),reversedZeroWeight_cast,Rat.cast_div,Rat.cast_ofNat,
      Rat.cast_one] using h


end HlawkaExplicitHighZeroBox11101
end

section
open Set HlawkaSchatten.Threshold
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

namespace HlawkaExplicitHighZeroBox1111

def lower : Fin 4 → ℚ := ![(3691/7920:ℚ), (173/440:ℚ), (247/1980:ℚ), (0:ℚ)]
def upper : Fin 4 → ℚ := ![(49/99:ℚ), (1/2:ℚ), (1/3:ℚ), (0:ℚ)]
def normalized : Fin 3 → Fin 4 → ℚ := ![![(3691/7920:ℚ), (173/440:ℚ), (223/1584:ℚ), (0:ℚ)], ![(3691/7920:ℚ), (3241/7920:ℚ), (247/1980:ℚ), (0:ℚ)], ![(1909/3960:ℚ), (173/440:ℚ), (247/1980:ℚ), (0:ℚ)]]
def profiles : Fin 3 → Fin 2 → RayProfile := ![![⟨![(223/1584:ℚ), (173/440:ℚ), (3691/7920:ℚ), (0:ℚ)],![(3691/7920:ℚ), (173/440:ℚ), (223/1584:ℚ)]⟩, ⟨![(223/1600:ℚ), (1557/4000:ℚ), (3691/8000:ℚ), (1/100:ℚ)],![(4204919725757197/9199872000000000:ℚ), (1812229937966059/4599936000000000:ℚ), (91366159887379/613324800000000:ℚ)]⟩], ![⟨![(247/1980:ℚ), (3241/7920:ℚ), (3691/7920:ℚ), (0:ℚ)],![(3691/7920:ℚ), (3241/7920:ℚ), (247/1980:ℚ)]⟩, ⟨![(247/2000:ℚ), (3241/8000:ℚ), (3691/8000:ℚ), (1/100:ℚ)],![(468045949639619/1022208000000000:ℚ), (418093328169569/1022208000000000:ℚ), (34017180547703/255552000000000:ℚ)]⟩], ![⟨![(247/1980:ℚ), (173/440:ℚ), (1909/3960:ℚ), (0:ℚ)],![(1909/3960:ℚ), (173/440:ℚ), (247/1980:ℚ)]⟩, ⟨![(247/2000:ℚ), (1557/4000:ℚ), (1909/4000:ℚ), (1/100:ℚ)],![(180743187858773/383328000000000:ℚ), (454335668037727/1149984000000000:ℚ), (76709384192977/574992000000000:ℚ)]⟩]]

private theorem complete : ∀ tags ∈ boxWeightPatterns lower upper,
    let t := fun i => tags i (Finset.mem_univ i)
    let v := optionWeight 1 t
    WeightOptionPins lower upper t v → rationalSortedWeightBox lower upper 1 v →
      ∃ i,normalized i=v := by decide +kernel

private theorem profile_weights (i : Fin 3) (e : Fin 2) (j : Fin 4) :
    (profiles i e).weights j=reversedZeroWeight (normalized i) (if e=0 then 0 else 1/100) j := by
  fin_cases i <;> fin_cases e <;> fin_cases j <;> decide +kernel

theorem budget (charts : ExplicitZeroCharts criticalQ profiles) {u : Fin 4 → ℝ} {e : ℝ}
    (hu : u ∈ sortedWeightBox (fun j => (lower j:ℝ)) (fun j => (upper j:ℝ)) (1:ℚ))
    (h₀ : 0≤e) (h₁ : e≤1/100) : ScalarBudget criticalQ (sortedZeroWeight u e) 1 := by
  obtain ⟨m,hm,hSum,hU⟩ := sortedWeightBox_profile_mix normalized
    (boxWeightPatterns_complete normalized complete) hu
  have hq : 0<criticalQ := (by norm_num : (0:ℝ)<((780239/492276:ℚ):ℝ)).trans_le
    criticalQ_tight_rational_bounds.1
  have nonneg : ∀ i k j,0≤(profiles i k).coefficients j := by decide +kernel
  have cap : ∀ i k,(∑ j,(profiles i k).coefficients j)≤1 := by decide +kernel
  have capR (i : Fin 3) (k : Fin 2) : (∑ j,((profiles i k).coefficients j:ℝ))≤1 := by
    exact_mod_cast cap i k
  apply explicitZero_of_profile_mix hq (E:=1/100) (by norm_num) h₀ h₁ normalized profiles
    (λ i j => ?_) (λ i j => ?_) m hm hSum (fun j => (hU j).symm) nonneg capR charts
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 0 j)
    simpa only [if_pos (show (0:Fin 2)=0 from rfl),ite_true,reversedZeroWeight_cast,Rat.cast_zero] using h
  · have h := congrArg (fun x : ℚ => (x:ℝ)) (profile_weights i 1 j)
    simpa only [if_neg (show (1:Fin 2)≠0 by decide),reversedZeroWeight_cast,Rat.cast_div,Rat.cast_ofNat,
      Rat.cast_one] using h


end HlawkaExplicitHighZeroBox1111
end

section
open Set HlawkaSchatten.Threshold
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 12000000

structure ExplicitHighZeroCertificates : Prop where
  box0 : ExplicitZeroCharts criticalQ HlawkaExplicitHighZeroBox0.profiles
  box10000 : ExplicitZeroCharts criticalQ HlawkaExplicitHighZeroBox10000.profiles
  box10001 : ExplicitZeroCharts criticalQ HlawkaExplicitHighZeroBox10001.profiles
  box100100 : ExplicitZeroCharts criticalQ HlawkaExplicitHighZeroBox100100.profiles
  box10010100 : ExplicitZeroCharts criticalQ HlawkaExplicitHighZeroBox10010100.profiles
  box10010101 : ExplicitZeroCharts criticalQ HlawkaExplicitHighZeroBox10010101.profiles
  box1001011 : ExplicitZeroCharts criticalQ HlawkaExplicitHighZeroBox1001011.profiles
  box1001100 : ExplicitZeroCharts criticalQ HlawkaExplicitHighZeroBox1001100.profiles
  box10011010 : ExplicitZeroCharts criticalQ HlawkaExplicitHighZeroBox10011010.profiles
  box10011011 : ExplicitZeroCharts criticalQ HlawkaExplicitHighZeroBox10011011.profiles
  box1001110 : ExplicitZeroCharts criticalQ HlawkaExplicitHighZeroBox1001110.profiles
  box1001111 : ExplicitZeroCharts criticalQ HlawkaExplicitHighZeroBox1001111.profiles
  box1010000 : ExplicitZeroCharts criticalQ HlawkaExplicitHighZeroBox1010000.profiles
  box10100010 : ExplicitZeroCharts criticalQ HlawkaExplicitHighZeroBox10100010.profiles
  box10100011 : ExplicitZeroCharts criticalQ HlawkaExplicitHighZeroBox10100011.profiles
  box10100100 : ExplicitZeroCharts criticalQ HlawkaExplicitHighZeroBox10100100.profiles
  box10100101 : ExplicitZeroCharts criticalQ HlawkaExplicitHighZeroBox10100101.profiles
  box10100110 : ExplicitZeroCharts criticalQ HlawkaExplicitHighZeroBox10100110.profiles
  box10100111 : ExplicitZeroCharts criticalQ HlawkaExplicitHighZeroBox10100111.profiles
  box10101000 : ExplicitZeroCharts criticalQ HlawkaExplicitHighZeroBox10101000.profiles
  box10101001 : ExplicitZeroCharts criticalQ HlawkaExplicitHighZeroBox10101001.profiles
  box10101010 : ExplicitZeroCharts criticalQ HlawkaExplicitHighZeroBox10101010.profiles
  box10101011 : ExplicitZeroCharts criticalQ HlawkaExplicitHighZeroBox10101011.profiles
  box10101100 : ExplicitZeroCharts criticalQ HlawkaExplicitHighZeroBox10101100.profiles
  box10101101 : ExplicitZeroCharts criticalQ HlawkaExplicitHighZeroBox10101101.profiles
  box10101110 : ExplicitZeroCharts criticalQ HlawkaExplicitHighZeroBox10101110.profiles
  box10101111 : ExplicitZeroCharts criticalQ HlawkaExplicitHighZeroBox10101111.profiles
  box1011 : ExplicitZeroCharts criticalQ HlawkaExplicitHighZeroBox1011.profiles
  box11000 : ExplicitZeroCharts criticalQ HlawkaExplicitHighZeroBox11000.profiles
  box11001000 : ExplicitZeroCharts criticalQ HlawkaExplicitHighZeroBox11001000.profiles
  box11001001 : ExplicitZeroCharts criticalQ HlawkaExplicitHighZeroBox11001001.profiles
  box11001010 : ExplicitZeroCharts criticalQ HlawkaExplicitHighZeroBox11001010.profiles
  box11001011 : ExplicitZeroCharts criticalQ HlawkaExplicitHighZeroBox11001011.profiles
  box11001100 : ExplicitZeroCharts criticalQ HlawkaExplicitHighZeroBox11001100.profiles
  box11001101 : ExplicitZeroCharts criticalQ HlawkaExplicitHighZeroBox11001101.profiles
  box1100111 : ExplicitZeroCharts criticalQ HlawkaExplicitHighZeroBox1100111.profiles
  box1101 : ExplicitZeroCharts criticalQ HlawkaExplicitHighZeroBox1101.profiles
  box11100 : ExplicitZeroCharts criticalQ HlawkaExplicitHighZeroBox11100.profiles
  box11101 : ExplicitZeroCharts criticalQ HlawkaExplicitHighZeroBox11101.profiles
  box1111 : ExplicitZeroCharts criticalQ HlawkaExplicitHighZeroBox1111.profiles

theorem critical_budget_explicit_high_zero (checks : ExplicitHighZeroCertificates)
    (w : Fin 4 → ℝ) (hs : (∑ i,w i)=1) (he₀ : 0≤w 3) (he₁ : w 3≤1/100)
    (hw21 : w 2≤w 1) (hw10 : w 1≤w 0)
    (hLargest : 9/20≤w 0/(1-w 3)) (hLo : 2/33≤w 2/(1-w 3)) (hHi : w 0/(1-w 3)≤49/99) : ScalarBudget criticalQ w 1 := by
  have hDen : 0<1-w 3 := by linarith only [he₁]
  let u : Fin 4 → ℝ := ![w 0/(1-w 3),w 1/(1-w 3),w 2/(1-w 3),0]
  have hEq : sortedZeroWeight u (w 3)=w := by
    funext j
    fin_cases j
    · change (1-w 3)*(w 0/(1-w 3))=w 0
      field_simp [hDen.ne']
    · change (1-w 3)*(w 1/(1-w 3))=w 1
      field_simp [hDen.ne']
    · change (1-w 3)*(w 2/(1-w 3))=w 2
      field_simp [hDen.ne']
    · rfl
  have h123 : u 0+u 1+u 2=1 := by
    rw [Fin.sum_univ_four] at hs
    change w 0/(1-w 3)+w 1/(1-w 3)+w 2/(1-w 3)=1
    rw [←add_div,←add_div,div_eq_iff hDen.ne']
    linarith only [hs]
  have hu21 : u 2≤u 1 := div_le_div_of_nonneg_right hw21 hDen.le
  have hu10 : u 1≤u 0 := div_le_div_of_nonneg_right hw10 hDen.le
  have hSum : (∑ i,u i)=1 := by rw [Fin.sum_univ_four]; exact (add_zero _).trans h123
  have h0Lo : 9/20≤u 0 := hLargest
  have h0Hi : u 0≤49/99 := hHi
  have h2Lo : 2/33≤u 2 := hLo
  have h2Hi : u 2≤1/3 := by linarith only [h123,hu21,hu10]
  have h1Lo : 0≤u 1 := by linarith only [h2Lo,hu21]
  have h1Hi : u 1≤1/2 := by linarith only [hu10,h0Hi]
  have h3Lo : 0≤u 3 := le_rfl
  have h3Hi : u 3≤0 := le_rfl
  have hOrder : Antitone u := by
    apply Fin.antitone_iff_succ_le.mpr
    intro i
    fin_cases i
    · exact hu10
    · exact hu21
    · exact (by norm_num : (0:ℝ)≤2/33).trans h2Lo
  rw [←hEq]
  rcases le_total (u 1) (13/36:ℝ) with hSplit | hSplit
  · apply HlawkaExplicitHighZeroBox0.budget checks.box0 ?_ he₀ he₁
    refine ⟨by simpa only [Rat.cast_one] using hSum,?_,hOrder⟩
    intro j
    fin_cases j
    · change ((9/20:ℚ):ℝ)≤u 0 ∧ u 0≤((49/99:ℚ):ℝ)
      push_cast
      exact ⟨h0Lo,h0Hi⟩
    · change ((0:ℚ):ℝ)≤u 1 ∧ u 1≤((13/36:ℚ):ℝ)
      push_cast
      exact ⟨h1Lo,hSplit⟩
    · change ((2/33:ℚ):ℝ)≤u 2 ∧ u 2≤((1/3:ℚ):ℝ)
      push_cast
      exact ⟨h2Lo,h2Hi⟩
    · change ((0:ℚ):ℝ)≤u 3 ∧ u 3≤((0:ℚ):ℝ)
      push_cast
      exact ⟨h3Lo,h3Hi⟩
  · rcases le_total (u 2) (247/1980:ℝ) with hSplit1 | hSplit1
    · rcases le_total (u 1) (17/40:ℝ) with hSplit10 | hSplit10
      · rcases le_total (u 0) (3743/7920:ℝ) with hSplit100 | hSplit100
        · rcases le_total (u 0) (7309/15840:ℝ) with hSplit1000 | hSplit1000
          · apply HlawkaExplicitHighZeroBox10000.budget checks.box10000 ?_ he₀ he₁
            refine ⟨by simpa only [Rat.cast_one] using hSum,?_,hOrder⟩
            intro j
            fin_cases j
            · change ((9/20:ℚ):ℝ)≤u 0 ∧ u 0≤((7309/15840:ℚ):ℝ)
              push_cast
              exact ⟨h0Lo,hSplit1000⟩
            · change ((13/36:ℚ):ℝ)≤u 1 ∧ u 1≤((17/40:ℚ):ℝ)
              push_cast
              exact ⟨hSplit,hSplit10⟩
            · change ((2/33:ℚ):ℝ)≤u 2 ∧ u 2≤((247/1980:ℚ):ℝ)
              push_cast
              exact ⟨h2Lo,hSplit1⟩
            · change ((0:ℚ):ℝ)≤u 3 ∧ u 3≤((0:ℚ):ℝ)
              push_cast
              exact ⟨h3Lo,h3Hi⟩
          · apply HlawkaExplicitHighZeroBox10001.budget checks.box10001 ?_ he₀ he₁
            refine ⟨by simpa only [Rat.cast_one] using hSum,?_,hOrder⟩
            intro j
            fin_cases j
            · change ((7309/15840:ℚ):ℝ)≤u 0 ∧ u 0≤((3743/7920:ℚ):ℝ)
              push_cast
              exact ⟨hSplit1000,hSplit100⟩
            · change ((13/36:ℚ):ℝ)≤u 1 ∧ u 1≤((17/40:ℚ):ℝ)
              push_cast
              exact ⟨hSplit,hSplit10⟩
            · change ((2/33:ℚ):ℝ)≤u 2 ∧ u 2≤((247/1980:ℚ):ℝ)
              push_cast
              exact ⟨h2Lo,hSplit1⟩
            · change ((0:ℚ):ℝ)≤u 3 ∧ u 3≤((0:ℚ):ℝ)
              push_cast
              exact ⟨h3Lo,h3Hi⟩
        · rcases le_total (u 1) (1063/2640:ℝ) with hSplit1001 | hSplit1001
          · rcases le_total (u 0) (7663/15840:ℝ) with hSplit10010 | hSplit10010
            · apply HlawkaExplicitHighZeroBox100100.budget checks.box100100 ?_ he₀ he₁
              refine ⟨by simpa only [Rat.cast_one] using hSum,?_,hOrder⟩
              intro j
              fin_cases j
              · change ((3743/7920:ℚ):ℝ)≤u 0 ∧ u 0≤((7663/15840:ℚ):ℝ)
                push_cast
                exact ⟨hSplit100,hSplit10010⟩
              · change ((13/36:ℚ):ℝ)≤u 1 ∧ u 1≤((1063/2640:ℚ):ℝ)
                push_cast
                exact ⟨hSplit,hSplit1001⟩
              · change ((2/33:ℚ):ℝ)≤u 2 ∧ u 2≤((247/1980:ℚ):ℝ)
                push_cast
                exact ⟨h2Lo,hSplit1⟩
              · change ((0:ℚ):ℝ)≤u 3 ∧ u 3≤((0:ℚ):ℝ)
                push_cast
                exact ⟨h3Lo,h3Hi⟩
            · rcases le_total (u 1) (689/1760:ℝ) with hSplit100101 | hSplit100101
              · rcases le_total (u 0) (15503/31680:ℝ) with hSplit1001010 | hSplit1001010
                · apply HlawkaExplicitHighZeroBox10010100.budget checks.box10010100 ?_ he₀ he₁
                  refine ⟨by simpa only [Rat.cast_one] using hSum,?_,hOrder⟩
                  intro j
                  fin_cases j
                  · change ((7663/15840:ℚ):ℝ)≤u 0 ∧ u 0≤((15503/31680:ℚ):ℝ)
                    push_cast
                    exact ⟨hSplit10010,hSplit1001010⟩
                  · change ((13/36:ℚ):ℝ)≤u 1 ∧ u 1≤((689/1760:ℚ):ℝ)
                    push_cast
                    exact ⟨hSplit,hSplit100101⟩
                  · change ((2/33:ℚ):ℝ)≤u 2 ∧ u 2≤((247/1980:ℚ):ℝ)
                    push_cast
                    exact ⟨h2Lo,hSplit1⟩
                  · change ((0:ℚ):ℝ)≤u 3 ∧ u 3≤((0:ℚ):ℝ)
                    push_cast
                    exact ⟨h3Lo,h3Hi⟩
                · apply HlawkaExplicitHighZeroBox10010101.budget checks.box10010101 ?_ he₀ he₁
                  refine ⟨by simpa only [Rat.cast_one] using hSum,?_,hOrder⟩
                  intro j
                  fin_cases j
                  · change ((15503/31680:ℚ):ℝ)≤u 0 ∧ u 0≤((49/99:ℚ):ℝ)
                    push_cast
                    exact ⟨hSplit1001010,h0Hi⟩
                  · change ((13/36:ℚ):ℝ)≤u 1 ∧ u 1≤((689/1760:ℚ):ℝ)
                    push_cast
                    exact ⟨hSplit,hSplit100101⟩
                  · change ((2/33:ℚ):ℝ)≤u 2 ∧ u 2≤((247/1980:ℚ):ℝ)
                    push_cast
                    exact ⟨h2Lo,hSplit1⟩
                  · change ((0:ℚ):ℝ)≤u 3 ∧ u 3≤((0:ℚ):ℝ)
                    push_cast
                    exact ⟨h3Lo,h3Hi⟩
              · apply HlawkaExplicitHighZeroBox1001011.budget checks.box1001011 ?_ he₀ he₁
                refine ⟨by simpa only [Rat.cast_one] using hSum,?_,hOrder⟩
                intro j
                fin_cases j
                · change ((7663/15840:ℚ):ℝ)≤u 0 ∧ u 0≤((49/99:ℚ):ℝ)
                  push_cast
                  exact ⟨hSplit10010,h0Hi⟩
                · change ((689/1760:ℚ):ℝ)≤u 1 ∧ u 1≤((1063/2640:ℚ):ℝ)
                  push_cast
                  exact ⟨hSplit100101,hSplit1001⟩
                · change ((2/33:ℚ):ℝ)≤u 2 ∧ u 2≤((247/1980:ℚ):ℝ)
                  push_cast
                  exact ⟨h2Lo,hSplit1⟩
                · change ((0:ℚ):ℝ)≤u 3 ∧ u 3≤((0:ℚ):ℝ)
                  push_cast
                  exact ⟨h3Lo,h3Hi⟩
          · rcases le_total (u 2) (811/7920:ℝ) with hSplit10011 | hSplit10011
            · rcases le_total (u 0) (7663/15840:ℝ) with hSplit100110 | hSplit100110
              · apply HlawkaExplicitHighZeroBox1001100.budget checks.box1001100 ?_ he₀ he₁
                refine ⟨by simpa only [Rat.cast_one] using hSum,?_,hOrder⟩
                intro j
                fin_cases j
                · change ((3743/7920:ℚ):ℝ)≤u 0 ∧ u 0≤((7663/15840:ℚ):ℝ)
                  push_cast
                  exact ⟨hSplit100,hSplit100110⟩
                · change ((1063/2640:ℚ):ℝ)≤u 1 ∧ u 1≤((17/40:ℚ):ℝ)
                  push_cast
                  exact ⟨hSplit1001,hSplit10⟩
                · change ((2/33:ℚ):ℝ)≤u 2 ∧ u 2≤((811/7920:ℚ):ℝ)
                  push_cast
                  exact ⟨h2Lo,hSplit10011⟩
                · change ((0:ℚ):ℝ)≤u 3 ∧ u 3≤((0:ℚ):ℝ)
                  push_cast
                  exact ⟨h3Lo,h3Hi⟩
              · rcases le_total (u 1) (437/1056:ℝ) with hSplit1001101 | hSplit1001101
                · apply HlawkaExplicitHighZeroBox10011010.budget checks.box10011010 ?_ he₀ he₁
                  refine ⟨by simpa only [Rat.cast_one] using hSum,?_,hOrder⟩
                  intro j
                  fin_cases j
                  · change ((7663/15840:ℚ):ℝ)≤u 0 ∧ u 0≤((49/99:ℚ):ℝ)
                    push_cast
                    exact ⟨hSplit100110,h0Hi⟩
                  · change ((1063/2640:ℚ):ℝ)≤u 1 ∧ u 1≤((437/1056:ℚ):ℝ)
                    push_cast
                    exact ⟨hSplit1001,hSplit1001101⟩
                  · change ((2/33:ℚ):ℝ)≤u 2 ∧ u 2≤((811/7920:ℚ):ℝ)
                    push_cast
                    exact ⟨h2Lo,hSplit10011⟩
                  · change ((0:ℚ):ℝ)≤u 3 ∧ u 3≤((0:ℚ):ℝ)
                    push_cast
                    exact ⟨h3Lo,h3Hi⟩
                · apply HlawkaExplicitHighZeroBox10011011.budget checks.box10011011 ?_ he₀ he₁
                  refine ⟨by simpa only [Rat.cast_one] using hSum,?_,hOrder⟩
                  intro j
                  fin_cases j
                  · change ((7663/15840:ℚ):ℝ)≤u 0 ∧ u 0≤((49/99:ℚ):ℝ)
                    push_cast
                    exact ⟨hSplit100110,h0Hi⟩
                  · change ((437/1056:ℚ):ℝ)≤u 1 ∧ u 1≤((17/40:ℚ):ℝ)
                    push_cast
                    exact ⟨hSplit1001101,hSplit10⟩
                  · change ((2/33:ℚ):ℝ)≤u 2 ∧ u 2≤((811/7920:ℚ):ℝ)
                    push_cast
                    exact ⟨h2Lo,hSplit10011⟩
                  · change ((0:ℚ):ℝ)≤u 3 ∧ u 3≤((0:ℚ):ℝ)
                    push_cast
                    exact ⟨h3Lo,h3Hi⟩
            · rcases le_total (u 0) (7663/15840:ℝ) with hSplit100111 | hSplit100111
              · apply HlawkaExplicitHighZeroBox1001110.budget checks.box1001110 ?_ he₀ he₁
                refine ⟨by simpa only [Rat.cast_one] using hSum,?_,hOrder⟩
                intro j
                fin_cases j
                · change ((3743/7920:ℚ):ℝ)≤u 0 ∧ u 0≤((7663/15840:ℚ):ℝ)
                  push_cast
                  exact ⟨hSplit100,hSplit100111⟩
                · change ((1063/2640:ℚ):ℝ)≤u 1 ∧ u 1≤((17/40:ℚ):ℝ)
                  push_cast
                  exact ⟨hSplit1001,hSplit10⟩
                · change ((811/7920:ℚ):ℝ)≤u 2 ∧ u 2≤((247/1980:ℚ):ℝ)
                  push_cast
                  exact ⟨hSplit10011,hSplit1⟩
                · change ((0:ℚ):ℝ)≤u 3 ∧ u 3≤((0:ℚ):ℝ)
                  push_cast
                  exact ⟨h3Lo,h3Hi⟩
              · apply HlawkaExplicitHighZeroBox1001111.budget checks.box1001111 ?_ he₀ he₁
                refine ⟨by simpa only [Rat.cast_one] using hSum,?_,hOrder⟩
                intro j
                fin_cases j
                · change ((7663/15840:ℚ):ℝ)≤u 0 ∧ u 0≤((49/99:ℚ):ℝ)
                  push_cast
                  exact ⟨hSplit100111,h0Hi⟩
                · change ((1063/2640:ℚ):ℝ)≤u 1 ∧ u 1≤((17/40:ℚ):ℝ)
                  push_cast
                  exact ⟨hSplit1001,hSplit10⟩
                · change ((811/7920:ℚ):ℝ)≤u 2 ∧ u 2≤((247/1980:ℚ):ℝ)
                  push_cast
                  exact ⟨hSplit10011,hSplit1⟩
                · change ((0:ℚ):ℝ)≤u 3 ∧ u 3≤((0:ℚ):ℝ)
                  push_cast
                  exact ⟨h3Lo,h3Hi⟩
      · rcases le_total (u 2) (367/3960:ℝ) with hSplit101 | hSplit101
        · rcases le_total (u 1) (1181/2640:ℝ) with hSplit1010 | hSplit1010
          · rcases le_total (u 0) (2521/5280:ℝ) with hSplit10100 | hSplit10100
            · rcases le_total (u 0) (14849/31680:ℝ) with hSplit101000 | hSplit101000
              · apply HlawkaExplicitHighZeroBox1010000.budget checks.box1010000 ?_ he₀ he₁
                refine ⟨by simpa only [Rat.cast_one] using hSum,?_,hOrder⟩
                intro j
                fin_cases j
                · change ((9/20:ℚ):ℝ)≤u 0 ∧ u 0≤((14849/31680:ℚ):ℝ)
                  push_cast
                  exact ⟨h0Lo,hSplit101000⟩
                · change ((17/40:ℚ):ℝ)≤u 1 ∧ u 1≤((1181/2640:ℚ):ℝ)
                  push_cast
                  exact ⟨hSplit10,hSplit1010⟩
                · change ((2/33:ℚ):ℝ)≤u 2 ∧ u 2≤((367/3960:ℚ):ℝ)
                  push_cast
                  exact ⟨h2Lo,hSplit101⟩
                · change ((0:ℚ):ℝ)≤u 3 ∧ u 3≤((0:ℚ):ℝ)
                  push_cast
                  exact ⟨h3Lo,h3Hi⟩
              · rcases le_total (u 1) (2779/6336:ℝ) with hSplit1010001 | hSplit1010001
                · apply HlawkaExplicitHighZeroBox10100010.budget checks.box10100010 ?_ he₀ he₁
                  refine ⟨by simpa only [Rat.cast_one] using hSum,?_,hOrder⟩
                  intro j
                  fin_cases j
                  · change ((14849/31680:ℚ):ℝ)≤u 0 ∧ u 0≤((2521/5280:ℚ):ℝ)
                    push_cast
                    exact ⟨hSplit101000,hSplit10100⟩
                  · change ((17/40:ℚ):ℝ)≤u 1 ∧ u 1≤((2779/6336:ℚ):ℝ)
                    push_cast
                    exact ⟨hSplit10,hSplit1010001⟩
                  · change ((2/33:ℚ):ℝ)≤u 2 ∧ u 2≤((367/3960:ℚ):ℝ)
                    push_cast
                    exact ⟨h2Lo,hSplit101⟩
                  · change ((0:ℚ):ℝ)≤u 3 ∧ u 3≤((0:ℚ):ℝ)
                    push_cast
                    exact ⟨h3Lo,h3Hi⟩
                · apply HlawkaExplicitHighZeroBox10100011.budget checks.box10100011 ?_ he₀ he₁
                  refine ⟨by simpa only [Rat.cast_one] using hSum,?_,hOrder⟩
                  intro j
                  fin_cases j
                  · change ((14849/31680:ℚ):ℝ)≤u 0 ∧ u 0≤((2521/5280:ℚ):ℝ)
                    push_cast
                    exact ⟨hSplit101000,hSplit10100⟩
                  · change ((2779/6336:ℚ):ℝ)≤u 1 ∧ u 1≤((1181/2640:ℚ):ℝ)
                    push_cast
                    exact ⟨hSplit1010001,hSplit1010⟩
                  · change ((2/33:ℚ):ℝ)≤u 2 ∧ u 2≤((367/3960:ℚ):ℝ)
                    push_cast
                    exact ⟨h2Lo,hSplit101⟩
                  · change ((0:ℚ):ℝ)≤u 3 ∧ u 3≤((0:ℚ):ℝ)
                    push_cast
                    exact ⟨h3Lo,h3Hi⟩
            · rcases le_total (u 2) (607/7920:ℝ) with hSplit101001 | hSplit101001
              · rcases le_total (u 1) (289/660:ℝ) with hSplit1010010 | hSplit1010010
                · apply HlawkaExplicitHighZeroBox10100100.budget checks.box10100100 ?_ he₀ he₁
                  refine ⟨by simpa only [Rat.cast_one] using hSum,?_,hOrder⟩
                  intro j
                  fin_cases j
                  · change ((2521/5280:ℚ):ℝ)≤u 0 ∧ u 0≤((49/99:ℚ):ℝ)
                    push_cast
                    exact ⟨hSplit10100,h0Hi⟩
                  · change ((17/40:ℚ):ℝ)≤u 1 ∧ u 1≤((289/660:ℚ):ℝ)
                    push_cast
                    exact ⟨hSplit10,hSplit1010010⟩
                  · change ((2/33:ℚ):ℝ)≤u 2 ∧ u 2≤((607/7920:ℚ):ℝ)
                    push_cast
                    exact ⟨h2Lo,hSplit101001⟩
                  · change ((0:ℚ):ℝ)≤u 3 ∧ u 3≤((0:ℚ):ℝ)
                    push_cast
                    exact ⟨h3Lo,h3Hi⟩
                · apply HlawkaExplicitHighZeroBox10100101.budget checks.box10100101 ?_ he₀ he₁
                  refine ⟨by simpa only [Rat.cast_one] using hSum,?_,hOrder⟩
                  intro j
                  fin_cases j
                  · change ((2521/5280:ℚ):ℝ)≤u 0 ∧ u 0≤((49/99:ℚ):ℝ)
                    push_cast
                    exact ⟨hSplit10100,h0Hi⟩
                  · change ((289/660:ℚ):ℝ)≤u 1 ∧ u 1≤((1181/2640:ℚ):ℝ)
                    push_cast
                    exact ⟨hSplit1010010,hSplit1010⟩
                  · change ((2/33:ℚ):ℝ)≤u 2 ∧ u 2≤((607/7920:ℚ):ℝ)
                    push_cast
                    exact ⟨h2Lo,hSplit101001⟩
                  · change ((0:ℚ):ℝ)≤u 3 ∧ u 3≤((0:ℚ):ℝ)
                    push_cast
                    exact ⟨h3Lo,h3Hi⟩
              · rcases le_total (u 1) (2759/6336:ℝ) with hSplit1010011 | hSplit1010011
                · apply HlawkaExplicitHighZeroBox10100110.budget checks.box10100110 ?_ he₀ he₁
                  refine ⟨by simpa only [Rat.cast_one] using hSum,?_,hOrder⟩
                  intro j
                  fin_cases j
                  · change ((2521/5280:ℚ):ℝ)≤u 0 ∧ u 0≤((49/99:ℚ):ℝ)
                    push_cast
                    exact ⟨hSplit10100,h0Hi⟩
                  · change ((17/40:ℚ):ℝ)≤u 1 ∧ u 1≤((2759/6336:ℚ):ℝ)
                    push_cast
                    exact ⟨hSplit10,hSplit1010011⟩
                  · change ((607/7920:ℚ):ℝ)≤u 2 ∧ u 2≤((367/3960:ℚ):ℝ)
                    push_cast
                    exact ⟨hSplit101001,hSplit101⟩
                  · change ((0:ℚ):ℝ)≤u 3 ∧ u 3≤((0:ℚ):ℝ)
                    push_cast
                    exact ⟨h3Lo,h3Hi⟩
                · apply HlawkaExplicitHighZeroBox10100111.budget checks.box10100111 ?_ he₀ he₁
                  refine ⟨by simpa only [Rat.cast_one] using hSum,?_,hOrder⟩
                  intro j
                  fin_cases j
                  · change ((2521/5280:ℚ):ℝ)≤u 0 ∧ u 0≤((49/99:ℚ):ℝ)
                    push_cast
                    exact ⟨hSplit10100,h0Hi⟩
                  · change ((2759/6336:ℚ):ℝ)≤u 1 ∧ u 1≤((1181/2640:ℚ):ℝ)
                    push_cast
                    exact ⟨hSplit1010011,hSplit1010⟩
                  · change ((607/7920:ℚ):ℝ)≤u 2 ∧ u 2≤((367/3960:ℚ):ℝ)
                    push_cast
                    exact ⟨hSplit101001,hSplit101⟩
                  · change ((0:ℚ):ℝ)≤u 3 ∧ u 3≤((0:ℚ):ℝ)
                    push_cast
                    exact ⟨h3Lo,h3Hi⟩
          · rcases le_total (u 0) (749/1584:ℝ) with hSplit10101 | hSplit10101
            · rcases le_total (u 2) (607/7920:ℝ) with hSplit101010 | hSplit101010
              · rcases le_total (u 1) (911/1980:ℝ) with hSplit1010100 | hSplit1010100
                · apply HlawkaExplicitHighZeroBox10101000.budget checks.box10101000 ?_ he₀ he₁
                  refine ⟨by simpa only [Rat.cast_one] using hSum,?_,hOrder⟩
                  intro j
                  fin_cases j
                  · change ((9/20:ℚ):ℝ)≤u 0 ∧ u 0≤((749/1584:ℚ):ℝ)
                    push_cast
                    exact ⟨h0Lo,hSplit10101⟩
                  · change ((1181/2640:ℚ):ℝ)≤u 1 ∧ u 1≤((911/1980:ℚ):ℝ)
                    push_cast
                    exact ⟨hSplit1010,hSplit1010100⟩
                  · change ((2/33:ℚ):ℝ)≤u 2 ∧ u 2≤((607/7920:ℚ):ℝ)
                    push_cast
                    exact ⟨h2Lo,hSplit101010⟩
                  · change ((0:ℚ):ℝ)≤u 3 ∧ u 3≤((0:ℚ):ℝ)
                    push_cast
                    exact ⟨h3Lo,h3Hi⟩
                · apply HlawkaExplicitHighZeroBox10101001.budget checks.box10101001 ?_ he₀ he₁
                  refine ⟨by simpa only [Rat.cast_one] using hSum,?_,hOrder⟩
                  intro j
                  fin_cases j
                  · change ((9/20:ℚ):ℝ)≤u 0 ∧ u 0≤((749/1584:ℚ):ℝ)
                    push_cast
                    exact ⟨h0Lo,hSplit10101⟩
                  · change ((911/1980:ℚ):ℝ)≤u 1 ∧ u 1≤((1/2:ℚ):ℝ)
                    push_cast
                    exact ⟨hSplit1010100,h1Hi⟩
                  · change ((2/33:ℚ):ℝ)≤u 2 ∧ u 2≤((607/7920:ℚ):ℝ)
                    push_cast
                    exact ⟨h2Lo,hSplit101010⟩
                  · change ((0:ℚ):ℝ)≤u 3 ∧ u 3≤((0:ℚ):ℝ)
                    push_cast
                    exact ⟨h3Lo,h3Hi⟩
              · rcases le_total (u 0) (1223/2640:ℝ) with hSplit1010101 | hSplit1010101
                · apply HlawkaExplicitHighZeroBox10101010.budget checks.box10101010 ?_ he₀ he₁
                  refine ⟨by simpa only [Rat.cast_one] using hSum,?_,hOrder⟩
                  intro j
                  fin_cases j
                  · change ((9/20:ℚ):ℝ)≤u 0 ∧ u 0≤((1223/2640:ℚ):ℝ)
                    push_cast
                    exact ⟨h0Lo,hSplit1010101⟩
                  · change ((1181/2640:ℚ):ℝ)≤u 1 ∧ u 1≤((1/2:ℚ):ℝ)
                    push_cast
                    exact ⟨hSplit1010,h1Hi⟩
                  · change ((607/7920:ℚ):ℝ)≤u 2 ∧ u 2≤((367/3960:ℚ):ℝ)
                    push_cast
                    exact ⟨hSplit101010,hSplit101⟩
                  · change ((0:ℚ):ℝ)≤u 3 ∧ u 3≤((0:ℚ):ℝ)
                    push_cast
                    exact ⟨h3Lo,h3Hi⟩
                · apply HlawkaExplicitHighZeroBox10101011.budget checks.box10101011 ?_ he₀ he₁
                  refine ⟨by simpa only [Rat.cast_one] using hSum,?_,hOrder⟩
                  intro j
                  fin_cases j
                  · change ((1223/2640:ℚ):ℝ)≤u 0 ∧ u 0≤((749/1584:ℚ):ℝ)
                    push_cast
                    exact ⟨hSplit1010101,hSplit10101⟩
                  · change ((1181/2640:ℚ):ℝ)≤u 1 ∧ u 1≤((1/2:ℚ):ℝ)
                    push_cast
                    exact ⟨hSplit1010,h1Hi⟩
                  · change ((607/7920:ℚ):ℝ)≤u 2 ∧ u 2≤((367/3960:ℚ):ℝ)
                    push_cast
                    exact ⟨hSplit101010,hSplit101⟩
                  · change ((0:ℚ):ℝ)≤u 3 ∧ u 3≤((0:ℚ):ℝ)
                    push_cast
                    exact ⟨h3Lo,h3Hi⟩
            · rcases le_total (u 0) (3821/7920:ℝ) with hSplit101011 | hSplit101011
              · rcases le_total (u 1) (329/720:ℝ) with hSplit1010110 | hSplit1010110
                · apply HlawkaExplicitHighZeroBox10101100.budget checks.box10101100 ?_ he₀ he₁
                  refine ⟨by simpa only [Rat.cast_one] using hSum,?_,hOrder⟩
                  intro j
                  fin_cases j
                  · change ((749/1584:ℚ):ℝ)≤u 0 ∧ u 0≤((3821/7920:ℚ):ℝ)
                    push_cast
                    exact ⟨hSplit10101,hSplit101011⟩
                  · change ((1181/2640:ℚ):ℝ)≤u 1 ∧ u 1≤((329/720:ℚ):ℝ)
                    push_cast
                    exact ⟨hSplit1010,hSplit1010110⟩
                  · change ((2/33:ℚ):ℝ)≤u 2 ∧ u 2≤((367/3960:ℚ):ℝ)
                    push_cast
                    exact ⟨h2Lo,hSplit101⟩
                  · change ((0:ℚ):ℝ)≤u 3 ∧ u 3≤((0:ℚ):ℝ)
                    push_cast
                    exact ⟨h3Lo,h3Hi⟩
                · apply HlawkaExplicitHighZeroBox10101101.budget checks.box10101101 ?_ he₀ he₁
                  refine ⟨by simpa only [Rat.cast_one] using hSum,?_,hOrder⟩
                  intro j
                  fin_cases j
                  · change ((749/1584:ℚ):ℝ)≤u 0 ∧ u 0≤((3821/7920:ℚ):ℝ)
                    push_cast
                    exact ⟨hSplit10101,hSplit101011⟩
                  · change ((329/720:ℚ):ℝ)≤u 1 ∧ u 1≤((1/2:ℚ):ℝ)
                    push_cast
                    exact ⟨hSplit1010110,h1Hi⟩
                  · change ((2/33:ℚ):ℝ)≤u 2 ∧ u 2≤((367/3960:ℚ):ℝ)
                    push_cast
                    exact ⟨h2Lo,hSplit101⟩
                  · change ((0:ℚ):ℝ)≤u 3 ∧ u 3≤((0:ℚ):ℝ)
                    push_cast
                    exact ⟨h3Lo,h3Hi⟩
              · rcases le_total (u 0) (3859/7920:ℝ) with hSplit1010111 | hSplit1010111
                · apply HlawkaExplicitHighZeroBox10101110.budget checks.box10101110 ?_ he₀ he₁
                  refine ⟨by simpa only [Rat.cast_one] using hSum,?_,hOrder⟩
                  intro j
                  fin_cases j
                  · change ((3821/7920:ℚ):ℝ)≤u 0 ∧ u 0≤((3859/7920:ℚ):ℝ)
                    push_cast
                    exact ⟨hSplit101011,hSplit1010111⟩
                  · change ((1181/2640:ℚ):ℝ)≤u 1 ∧ u 1≤((1/2:ℚ):ℝ)
                    push_cast
                    exact ⟨hSplit1010,h1Hi⟩
                  · change ((2/33:ℚ):ℝ)≤u 2 ∧ u 2≤((367/3960:ℚ):ℝ)
                    push_cast
                    exact ⟨h2Lo,hSplit101⟩
                  · change ((0:ℚ):ℝ)≤u 3 ∧ u 3≤((0:ℚ):ℝ)
                    push_cast
                    exact ⟨h3Lo,h3Hi⟩
                · apply HlawkaExplicitHighZeroBox10101111.budget checks.box10101111 ?_ he₀ he₁
                  refine ⟨by simpa only [Rat.cast_one] using hSum,?_,hOrder⟩
                  intro j
                  fin_cases j
                  · change ((3859/7920:ℚ):ℝ)≤u 0 ∧ u 0≤((49/99:ℚ):ℝ)
                    push_cast
                    exact ⟨hSplit1010111,h0Hi⟩
                  · change ((1181/2640:ℚ):ℝ)≤u 1 ∧ u 1≤((1/2:ℚ):ℝ)
                    push_cast
                    exact ⟨hSplit1010,h1Hi⟩
                  · change ((2/33:ℚ):ℝ)≤u 2 ∧ u 2≤((367/3960:ℚ):ℝ)
                    push_cast
                    exact ⟨h2Lo,hSplit101⟩
                  · change ((0:ℚ):ℝ)≤u 3 ∧ u 3≤((0:ℚ):ℝ)
                    push_cast
                    exact ⟨h3Lo,h3Hi⟩
        · apply HlawkaExplicitHighZeroBox1011.budget checks.box1011 ?_ he₀ he₁
          refine ⟨by simpa only [Rat.cast_one] using hSum,?_,hOrder⟩
          intro j
          fin_cases j
          · change ((9/20:ℚ):ℝ)≤u 0 ∧ u 0≤((49/99:ℚ):ℝ)
            push_cast
            exact ⟨h0Lo,h0Hi⟩
          · change ((17/40:ℚ):ℝ)≤u 1 ∧ u 1≤((1/2:ℚ):ℝ)
            push_cast
            exact ⟨hSplit10,h1Hi⟩
          · change ((367/3960:ℚ):ℝ)≤u 2 ∧ u 2≤((247/1980:ℚ):ℝ)
            push_cast
            exact ⟨hSplit101,hSplit1⟩
          · change ((0:ℚ):ℝ)≤u 3 ∧ u 3≤((0:ℚ):ℝ)
            push_cast
            exact ⟨h3Lo,h3Hi⟩
    · rcases le_total (u 1) (173/440:ℝ) with hSplit11 | hSplit11
      · rcases le_total (u 2) (69/440:ℝ) with hSplit110 | hSplit110
        · rcases le_total (u 0) (1871/3960:ℝ) with hSplit1100 | hSplit1100
          · apply HlawkaExplicitHighZeroBox11000.budget checks.box11000 ?_ he₀ he₁
            refine ⟨by simpa only [Rat.cast_one] using hSum,?_,hOrder⟩
            intro j
            fin_cases j
            · change ((9/20:ℚ):ℝ)≤u 0 ∧ u 0≤((1871/3960:ℚ):ℝ)
              push_cast
              exact ⟨h0Lo,hSplit1100⟩
            · change ((13/36:ℚ):ℝ)≤u 1 ∧ u 1≤((173/440:ℚ):ℝ)
              push_cast
              exact ⟨hSplit,hSplit11⟩
            · change ((247/1980:ℚ):ℝ)≤u 2 ∧ u 2≤((69/440:ℚ):ℝ)
              push_cast
              exact ⟨hSplit1,hSplit110⟩
            · change ((0:ℚ):ℝ)≤u 3 ∧ u 3≤((0:ℚ):ℝ)
              push_cast
              exact ⟨h3Lo,h3Hi⟩
          · rcases le_total (u 1) (2987/7920:ℝ) with hSplit11001 | hSplit11001
            · rcases le_total (u 2) (41/288:ℝ) with hSplit110010 | hSplit110010
              · rcases le_total (u 0) (15451/31680:ℝ) with hSplit1100100 | hSplit1100100
                · apply HlawkaExplicitHighZeroBox11001000.budget checks.box11001000 ?_ he₀ he₁
                  refine ⟨by simpa only [Rat.cast_one] using hSum,?_,hOrder⟩
                  intro j
                  fin_cases j
                  · change ((1871/3960:ℚ):ℝ)≤u 0 ∧ u 0≤((15451/31680:ℚ):ℝ)
                    push_cast
                    exact ⟨hSplit1100,hSplit1100100⟩
                  · change ((13/36:ℚ):ℝ)≤u 1 ∧ u 1≤((2987/7920:ℚ):ℝ)
                    push_cast
                    exact ⟨hSplit,hSplit11001⟩
                  · change ((247/1980:ℚ):ℝ)≤u 2 ∧ u 2≤((41/288:ℚ):ℝ)
                    push_cast
                    exact ⟨hSplit1,hSplit110010⟩
                  · change ((0:ℚ):ℝ)≤u 3 ∧ u 3≤((0:ℚ):ℝ)
                    push_cast
                    exact ⟨h3Lo,h3Hi⟩
                · apply HlawkaExplicitHighZeroBox11001001.budget checks.box11001001 ?_ he₀ he₁
                  refine ⟨by simpa only [Rat.cast_one] using hSum,?_,hOrder⟩
                  intro j
                  fin_cases j
                  · change ((15451/31680:ℚ):ℝ)≤u 0 ∧ u 0≤((49/99:ℚ):ℝ)
                    push_cast
                    exact ⟨hSplit1100100,h0Hi⟩
                  · change ((13/36:ℚ):ℝ)≤u 1 ∧ u 1≤((2987/7920:ℚ):ℝ)
                    push_cast
                    exact ⟨hSplit,hSplit11001⟩
                  · change ((247/1980:ℚ):ℝ)≤u 2 ∧ u 2≤((41/288:ℚ):ℝ)
                    push_cast
                    exact ⟨hSplit1,hSplit110010⟩
                  · change ((0:ℚ):ℝ)≤u 3 ∧ u 3≤((0:ℚ):ℝ)
                    push_cast
                    exact ⟨h3Lo,h3Hi⟩
              · rcases le_total (u 0) (1277/2640:ℝ) with hSplit1100101 | hSplit1100101
                · apply HlawkaExplicitHighZeroBox11001010.budget checks.box11001010 ?_ he₀ he₁
                  refine ⟨by simpa only [Rat.cast_one] using hSum,?_,hOrder⟩
                  intro j
                  fin_cases j
                  · change ((1871/3960:ℚ):ℝ)≤u 0 ∧ u 0≤((1277/2640:ℚ):ℝ)
                    push_cast
                    exact ⟨hSplit1100,hSplit1100101⟩
                  · change ((13/36:ℚ):ℝ)≤u 1 ∧ u 1≤((2987/7920:ℚ):ℝ)
                    push_cast
                    exact ⟨hSplit,hSplit11001⟩
                  · change ((41/288:ℚ):ℝ)≤u 2 ∧ u 2≤((69/440:ℚ):ℝ)
                    push_cast
                    exact ⟨hSplit110010,hSplit110⟩
                  · change ((0:ℚ):ℝ)≤u 3 ∧ u 3≤((0:ℚ):ℝ)
                    push_cast
                    exact ⟨h3Lo,h3Hi⟩
                · apply HlawkaExplicitHighZeroBox11001011.budget checks.box11001011 ?_ he₀ he₁
                  refine ⟨by simpa only [Rat.cast_one] using hSum,?_,hOrder⟩
                  intro j
                  fin_cases j
                  · change ((1277/2640:ℚ):ℝ)≤u 0 ∧ u 0≤((49/99:ℚ):ℝ)
                    push_cast
                    exact ⟨hSplit1100101,h0Hi⟩
                  · change ((13/36:ℚ):ℝ)≤u 1 ∧ u 1≤((2987/7920:ℚ):ℝ)
                    push_cast
                    exact ⟨hSplit,hSplit11001⟩
                  · change ((41/288:ℚ):ℝ)≤u 2 ∧ u 2≤((69/440:ℚ):ℝ)
                    push_cast
                    exact ⟨hSplit110010,hSplit110⟩
                  · change ((0:ℚ):ℝ)≤u 3 ∧ u 3≤((0:ℚ):ℝ)
                    push_cast
                    exact ⟨h3Lo,h3Hi⟩
            · rcases le_total (u 2) (2179/15840:ℝ) with hSplit110011 | hSplit110011
              · rcases le_total (u 0) (1277/2640:ℝ) with hSplit1100110 | hSplit1100110
                · apply HlawkaExplicitHighZeroBox11001100.budget checks.box11001100 ?_ he₀ he₁
                  refine ⟨by simpa only [Rat.cast_one] using hSum,?_,hOrder⟩
                  intro j
                  fin_cases j
                  · change ((1871/3960:ℚ):ℝ)≤u 0 ∧ u 0≤((1277/2640:ℚ):ℝ)
                    push_cast
                    exact ⟨hSplit1100,hSplit1100110⟩
                  · change ((2987/7920:ℚ):ℝ)≤u 1 ∧ u 1≤((173/440:ℚ):ℝ)
                    push_cast
                    exact ⟨hSplit11001,hSplit11⟩
                  · change ((247/1980:ℚ):ℝ)≤u 2 ∧ u 2≤((2179/15840:ℚ):ℝ)
                    push_cast
                    exact ⟨hSplit1,hSplit110011⟩
                  · change ((0:ℚ):ℝ)≤u 3 ∧ u 3≤((0:ℚ):ℝ)
                    push_cast
                    exact ⟨h3Lo,h3Hi⟩
                · apply HlawkaExplicitHighZeroBox11001101.budget checks.box11001101 ?_ he₀ he₁
                  refine ⟨by simpa only [Rat.cast_one] using hSum,?_,hOrder⟩
                  intro j
                  fin_cases j
                  · change ((1277/2640:ℚ):ℝ)≤u 0 ∧ u 0≤((49/99:ℚ):ℝ)
                    push_cast
                    exact ⟨hSplit1100110,h0Hi⟩
                  · change ((2987/7920:ℚ):ℝ)≤u 1 ∧ u 1≤((173/440:ℚ):ℝ)
                    push_cast
                    exact ⟨hSplit11001,hSplit11⟩
                  · change ((247/1980:ℚ):ℝ)≤u 2 ∧ u 2≤((2179/15840:ℚ):ℝ)
                    push_cast
                    exact ⟨hSplit1,hSplit110011⟩
                  · change ((0:ℚ):ℝ)≤u 3 ∧ u 3≤((0:ℚ):ℝ)
                    push_cast
                    exact ⟨h3Lo,h3Hi⟩
              · apply HlawkaExplicitHighZeroBox1100111.budget checks.box1100111 ?_ he₀ he₁
                refine ⟨by simpa only [Rat.cast_one] using hSum,?_,hOrder⟩
                intro j
                fin_cases j
                · change ((1871/3960:ℚ):ℝ)≤u 0 ∧ u 0≤((49/99:ℚ):ℝ)
                  push_cast
                  exact ⟨hSplit1100,h0Hi⟩
                · change ((2987/7920:ℚ):ℝ)≤u 1 ∧ u 1≤((173/440:ℚ):ℝ)
                  push_cast
                  exact ⟨hSplit11001,hSplit11⟩
                · change ((2179/15840:ℚ):ℝ)≤u 2 ∧ u 2≤((69/440:ℚ):ℝ)
                  push_cast
                  exact ⟨hSplit110011,hSplit110⟩
                · change ((0:ℚ):ℝ)≤u 3 ∧ u 3≤((0:ℚ):ℝ)
                  push_cast
                  exact ⟨h3Lo,h3Hi⟩
        · apply HlawkaExplicitHighZeroBox1101.budget checks.box1101 ?_ he₀ he₁
          refine ⟨by simpa only [Rat.cast_one] using hSum,?_,hOrder⟩
          intro j
          fin_cases j
          · change ((9/20:ℚ):ℝ)≤u 0 ∧ u 0≤((49/99:ℚ):ℝ)
            push_cast
            exact ⟨h0Lo,h0Hi⟩
          · change ((13/36:ℚ):ℝ)≤u 1 ∧ u 1≤((173/440:ℚ):ℝ)
            push_cast
            exact ⟨hSplit,hSplit11⟩
          · change ((69/440:ℚ):ℝ)≤u 2 ∧ u 2≤((1/3:ℚ):ℝ)
            push_cast
            exact ⟨hSplit110,h2Hi⟩
          · change ((0:ℚ):ℝ)≤u 3 ∧ u 3≤((0:ℚ):ℝ)
            push_cast
            exact ⟨h3Lo,h3Hi⟩
      · rcases le_total (u 0) (3691/7920:ℝ) with hSplit111 | hSplit111
        · rcases le_total (u 1) (3241/7920:ℝ) with hSplit1110 | hSplit1110
          · apply HlawkaExplicitHighZeroBox11100.budget checks.box11100 ?_ he₀ he₁
            refine ⟨by simpa only [Rat.cast_one] using hSum,?_,hOrder⟩
            intro j
            fin_cases j
            · change ((9/20:ℚ):ℝ)≤u 0 ∧ u 0≤((3691/7920:ℚ):ℝ)
              push_cast
              exact ⟨h0Lo,hSplit111⟩
            · change ((173/440:ℚ):ℝ)≤u 1 ∧ u 1≤((3241/7920:ℚ):ℝ)
              push_cast
              exact ⟨hSplit11,hSplit1110⟩
            · change ((247/1980:ℚ):ℝ)≤u 2 ∧ u 2≤((1/3:ℚ):ℝ)
              push_cast
              exact ⟨hSplit1,h2Hi⟩
            · change ((0:ℚ):ℝ)≤u 3 ∧ u 3≤((0:ℚ):ℝ)
              push_cast
              exact ⟨h3Lo,h3Hi⟩
          · apply HlawkaExplicitHighZeroBox11101.budget checks.box11101 ?_ he₀ he₁
            refine ⟨by simpa only [Rat.cast_one] using hSum,?_,hOrder⟩
            intro j
            fin_cases j
            · change ((9/20:ℚ):ℝ)≤u 0 ∧ u 0≤((3691/7920:ℚ):ℝ)
              push_cast
              exact ⟨h0Lo,hSplit111⟩
            · change ((3241/7920:ℚ):ℝ)≤u 1 ∧ u 1≤((1/2:ℚ):ℝ)
              push_cast
              exact ⟨hSplit1110,h1Hi⟩
            · change ((247/1980:ℚ):ℝ)≤u 2 ∧ u 2≤((1/3:ℚ):ℝ)
              push_cast
              exact ⟨hSplit1,h2Hi⟩
            · change ((0:ℚ):ℝ)≤u 3 ∧ u 3≤((0:ℚ):ℝ)
              push_cast
              exact ⟨h3Lo,h3Hi⟩
        · apply HlawkaExplicitHighZeroBox1111.budget checks.box1111 ?_ he₀ he₁
          refine ⟨by simpa only [Rat.cast_one] using hSum,?_,hOrder⟩
          intro j
          fin_cases j
          · change ((3691/7920:ℚ):ℝ)≤u 0 ∧ u 0≤((49/99:ℚ):ℝ)
            push_cast
            exact ⟨hSplit111,h0Hi⟩
          · change ((173/440:ℚ):ℝ)≤u 1 ∧ u 1≤((1/2:ℚ):ℝ)
            push_cast
            exact ⟨hSplit11,h1Hi⟩
          · change ((247/1980:ℚ):ℝ)≤u 2 ∧ u 2≤((1/3:ℚ):ℝ)
            push_cast
            exact ⟨hSplit1,h2Hi⟩
          · change ((0:ℚ):ℝ)≤u 3 ∧ u 3≤((0:ℚ):ℝ)
            push_cast
            exact ⟨h3Lo,h3Hi⟩
end

section
open HlawkaSchatten.Threshold
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 12000000

theorem explicitHighZeroCertificates : ExplicitHighZeroCertificates where
  box0 := by
    intro main x y hx hy
    fin_cases main
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p03 x y hx hy).2
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g40 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g3 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
  box10000 := by
    intro main x y hx hy
    fin_cases main
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p14 x y hx hy).2.2
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p15 x y hx hy).1
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g47 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
  box10001 := by
    intro main x y hx hy
    fin_cases main
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p15 x y hx hy).2.2
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g36 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g38 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
  box100100 := by
    intro main x y hx hy
    fin_cases main
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p21 x y hx hy).2.2.2
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p18 x y hx hy).1
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g27 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
  box10010100 := by
    intro main x y hx hy
    fin_cases main
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p24 x y hx hy).2.2.1
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p14 x y hx hy).2.1
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g30 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
  box10010101 := by
    intro main x y hx hy
    fin_cases main
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p22 x y hx hy).2.2.2.2
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p10 x y hx hy).1
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g2 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
  box1001011 := by
    intro main x y hx hy
    fin_cases main
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p11 x y hx hy).2.2
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p06 x y hx hy).2
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g0 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
  box1001100 := by
    intro main x y hx hy
    fin_cases main
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p22 x y hx hy).2.2.1
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p18 x y hx hy).2.2
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g17 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
  box10011010 := by
    intro main x y hx hy
    fin_cases main
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p22 x y hx hy).2.2.2.1
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p05 x y hx hy).2
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g9 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
  box10011011 := by
    intro main x y hx hy
    fin_cases main
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p22 x y hx hy).2.1
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g45 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g7 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
  box1001110 := by
    intro main x y hx hy
    fin_cases main
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p23 x y hx hy).1
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p15 x y hx hy).2.1
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g29 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
  box1001111 := by
    intro main x y hx hy
    fin_cases main
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p23 x y hx hy).2.2.1
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p01 x y hx hy).2
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g1 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
  box1010000 := by
    intro main x y hx hy
    fin_cases main
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p21 x y hx hy).2.1
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p17 x y hx hy).2.2
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g12 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
  box10100010 := by
    intro main x y hx hy
    fin_cases main
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p13 x y hx hy).2.2
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p20 x y hx hy).1
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g4 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
  box10100011 := by
    intro main x y hx hy
    fin_cases main
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p20 x y hx hy).2.1
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p09 x y hx hy).2
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g28 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
  box10100100 := by
    intro main x y hx hy
    fin_cases main
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p12 x y hx hy).2.2
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g39 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g6 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
  box10100101 := by
    intro main x y hx hy
    fin_cases main
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p12 x y hx hy).1
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
      · exact H 8
      · exact H 9
      · exact H 10
      · exact H 11
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g32 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
      · exact H 8
      · exact H 9
      · exact H 10
      · exact H 11
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g5 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
      · exact H 8
      · exact H 9
      · exact H 10
      · exact H 11
  box10100110 := by
    intro main x y hx hy
    fin_cases main
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p21 x y hx hy).1
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
      · exact H 8
      · exact H 9
      · exact H 10
      · exact H 11
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g44 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
      · exact H 8
      · exact H 9
      · exact H 10
      · exact H 11
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g11 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
      · exact H 8
      · exact H 9
      · exact H 10
      · exact H 11
  box10100111 := by
    intro main x y hx hy
    fin_cases main
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p21 x y hx hy).2.2.1
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p10 x y hx hy).2
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g22 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
  box10101000 := by
    intro main x y hx hy
    fin_cases main
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p12 x y hx hy).2.1
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p14 x y hx hy).1
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g24 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
  box10101001 := by
    intro main x y hx hy
    fin_cases main
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p07 x y hx hy).2
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
      · exact H 8
      · exact H 9
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g26 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
      · exact H 8
      · exact H 9
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g21 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
      · exact H 8
      · exact H 9
  box10101010 := by
    intro main x y hx hy
    fin_cases main
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p11 x y hx hy).2.1
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
      · exact H 8
      · exact H 9
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p18 x y hx hy).2.1
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
      · exact H 8
      · exact H 9
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g34 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
      · exact H 8
      · exact H 9
  box10101011 := by
    intro main x y hx hy
    fin_cases main
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p16 x y hx hy).1
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p13 x y hx hy).1
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g33 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
  box10101100 := by
    intro main x y hx hy
    fin_cases main
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p02 x y hx hy).2
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p04 x y hx hy).1
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g15 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
  box10101101 := by
    intro main x y hx hy
    fin_cases main
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p16 x y hx hy).2.1
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g42 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g14 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
  box10101110 := by
    intro main x y hx hy
    fin_cases main
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p16 x y hx hy).2.2
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p08 x y hx hy).1
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g13 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
  box10101111 := by
    intro main x y hx hy
    fin_cases main
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p22 x y hx hy).1
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p01 x y hx hy).1
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g8 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
  box1011 := by
    intro main x y hx hy
    fin_cases main
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p00 x y hx hy).2
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
      · exact H 8
      · exact H 9
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p11 x y hx hy).1
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
      · exact H 8
      · exact H 9
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g10 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
      · exact H 8
      · exact H 9
  box11000 := by
    intro main x y hx hy
    fin_cases main
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g37 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p00 x y hx hy).1
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p03 x y hx hy).1
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
  box11001000 := by
    intro main x y hx hy
    fin_cases main
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p20 x y hx hy).2.2.2
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p13 x y hx hy).2.1
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g20 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
  box11001001 := by
    intro main x y hx hy
    fin_cases main
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p24 x y hx hy).2.2.2.2
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p07 x y hx hy).1
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g18 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
  box11001010 := by
    intro main x y hx hy
    fin_cases main
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p24 x y hx hy).1
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
      · exact H 8
      · exact H 9
      · exact H 10
      · exact H 11
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p17 x y hx hy).1
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
      · exact H 8
      · exact H 9
      · exact H 10
      · exact H 11
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g35 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
      · exact H 8
      · exact H 9
      · exact H 10
      · exact H 11
  box11001011 := by
    intro main x y hx hy
    fin_cases main
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p24 x y hx hy).2.2.2.1
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p09 x y hx hy).1
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g16 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
  box11001100 := by
    intro main x y hx hy
    fin_cases main
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p23 x y hx hy).2.2.2.1
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
      · exact H 8
      · exact H 9
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p17 x y hx hy).2.1
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
      · exact H 8
      · exact H 9
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g25 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
      · exact H 8
      · exact H 9
  box11001101 := by
    intro main x y hx hy
    fin_cases main
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p24 x y hx hy).2.1
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
      · exact H 8
      · exact H 9
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p06 x y hx hy).1
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
      · exact H 8
      · exact H 9
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g19 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
      · exact H 8
      · exact H 9
  box1100111 := by
    intro main x y hx hy
    fin_cases main
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p23 x y hx hy).2.2.2.2
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p19 x y hx hy).1
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g31 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
  box1101 := by
    intro main x y hx hy
    fin_cases main
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p23 x y hx hy).2.1
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p19 x y hx hy).2.1
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g41 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
  box11100 := by
    intro main x y hx hy
    fin_cases main
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p20 x y hx hy).2.2.1
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p08 x y hx hy).2
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g43 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
      · exact H 6
      · exact H 7
  box11101 := by
    intro main x y hx hy
    fin_cases main
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p19 x y hx hy).2.2
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p05 x y hx hy).1
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g46 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
  box1111 := by
    intro main x y hx hy
    fin_cases main
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p04 x y hx hy).2
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g23 x y hx hy)
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5
    · obtain ⟨h,H⟩ := (HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p02 x y hx hy).1
      refine ⟨h,?_⟩
      intro i e
      fin_cases i <;> fin_cases e
      · exact H 0
      · exact H 1
      · exact H 2
      · exact H 3
      · exact H 4
      · exact H 5

theorem critical_budget_verified_explicit_high_zero :
    ∀ (w : Fin 4 → ℝ) (hs : (∑ i,w i)=1) (he₀ : 0≤w 3) (he₁ : w 3≤1/100)
    (hw21 : w 2≤w 1) (hw10 : w 1≤w 0)
    (hLargest : 9/20≤w 0/(1-w 3)) (hLo : 2/33≤w 2/(1-w 3)) (hHi : w 0/(1-w 3)≤49/99), ScalarBudget criticalQ w 1 :=
  critical_budget_explicit_high_zero explicitHighZeroCertificates
end

theorem solution :
    let B := fun v : Fin 4 → ℝ => ∃ a : Fin 3 → ℝ, (∀ j,0≤a j) ∧ (∑ j,a j)≤1 ∧
      ∀ x : Fin 3 → ℝ, ∃ h : ℝ,
        (∑ i,v i*|(![x 0+x 1+x 2,x 0-x 1-x 2,-x 0+x 1-x 2,-x 0-x 1+x 2] i-h)/2| ^
          (Real.log 3/Real.log 2)) ≤ ∑ j,a j*|x j|^(Real.log 3/Real.log 2)
    ∀ w : Fin 4 → ℝ, (∑ i,w i)=1 → 0≤w 3 → w 3≤1/100 → w 2≤w 1 → w 1≤w 0 →
      9/20≤w 0/(1-w 3) → 2/33≤w 2/(1-w 3) → w 0/(1-w 3)≤49/99 → B w := by
  intro B w hSum hZero hWidth h₂ h₁ hLargest hMin hMax
  exact critical_budget_verified_explicit_high_zero
    w hSum hZero hWidth h₂ h₁ hLargest hMin hMax

#print axioms solution
