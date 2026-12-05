-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.source_terminal_overshoot_markov_subtraction
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:10:14.990306+00:00
-- url     : https://prove2.me/submissions/f75bd064-397e-4d1a-b32a-af5104d2a5c9

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Definitions.hex_a1.hex_51.Def_AvramDividend_Classical_TwoSidedExit
import Theorems.hex_29.hex_7b.Thm_Kyprianou_Ch08_StageB_source_result81_filtered_avram_model
import Theorems.hex_1b.hex_19.Thm_Kyprianou_Ch08_StageB_source_result81_positive_open_clock_eq_all_times
import Theorems.hex_16.hex_d2.Thm_Kyprianou_Ch08_StageB_source_result81_uncapped_real_avram_stopped_reward
import Theorems.hex_7c.hex_4f.Thm_Kyprianou_Ch08_StageB_source_result81_uncapped_strict_isoA_integrable_bounds
import Theorems.hex_63.hex_e1.Thm_Kyprianou_Ch08_StageB_source_terminal_overshoot_path_reward
import Theorems.hex_e2.hex_09.Thm_Kyprianou_Ch08_StageB_source_terminal_overshoot_restart_split

open MeasureTheory Filter Set AvramDividend.Classical Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (Ω : Type) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (x a y : ℝ) (ha : 0 < a) (hxa : x ≤ a) :
    let L := tauMinus (shifted D.X x) 0
    let U := tauPlus (shifted D.X x) a
    let E (b : ℝ) := {w | let T := tauMinus (shifted D.X b) 0 w
      T ≠ ⊤ ∧ -(b + D.X (T.untopD 0) w) ≤ y}
    (P {w | L w < U w ∧ -(x + D.X ((L w).untopD 0) w) ≤ y}).toReal =
      (P (E x)).toReal - (P {w | U w < L w}).toReal * (P (E a)).toReal := by
  classical
  let L := tauMinus (shifted D.X x) 0
  let U := tauPlus (shifted D.X x) a
  let E (b : ℝ) := {w | let T := tauMinus (shifted D.X b) 0 w
    T ≠ ⊤ ∧ -(b + D.X (T.untopD 0) w) ≤ y}
  let Low := {w | L w < U w ∧ -(x + D.X ((L w).untopD 0) w) ≤ y}
  let Up := {w | U w < L w}
  obtain ⟨F, A, hPath, _⟩ := source_result81_filtered_avram_model Ω P D ψ hψ
  obtain ⟨rx, hmx, hbx, hsx⟩ := source_terminal_overshoot_path_reward x y
  obtain ⟨ra, hma, hba, hsa⟩ := source_terminal_overshoot_path_reward a y
  let UA := twoSidedExitUpTime A (a-x)
  let LA := twoSidedExitDownTime A (-x)
  let V := fun w => (UA w).toNNReal
  let pay (w : Ω) := if UA w < LA w then ra (fun s => A.X (V w + s) w - A.X (V w) w) else 0
  let weight (w : Ω) := if UA w < LA w then (1 : ℝ) else 0
  let bX := fun w => rx (fun t => A.X t w)
  let bA := fun w => ra (fun t => A.X t w)
  have hLin : ∀ w, LA w = tauMinus (shifted A.X x) 0 w := by
    intro w
    have he : LA w = sInf {t : ℝ≥0∞ | ∃ u : ℝ≥0,
        0 < u ∧ (u : ℝ≥0∞) = t ∧ A.X u w < -x} :=
      (source_result81_positive_open_clock_eq_all_times
        (fun t => A.X t w) (Iio (-x)) isOpen_Iio (A.rightCont w)).symm
    refine he.trans ?_
    change sInf {t : WithTop ℝ≥0 | ∃ u : ℝ≥0,
      0 < u ∧ (u : WithTop ℝ≥0) = t ∧ A.X u w < -x} = _
    unfold tauMinus shifted
    congr 1
    ext t
    simp only [mem_setOf_eq, mem_Iio]
    apply exists_congr
    intro s
    exact ⟨fun h => ⟨h.1,h.2.1,by linarith [h.2.2]⟩,
      fun h => ⟨h.1,h.2.1,by linarith [h.2.2]⟩⟩
  have hUin : ∀ w, UA w = tauPlus (shifted A.X x) a w := by
    intro w
    have he : UA w = sInf {t : ℝ≥0∞ | ∃ u : ℝ≥0,
        0 < u ∧ (u : ℝ≥0∞) = t ∧ a-x < A.X u w} :=
      (source_result81_positive_open_clock_eq_all_times
        (fun t => A.X t w) (Ioi (a-x)) isOpen_Ioi (A.rightCont w)).symm
    refine he.trans ?_
    change sInf {t : WithTop ℝ≥0 | ∃ u : ℝ≥0,
      0 < u ∧ (u : WithTop ℝ≥0) = t ∧ a-x < A.X u w} = _
    unfold tauPlus shifted
    congr 1
    ext t
    simp only [mem_setOf_eq, mem_Ioi]
    apply exists_congr
    intro s
    exact ⟨fun h => ⟨h.1,h.2.1,by linarith [h.2.2]⟩,
      fun h => ⟨h.1,h.2.1,by linarith [h.2.2]⟩⟩
  have hClocks : ∀ᵐ w ∂P, UA w = U w ∧ LA w = L w := by
    filter_upwards [hPath] with w hw
    rw [hUin w, hLin w]
    unfold U L tauPlus tauMinus shifted
    simp only [hw]
    exact ⟨rfl,rfl⟩
  have hI (f : Ω → ℝ) (S : Set Ω) (hm : AEMeasurable f P)
      (he : f =ᵐ[P] S.indicator (fun _ => (1 : ℝ))) :
      (∫ w, f w ∂P) = (P S).toReal := by
    have hS : f ⁻¹' ({1} : Set ℝ) =ᵐ[P] S := by
      filter_upwards [he] with w hw
      apply propext
      change f w = 1 ↔ w ∈ S
      rw [hw]
      by_cases hs : w ∈ S <;> simp [hs]
    have hN : NullMeasurableSet S P :=
      (hm.nullMeasurableSet_preimage (measurableSet_singleton 1)).congr hS
    rw [integral_congr_ae he, integral_indicator₀ hN, integral_const]
    simp [measureReal_def]
  have hB (b : ℝ) (reward : (ℝ≥0 → ℝ) → ℝ)
      (hs : ∀ f : ℝ≥0 → ℝ, (∀ t, ContinuousWithinAt f (Ici t) t) →
        let T := tauMinus (fun s (_ : Unit) => b + f s) 0 ()
        reward f = if T ≠ ⊤ ∧ -(b + f (T.untopD 0)) ≤ y then 1 else 0) :
      (fun w => reward (fun t => A.X t w)) =ᵐ[P] (E b).indicator (fun _ => (1 : ℝ)) := by
    filter_upwards [hPath] with w hw
    rw [hs _ (A.rightCont w)]
    simp only [E, Set.indicator, mem_setOf_eq]
    congr 1
    simp only [tauMinus, shifted, hw]
  have hShift (w : Ω) (t : ℝ≥0) :
      ∀ s, ContinuousWithinAt (fun r => A.X (t+r) w - A.X t w) (Ici s) s := by
    intro s
    have hh : ContinuousWithinAt (fun r : ℝ≥0 => t+r) (Ici s) s :=
      (continuous_const.add continuous_id).continuousWithinAt
    exact ((A.rightCont w (t+s)).comp hh (fun r hr => by
      change t+s ≤ t+r
      simpa only [add_comm t s, add_comm t r] using add_le_add_left hr t)).sub continuousWithinAt_const
  have hInts (r : (ℝ≥0 → ℝ) → ℝ) (hm : Measurable r)
      (hb : ∀ f, 0 ≤ r f ∧ r f ≤ 1) :=
    source_result81_uncapped_strict_isoA_integrable_bounds A (-x) (a-x)
      (fun _ => (1 : ℝ)) measurable_const (fun _ => ⟨zero_le_one,le_rfl⟩) r hm hb
  have hwi : Integrable weight P := (hInts ra hma hba).1.1
  have hxi : Integrable bX P := (hInts rx hmx hbx).2.2.1
  have hai : Integrable bA P := (hInts ra hma hba).2.2.1
  have hPay : Integrable pay P ∧ (∫ w,pay w ∂P) = (∫ w,weight w ∂P)*(∫ w,bA w ∂P) := by
    simpa only [one_mul] using
      source_result81_uncapped_real_avram_stopped_reward A (-x) (a-x)
        (fun _ => (1 : ℝ)) measurable_const (fun _ => ⟨zero_le_one,le_rfl⟩) ra hma hba
  have hW : weight =ᵐ[P] Up.indicator (fun _ => (1 : ℝ)) := by
    filter_upwards [hClocks] with w hw
    have hEq : UA w < LA w ↔ w ∈ Up := by
      change (UA w : WithTop ℝ≥0) < (LA w : WithTop ℝ≥0) ↔ U w < L w
      rw [hw.1, hw.2]
      exact Iff.rfl
    by_cases h : w ∈ Up
    · rw [Set.indicator_of_mem h]
      simp only [weight, if_pos (hEq.mpr h)]
    · rw [Set.indicator_of_notMem h]
      simp only [weight, if_neg (mt hEq.mp h)]
  have hLow : (fun w => bX w - pay w) =ᵐ[P] Low.indicator (fun _ => (1 : ℝ)) := by
    filter_upwards [hPath, hClocks, hB x rx hsx,
      source_terminal_overshoot_restart_split Ω P D x a y ha hxa] with w hp hc hx hs
    change (bX w = (E x).indicator (fun _ => (1 : ℝ)) w) at hx
    let Z := fun (t s : ℝ≥0) => D.X (t+s) w - D.X t w
    let R := fun (t : ℝ≥0) => tauMinus (fun s (_ : Unit) => a + Z t s) 0 ()
    let b : ℝ≥0 := (U w).untopD 0
    let Q := R b ≠ ⊤ ∧ -(a + Z b ((R b).untopD 0)) ≤ y
    have hs' : w ∈ E x ↔ w ∈ Low ∨ (w ∈ Up ∧ Q) := hs
    have hno : w ∈ Up → w ∉ Low := fun h g => (show U w < L w from h).asymm g.1
    have hEq : UA w < LA w ↔ w ∈ Up := by
      change (UA w : WithTop ℝ≥0) < (LA w : WithTop ℝ≥0) ↔ U w < L w
      rw [hc.1, hc.2]
      exact Iff.rfl
    rw [hx]
    by_cases hu : w ∈ Up
    · have hv : V w = b := by
        dsimp [V,b]
        rw [hc.1] <;> rfl
      have hr : ra (fun s => A.X (V w+s) w - A.X (V w) w) = if Q then 1 else 0 := by
        rw [hsa _ (hShift w (V w)), hv]
        simp only [Q, R, Z, hp]
      have hu' : UA w < LA w := hEq.mpr hu
      simp only [pay, if_pos hu', hr, Set.indicator, hs', hu, true_and, hno hu, false_or, if_false]
      split <;> ring
    · have hu' : ¬ UA w < LA w := mt hEq.mp hu
      simp only [pay, if_neg hu', Set.indicator, hs', hu, false_and, or_false, sub_zero]
  calc
    (P Low).toReal = ∫ w, (bX w - pay w) ∂P :=
      (hI _ Low (hxi.sub hPay.1).aemeasurable hLow).symm
    _ = (∫ w,bX w ∂P) - (∫ w,pay w ∂P) := integral_sub hxi hPay.1
    _ = (P (E x)).toReal - (P Up).toReal * (P (E a)).toReal := by
      rw [hPay.2, hI _ (E x) hxi.aemeasurable (hB x rx hsx),
        hI _ Up hwi.aemeasurable hW, hI _ (E a) hai.aemeasurable (hB a ra hsa)]
