-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerG.iteratedRecordPathGeometry
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:49:53.802076+00:00
-- url     : https://prove2.me/submissions/3e93eaea-b778-47aa-bc39-b3bb5be08b7f

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.AEDisjoint
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Definitions.hex_c0.hex_c9.Def_Kyprianou_Ch05_RenewalEpochProcess
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
import Definitions.hex_42.hex_f5.Def_Kyprianou_Ch05_RiskConditionalPassage
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Theorems.hex_11.hex_72.Thm_Kyprianou_Ch04_exercise49StrictPassagePathFactsV1

open MeasureTheory Set Filter Function
open scoped ENNReal NNReal
set_option autoImplicit false
open MeasureTheory Set Filter
open Set MeasureTheory
open scoped NNReal ENNReal
open scoped ENNReal NNReal Topology
open MeasureTheory Set Function Filter ProbabilityTheory
open Kyprianou.Ch05

theorem solution
    (X : NNReal → ℝ) (h0 : X 0 = 0)
    (hc : ∀ t, ContinuousWithinAt X (Ici t) t)
    (c : (NNReal → ℝ) → WithTop NNReal)
    (j : (NNReal → ℝ) → ℝ) (R : (NNReal → ℝ) → (NNReal → ℝ))
    (hMaps : ∀ z : NNReal → ℝ, z 0 = 0 →
      (∀ t, ContinuousWithinAt z (Ici t) t) →
      c z = sInf {v : WithTop NNReal | ∃ t : NNReal,
        v = ↑t ∧ 0 < t ∧ z t < 0} ∧
      j z = -z ((c z).untopD 0) ∧
      R z = fun u => z ((c z).untopD 0+u)-z ((c z).untopD 0))
    (T : ℕ → NNReal) (S : ℕ → ℝ) (Z : ℕ → NNReal → ℝ)
    (hT0 : T 0 = 0) (hS0 : S 0 = 0) (hZ0 : Z 0 = X)
    (hT : ∀ n, T (n+1) = T n + (c (Z n)).untopD 0)
    (hS : ∀ n, S (n+1) = S n + j (Z n))
    (hZ : ∀ n, Z (n+1) = R (Z n)) :
    (∀ n, Z n = fun u => X (T n+u)-X (T n)) ∧
    (∀ n, S n = -X (T n)) ∧
    Monotone S ∧
    (∀ n, ∀ t, t < T (n+1) → -X t ≤ S n) ∧
    (∀ n, c (Z n) = ⊤ → ∀ t, -X t ≤ S n) ∧
    (∀ n, 0 < j (Z n) → T n < T (n+1)) := by
  have hShift (s : NNReal) :
      ∀ t, ContinuousWithinAt (fun u => X (s+u)-X s) (Ici t) t := by
    intro t
    have ha : Continuous (fun u : NNReal => s+u) := continuous_const.add continuous_id
    have hm : MapsTo (fun u : NNReal => s+u) (Ici t) (Ici (s+t)) :=
      fun u hu => by simpa [add_comm] using add_le_add_left hu s
    exact ((hc (s+t)).comp ha.continuousWithinAt hm).sub continuousWithinAt_const
  have hState (n : ℕ) : Z n = (fun u => X (T n+u)-X (T n)) ∧ S n = -X (T n) := by
    induction n with
    | zero => simp [hZ0,hT0,hS0,h0]
    | succ n ih =>
      have hm := hMaps (Z n) (by rw [ih.1]; simp) (by rw [ih.1]; exact hShift (T n))
      rw [hT,hS,hZ,hm.2.1,hm.2.2,ih.2]
      constructor
      · funext u
        simp [ih.1, add_assoc]
      · simp [ih.1]
        ring
  have hMaps' (n : ℕ) := hMaps (Z n) (by rw [(hState n).1]; simp)
    (by rw [(hState n).1]; exact hShift (T n))
  have hLocal (n : ℕ) :
      let a := (c (Z n)).untopD 0
      (∀ t, t < a → 0 ≤ Z n t) ∧ 0 ≤ j (Z n) := by
    intro a
    by_cases htop : c (Z n) = ⊤
    · have ha : a = 0 := by simp [a,htop,WithTop.untopD]
      rw [ha,(hMaps' n).2.1]
      have hz : (c (Z n)).untopD 0 = 0 := ha
      rw [hz]
      simp [(hState n).1]
    · have he : (a : WithTop NNReal) = c (Z n) := by
        dsimp [a]
        cases h : c (Z n) with
        | top => exact (htop h).elim
        | coe t => rfl
      have hp := Kyprianou.Ch04.exercise49StrictPassagePathFactsV1 (Z n)
        (by rw [(hState n).1]; simp)
        (by rw [(hState n).1]; exact hShift (T n)) a
        (he.trans (hMaps' n).1)
      refine ⟨hp.1,?_⟩
      rw [(hMaps' n).2.1]
      exact neg_nonneg.mpr hp.2
  have hMono : Monotone S := monotone_nat_of_le_succ fun n => by
    rw [hS]
    linarith [(hLocal n).2]
  have hBefore (n : ℕ) : ∀ t, t < T (n+1) → -X t ≤ S n := by
    induction n with
    | zero =>
      intro t ht
      rw [hT,hT0,zero_add] at ht
      have hh := (hLocal 0).1 t ht
      rw [hZ0] at hh
      rw [hS0]
      linarith
    | succ n ih =>
      intro t ht
      by_cases hlt : t < T (n+1)
      · exact (ih t hlt).trans (hMono (by omega : n ≤ n+1))
      · have hle : T (n+1) ≤ t := le_of_not_gt hlt
        rw [hT] at ht
        have hu : t-T (n+1) < (c (Z (n+1))).untopD 0 := by
          exact (tsub_lt_iff_left hle).2 (by simpa [add_comm] using ht)
        have h := (hLocal (n+1)).1 _ hu
        rw [(hState (n+1)).1] at h
        dsimp only at h
        rw [add_tsub_cancel_of_le hle] at h
        rw [(hState (n+1)).2]
        linarith
  refine ⟨fun n => (hState n).1,fun n => (hState n).2,hMono,hBefore,?_,?_⟩
  · intro n hn t
    by_cases ht : t < T n
    · cases n with
      | zero => rw [hT0] at ht; exact (not_lt_of_ge zero_le ht).elim
      | succ n => exact (hBefore n t ht).trans (hMono (by omega : n ≤ n+1))
    · have hle : T n ≤ t := le_of_not_gt ht
      have hnon (u : NNReal) : 0 ≤ Z n u := by
        by_contra! hneg
        have hu : 0 < u := by
          by_contra! hu
          have he : u = 0 := le_antisymm hu zero_le
          rw [he,(hState n).1] at hneg
          simp at hneg
        have hs : c (Z n) ≤ (u : WithTop NNReal) := by
          rw [(hMaps' n).1]
          exact sInf_le ⟨u,rfl,hu,hneg⟩
        rw [hn] at hs
        exact (not_le_of_gt (WithTop.coe_lt_top u)) hs
      have hh := hnon (t-T n)
      rw [(hState n).1] at hh
      dsimp only at hh
      rw [add_tsub_cancel_of_le hle] at hh
      rw [(hState n).2]
      linarith
  · intro n hpos
    rw [hT]
    apply lt_add_of_pos_right
    by_contra! hn
    have ha : (c (Z n)).untopD 0 = 0 := le_antisymm hn zero_le
    rw [(hMaps' n).2.1,ha,(hState n).1] at hpos
    simp at hpos
