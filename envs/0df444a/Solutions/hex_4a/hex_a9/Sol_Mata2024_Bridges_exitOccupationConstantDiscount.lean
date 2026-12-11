-- Prove2me | solution 1 for Mata2024.Bridges.exitOccupationConstantDiscount
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:43:05.369717+00:00
-- url     : https://prove2.me/submissions/07446a00-b307-4ae7-af59-61deb0bb3ed4

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_f2.hex_18.Thm_Mata2024_Bridges_shiftedFirstPassagesMeasurable
import Theorems.hex_89.hex_86.Thm_Mata2024_Bridges_occupationOuterIntegrable
import Theorems.hex_f8.hex_df.Thm_Noba2021_Bridges_bandExitClassification
import Theorems.hex_23.hex_13.Thm_Noba2021_Bridges_exitPayoffIntegrable
import Theorems.hex_23.hex_77.Thm_Noba2021_Bridges_competingLowerExitFromOccupation
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (α b x : ℝ) (hα : 0 < α) (hx : x∈Ioo 0 b) :
    phiDown M α b x = 1-phiUp M α b x-α*exitOccupation M α b x (fun _ => 1) := by
  let N : Noba2021.Model P F :=
    ⟨M.X,M.γ,M.σ2,M.ν,M.levy,M.adapted,M.triplet,M.natural,M.rightContinuous⟩
  let R (t : ℝ≥0) (ω : Ω) := x+M.X t ω
  let U := firstAbove R b
  let D := firstBelow R 0
  let T (ω : Ω) := min (U ω) (D ω)
  let A (ω : Ω) := if U ω<D ω then disc α (U ω) else 0
  let B (ω : Ω) := if D ω<U ω then disc α (D ω) else 0
  let O (ω : Ω) := ∫ t in Ici (0:ℝ),
    if (t.toNNReal:WithTop ℝ≥0)<T ω then Real.exp (-α*t) else 0
  obtain ⟨hU,hD⟩ := Mata2024.Bridges.shiftedFirstPassagesMeasurable M b x
  have hmT : Measurable (fun ω => (T ω : ℝ≥0∞)) := hU.min hD
  have hO : Integrable O P := by
    have H := Mata2024.Bridges.occupationOuterIntegrable P α hα
      (fun (_ : ℝ≥0) (_ : Ω) => (0:ℝ)) (fun _ => 0) T T (fun _ => 1) 1 zero_le_one
      measurable_const (fun _ => by simp) measurable_const hmT (Eventually.of_forall (fun _ => ⟨fun _ => rfl,rfl⟩))
    simpa only [O,mul_one] using H
  have hAB : ∀ᵐ ω ∂P, A ω+B ω=Noba2021.disc α (T ω) := by
    filter_upwards [M.levy.cadlag_ae] with ω ho
    have hb : 0<b := hx.1.trans hx.2
    have Hr : ∀ t, ContinuousWithinAt (fun s => R s ω) (Ici t) t :=
      fun t => continuousWithinAt_const.add (ho t).1
    have hz : R 0 ω ∈ Icc 0 b := by
      simpa only [R,congrFun M.levy.start_zero ω,add_zero] using ⟨hx.1.le,hx.2.le⟩
    have J := (Noba2021.Bridges.bandExitClassification (fun t => R t ω) b hb hz Hr).2.2.2
    change U ω=⊤ ∧ D ω=⊤ ∨
      (∃ s : ℝ≥0, U ω=(s:WithTop ℝ≥0) ∧ U ω<D ω) ∨
      (∃ s : ℝ≥0, D ω=(s:WithTop ℝ≥0) ∧ D ω<U ω) at J
    rcases J with ⟨hu,hd⟩|⟨s,hs,h⟩|⟨s,hs,h⟩
    · simp [A,B,T,hu,hd,Noba2021.disc]
    · simp only [A,B,T,if_pos h,if_neg h.not_gt,add_zero,min_eq_left h.le]
      rfl
    · simp only [A,B,T,if_pos h,if_neg h.not_gt,zero_add,min_eq_right h.le]
      rfl
  have H := Noba2021.Bridges.exitPayoffIntegrable N α b x hα.le
  have hOcc : ∀ᵐ ω ∂P, O ω = ∫ t in {t : ℝ | 0 ≤ t ∧ (t.toNNReal:WithTop ℝ≥0)<T ω},
      Real.exp (-α*t) := by
    apply Eventually.of_forall
    intro ω
    have hm : MeasurableSet {t : ℝ | 0 ≤ t ∧ (t.toNNReal:WithTop ℝ≥0)<T ω} :=
      measurableSet_Ici.inter (measurableSet_lt
        (measurable_coe_nnreal_ennreal.comp measurable_real_toNNReal) measurable_const)
    unfold O
    rw [← integral_indicator measurableSet_Ici,← integral_indicator hm]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro t
    by_cases hz : 0 ≤ t <;> by_cases ht : (t.toNNReal:WithTop ℝ≥0)<T ω <;>
      simp only [indicator_apply,mem_Ici,mem_setOf_eq,hz,ht,true_and,false_and,or_false,if_true,if_false]
  have Q := Noba2021.Bridges.competingLowerExitFromOccupation P α hα A B H.1 H.2 T hAB O hO hOcc
  simpa only [phiUp,phiDown,exitOccupation,occupation,A,B,O,T,U,D,R,mul_one] using Q
