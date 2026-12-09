-- Prove2me | solution 1 for Noba2021.Bridges.exitPayoffsMonotone
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:11:50.437755+00:00
-- url     : https://prove2.me/submissions/c22c11d9-07a4-4d6f-af6b-88cdb220f094

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_86.hex_87.Thm_Noba2021_Bridges_adaptedCadlagModification
import Theorems.hex_a8.hex_e1.Thm_Noba2021_Bridges_competingExitPayoffMeasurable
import Theorems.hex_f1.hex_e4.Thm_Noba2021_Bridges_strictPassageOrder
import Theorems.hex_df.hex_6a.Thm_Noba2021_Bridges_discountedTwoExitOrder
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q a : ℝ) (hq : 0 ≤ q) :
    Monotone (phiUp M q a) ∧ Antitone (phiDown M q a) := by
  obtain ⟨Z,hZa,_,hZc,hZX⟩ := Noba2021.Bridges.adaptedCadlagModification M
  let W (X : ℝ≥0 → Ω → ℝ) (x : ℝ) (t : ℝ≥0) (ω : Ω) := x + X t ω
  let U (X : ℝ≥0 → Ω → ℝ) (x : ℝ) (ω : Ω) :=
    if firstAbove (W X x) a ω < firstBelow (W X x) 0 ω
    then disc q (firstAbove (W X x) a ω) else 0
  let D (X : ℝ≥0 → Ω → ℝ) (x : ℝ) (ω : Ω) :=
    if firstBelow (W X x) 0 ω < firstAbove (W X x) a ω
    then disc q (firstBelow (W X x) 0 ω) else 0
  have hd := Noba2021.Bridges.discountedTwoExitOrder q hq
  have hI (x : ℝ) : Integrable (U M.X x) P ∧ Integrable (D M.X x) P := by
    have hm (t : ℝ≥0) : Measurable (W Z x t) :=
      measurable_const.add ((hZa t).mono (F.le t) le_rfl)
    have hc (ω : Ω) (t : ℝ≥0) :
        ContinuousWithinAt (fun s => W Z x s ω) (Ici t) t :=
      continuousWithinAt_const.add ((hZc ω t).1)
    have hMeas := Noba2021.Bridges.competingExitPayoffMeasurable (W Z x) 0 a q hm hc
    have hEq : U Z x =ᵐ[P] U M.X x ∧ D Z x =ᵐ[P] D M.X x := by
      have h1 (ω : Ω) (ho : ∀ t, Z t ω = M.X t ω) :
          firstAbove (W Z x) a ω = firstAbove (W M.X x) a ω := by
        unfold firstAbove W
        congr 1
        ext t
        simp only [Set.mem_ofPred_eq,ho]
      have h2 (ω : Ω) (ho : ∀ t, Z t ω = M.X t ω) :
          firstBelow (W Z x) 0 ω = firstBelow (W M.X x) 0 ω := by
        unfold firstBelow W
        congr 1
        ext t
        simp only [Set.mem_ofPred_eq,ho]
      constructor <;> filter_upwards [hZX] with ω ho
      · simp only [U,h1 ω ho,h2 ω ho]
      · simp only [D,h1 ω ho,h2 ω ho]
    constructor
    · refine ((integrable_const (1:ℝ)).mono' hMeas.1.aestronglyMeasurable ?_).congr hEq.1
      refine Eventually.of_forall (fun ω => ?_)
      change ‖U Z x ω‖ ≤ 1
      unfold U
      split
      · rw [Real.norm_eq_abs,abs_of_nonneg (hd.2.1 _).1]
        exact (hd.2.1 _).2
      · simp
    · refine ((integrable_const (1:ℝ)).mono' hMeas.2.aestronglyMeasurable ?_).congr hEq.2
      refine Eventually.of_forall (fun ω => ?_)
      change ‖D Z x ω‖ ≤ 1
      unfold D
      split
      · rw [Real.norm_eq_abs,abs_of_nonneg (hd.2.1 _).1]
        exact (hd.2.1 _).2
      · simp
  have hU (x y : ℝ) (hxy : x ≤ y) (ω : Ω) :
      firstAbove (W M.X y) a ω ≤ firstAbove (W M.X x) a ω :=
    (Noba2021.Bridges.strictPassageOrder (W M.X x) (W M.X y) ω a a le_rfl
      (fun t => add_le_add hxy le_rfl)).1
  have hD (x y : ℝ) (hxy : x ≤ y) (ω : Ω) :
      firstBelow (W M.X x) 0 ω ≤ firstBelow (W M.X y) 0 ω :=
    (Noba2021.Bridges.strictPassageOrder (W M.X x) (W M.X y) ω 0 0 le_rfl
      (fun t => add_le_add hxy le_rfl)).2
  constructor
  · intro x y hxy
    exact integral_mono (hI x).1 (hI y).1 (fun ω => hd.2.2 _ _ _ _ (hU x y hxy ω) (hD x y hxy ω))
  · intro x y hxy
    exact integral_mono (hI y).2 (hI x).2 (fun ω => hd.2.2 _ _ _ _ (hD x y hxy ω) (hU x y hxy ω))
