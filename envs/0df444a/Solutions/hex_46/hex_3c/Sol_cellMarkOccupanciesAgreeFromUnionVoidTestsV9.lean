-- Prove2me | solution 1 for cellMarkOccupanciesAgreeFromUnionVoidTestsV9
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T10:55:07.189263+00:00
-- url     : https://prove2.me/submissions/42a2fe1e-b251-46ce-ad55-44d371829f15

import Theorems.hex_04.hex_2f.Thm_finiteOccupancyLawDeterminedByJointVoidsV9
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω Ω' T E I J : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace T] [MeasurableSpace E] [Finite I] [Finite J]
    (P : Measure Ω) (Q : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (N : Ω → Measure (T × E)) (N' : Ω' → Measure (T × E))
    (hN : Measurable N) (hN' : Measurable N')
    (cell : I → Set T) (hCell : ∀ i, MeasurableSet (cell i))
    (B : J → Set E) (hB : ∀ j, MeasurableSet (B j))
    (hAgree : ∀ S : Finset (I × J),
      let marks (i : I) := ⋃ j ∈ {j : J | (i,j) ∈ S}, B j
      P {w | ∀ i, N w (cell i ×ˢ marks i) = 0} =
      Q {w | ∀ i, N' w (cell i ×ˢ marks i) = 0}) :
    Measure.map (fun w (a : I × J) => decide (N w (cell a.1 ×ˢ B a.2) ≠ 0)) P =
      Measure.map (fun w (a : I × J) => decide (N' w (cell a.1 ×ˢ B a.2) ≠ 0)) Q := by
  classical
  let occ {W : Type} (F : W → Measure (T × E)) (w : W) (a : I × J) :=
    decide (F w (cell a.1 ×ˢ B a.2) ≠ 0)
  have hMeas {W : Type} [MeasurableSpace W] (F : W → Measure (T × E)) (hF : Measurable F) :
      Measurable (occ F) := by
    apply measurable_pi_lambda
    intro a
    have hm : MeasurableSet {w | F w (cell a.1 ×ˢ B a.2) = 0} :=
      measurableSet_eq_fun ((Measure.measurable_coe ((hCell a.1).prod (hB a.2))).comp hF) measurable_const
    apply measurable_to_countable'
    intro b
    cases b
    · have he : (fun w => occ F w a) ⁻¹' {false} = {w | F w (cell a.1 ×ˢ B a.2) = 0} := by
        ext w
        simp [occ]
      rw [he]
      exact hm
    · have he : (fun w => occ F w a) ⁻¹' {true} = {w | F w (cell a.1 ×ˢ B a.2) = 0}ᶜ := by
        ext w
        simp [occ]
      rw [he]
      exact hm.compl
  change Measure.map (occ N) P = Measure.map (occ N') Q
  apply finiteOccupancyLawDeterminedByJointVoidsV9 P Q (occ N) (occ N') (hMeas N hN) (hMeas N' hN')
  intro S
  have hEq {W : Type} (F : W → Measure (T × E)) :
      {w | ∀ a ∈ S, occ F w a = false} =
      {w | ∀ i, F w (cell i ×ˢ (⋃ j ∈ {j : J | (i,j) ∈ S}, B j)) = 0} := by
    ext w
    simp only [Set.mem_ofPred_eq,occ,decide_eq_false_iff_not,not_ne_iff]
    have hUnion (i : I) : cell i ×ˢ (⋃ j ∈ {j : J | (i,j) ∈ S}, B j) =
        ⋃ j ∈ {j : J | (i,j) ∈ S}, cell i ×ˢ B j := by
      ext a
      simp only [Set.mem_prod,Set.mem_iUnion,Set.mem_ofPred_eq]
      constructor
      · rintro ⟨ht,j,hj,hb⟩
        exact ⟨j,hj,ht,hb⟩
      · rintro ⟨j,hj,ht,hb⟩
        exact ⟨ht,j,hj,hb⟩
    constructor
    · intro h i
      change F w (cell i ×ˢ (⋃ j ∈ {j : J | (i,j) ∈ S}, B j)) = 0
      rw [hUnion,measure_biUnion_null_iff (Set.to_countable _)]
      exact fun j hj => h (i,j) hj
    · intro h a ha
      have hi : F w (cell a.1 ×ˢ (⋃ j ∈ {j : J | (a.1,j) ∈ S}, B j)) = 0 := h a.1
      rw [hUnion,measure_biUnion_null_iff (Set.to_countable _)] at hi
      exact hi a.2 ha
  rw [hEq N,hEq N']
  exact hAgree S
