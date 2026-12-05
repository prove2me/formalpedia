-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.independentOwnIncrementOfAllComponentPastsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:41:35.228634+00:00
-- url     : https://prove2.me/submissions/ae1d618f-ee1a-4d97-8aa2-341e2680702d

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.PiSystem
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set Topology MeasurableSpace Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal BigOperators Topology
set_option autoImplicit false

theorem solution
    {Ω ι : Type} [mΩ : MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) [IsProbabilityMeasure P] (i : ι)
    (M G : ι → MeasurableSpace Ω) (Q : MeasurableSpace Ω)
    (hM : ∀ j, M j ≤ mΩ) (hG : ∀ j, G j ≤ M j) (hQ : Q ≤ M i)
    (hI : iIndep M P) (hOwn : Indep Q (G i) P) :
    Indep Q (⨆ j, G j) P := by
  classical
  let π : Set (Set Ω) := piiUnionInter (fun j => {B | MeasurableSet[G j] B}) univ
  have hg : generateFrom π = ⨆ j, G j := by
    simpa only [mem_univ, ciSup_unique, iSup_const] using
      generateFrom_piiUnionInter_measurableSet G (univ : Set ι)
  have hp : IsPiSystem π := isPiSystem_piiUnionInter _
    (fun j => @isPiSystem_measurableSet Ω (G j)) _
  refine IndepSets.indep (hQ.trans (hM i)) (iSup_le (fun j => (hG j).trans (hM j)))
    (@isPiSystem_measurableSet Ω Q) hp (@generateFrom_measurableSet Ω Q).symm hg.symm ?_
  rw [IndepSets_iff]
  intro B A hB hA
  rcases hA with ⟨S,_,E,hE,rfl⟩
  let E₀ := fun j => if j ∈ S then E j else univ
  have hE₀ (j : ι) : MeasurableSet[G j] (E₀ j) :=
    dite (j ∈ S) (fun hj => by simpa [E₀,hj] using hE j hj)
      (fun hj => by simp [E₀,hj])
  have he : (⋂ j ∈ S, E j) = ⋂ j, E₀ j := by
    ext w
    simp only [mem_iInter]
    constructor
    · intro h j
      by_cases hj : j ∈ S <;> simp [E₀,hj,h]
    · intro h j hj
      simpa [E₀,hj] using h j
  rw [he]
  let E₁ := Function.update E₀ i (B ∩ E₀ i)
  have hE₁ (j : ι) : MeasurableSet[M j] (E₁ j) := by
    by_cases hj : j = i
    · subst j
      simpa only [E₁, Function.update_self] using
        (hQ B hB).inter (hG i (E₀ i) (hE₀ i))
    · simpa only [E₁,Function.update_of_ne hj] using hG j (E₀ j) (hE₀ j)
  have hEq : B ∩ (⋂ j, E₀ j) = ⋂ j, E₁ j := by
    ext w
    simp only [mem_inter_iff,mem_iInter]
    constructor
    · rintro ⟨hB,hE⟩ j
      by_cases hj : j = i
      · subst j
        simp [E₁,hB,hE i]
      · simpa [E₁,Function.update_of_ne hj] using hE j
    · intro h
      have hi : w ∈ B ∧ w ∈ E₀ i := by simpa [E₁] using h i
      refine ⟨hi.1,?_⟩
      intro j
      by_cases hj : j = i
      · simpa [hj] using hi.2
      · simpa [E₁,Function.update_of_ne hj] using h j
  rw [hEq, hI.meas_iInter hE₁, hI.meas_iInter (fun j => hG j (E₀ j) (hE₀ j))]
  rw [← Finset.prod_erase_mul Finset.univ (fun j => P (E₁ j)) (Finset.mem_univ i),
    ← Finset.prod_erase_mul Finset.univ (fun j => P (E₀ j)) (Finset.mem_univ i)]
  have hProd : ∏ j ∈ Finset.univ.erase i, P (E₁ j) =
      ∏ j ∈ Finset.univ.erase i, P (E₀ j) := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [show E₁ j = E₀ j from Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _]
  rw [hProd, show E₁ i = B ∩ E₀ i from Function.update_self _ _ _,
    (Indep_iff _ _ _).mp hOwn B (E₀ i) hB (hE₀ i)]
  ac_rfl
