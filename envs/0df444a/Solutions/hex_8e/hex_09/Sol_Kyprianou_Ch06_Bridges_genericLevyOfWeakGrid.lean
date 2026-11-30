-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.genericLevyOfWeakGrid
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T11:56:06.513702+00:00
-- url     : https://prove2.me/submissions/9d63a67c-b230-471e-aff2-698422491b30

import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Topology.ContinuousOn
import Mathlib.Tactic
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Theorems.hex_28.hex_f4.Thm_Kyprianou_Ch06_Bridges_genericStationaryIncrements
import Theorems.hex_62.hex_2e.Thm_Kyprianou_Ch06_Bridges_genericCadlag
import Theorems.hex_86.hex_3c.Thm_Kyprianou_Ch06_Bridges_genericZeroNormalisation

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

/-- All published IsLevyProcess requirements follow for the pointwise-normalised
process once the remaining weak-grid independent-increments obligation is known. -/
theorem solution
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E] [AddGroup E] [MeasurableSub₂ E] [TopologicalSpace E]
    (P : Measure Ω) (X : NNReal → Ω → E)
    (hmeas : ∀ t : NNReal, Measurable (X t))
    (hzero : ∀ᵐ ω ∂P, X 0 ω = 0)
    (hlaw : ∀ s t : NNReal,
      P.map (fun ω => X (s + t) ω - X s ω) = P.map (X t))
    (hindep : ProbabilityTheory.HasIndependentIncrements X P)
    (hregular : ∀ᵐ ω ∂P, ∀ t : NNReal,
      ContinuousWithinAt (fun u : NNReal => X u ω) (Set.Ici t) t ∧
      (t = 0 ∨ ∃ x : E,
        Tendsto (fun u : NNReal => X u ω)
          (nhdsWithin t (Set.Iio t)) (nhds x))) :
    ProbabilityTheory.IsLevyProcess
      (fun t ω => if t = 0 then (0 : E) else X t ω) P := by
  let Y : NNReal → Ω → E := fun t ω => if t = 0 then 0 else X t ω
  have hAE : ∀ᵐ ω ∂P, ∀ t : NNReal, Y t ω = X t ω :=
    Kyprianou.Ch06.Bridges.genericZeroNormalisation P X hzero
  have hYmeas : ∀ t : NNReal, Measurable (Y t) := by
    intro t
    by_cases ht : t = 0
    · subst t
      simpa [Y] using (measurable_const : Measurable (fun _ : Ω => (0 : E)))
    · simpa [Y, ht] using hmeas t
  have hYzero : ∀ᵐ ω ∂P, Y 0 ω = 0 := by
    exact Filter.Eventually.of_forall (fun ω => by simp [Y])
  have hmap (t : NNReal) : P.map (Y t) = P.map (X t) := by
    apply Measure.map_congr
    filter_upwards [hAE] with ω hω
    exact hω t
  have hincrements (s t : NNReal) :
      P.map (fun ω => Y (s + t) ω - Y s ω) =
        P.map (fun ω => X (s + t) ω - X s ω) := by
    apply Measure.map_congr
    filter_upwards [hAE] with ω hω
    rw [hω (s + t), hω s]
  have hYlaw (s t : NNReal) :
      P.map (fun ω => Y (s + t) ω - Y s ω) = P.map (Y t) :=
    (hincrements s t).trans ((hlaw s t).trans (hmap t).symm)
  have hYstat : ProbabilityTheory.HasStationaryIncrements Y P :=
    Kyprianou.Ch06.Bridges.genericStationaryIncrements P Y hYmeas hYzero hYlaw
  have hYindep : ProbabilityTheory.HasIndependentIncrements Y P := by
    intro n ts hts
    have heq : ∀ i : Fin n,
        (fun ω => X (ts i.succ) ω - X (ts i.castSucc) ω) =ᵐ[P]
        (fun ω => Y (ts i.succ) ω - Y (ts i.castSucc) ω) := by
      intro i
      filter_upwards [hAE] with ω hω
      rw [hω (ts i.succ), hω (ts i.castSucc)]
    exact (hindep n ts hts).congr heq
  have hYcadlag : ∀ᵐ ω ∂P,
      ProbabilityTheory.IsCadlag (fun t => Y t ω) := by
    have hCadX := Kyprianou.Ch06.Bridges.genericCadlag P X hregular
    filter_upwards [hAE, hCadX] with ω hω hcad
    have heq : (fun t => Y t ω) = (fun t => X t ω) := funext hω
    simpa [heq] using hcad
  exact ⟨by funext ω; simp [Y], hYindep, hYstat, hYcadlag⟩
