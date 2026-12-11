-- Prove2me | solution 1 for Kyprianou.Ch02.prmFiniteCompensatedStronglyAdaptedV1_clean
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-11T14:08:49.89659+00:00
-- url     : https://prove2.me/submissions/8ccc68a3-c2ef-4e9e-a241-c18ffc4f0b50

--
-- CLEAN RE-PUBLICATION (campaign round 59, route B6).
-- Original card   : Kyprianou.Ch02.prmFiniteCompensatedStronglyAdaptedV1
-- Original proof   : submission b83a2810-10b6-4824-8d9a-bbbf6f7bde6c by pageman (2026-12-10T03:21:27.090172+00:00)
-- Same statement, same mathematics.  The only change: the historical
-- decomposition rows that carried the false-as-typed children are not
-- reproduced, and every replaced child is referred to by its clean name.
-- Attribution: the proof above is the work of pageman.
--

import Mathlib
import Definitions.hex_5a.hex_63.Def_Kyprianou_Ch02_CompletedPoissonFiltration
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Theorems.hex_e1.hex_52.Thm_Kyprianou_Ch02_prmFiniteCompensatedStronglyAdaptedIntegrableV1_clean
import Theorems.hex_8d.hex_03.Thm_Kyprianou_Ch02_prmMarkedIntegralMeasurableLocalEvalSigmaV1
import Theorems.hex_ac.hex_82.Thm_Kyprianou_Ch02_prmPastLocalEvalSigmaLeCompletedFiltrationV1_clean
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

/-!
  Platform proof file for the card
  Kyprianou.Ch02.prmFiniteCompensatedStronglyAdaptedV1
  (815d2207-e37e-498c-bc18-2e4c41cbf06f).
  The statement is the platform-stored formal_statement verbatim,
  with the theorem name replaced by the platform contract name solution.
-/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ν : Measure ℝ) [SigmaFinite ν]
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P ν)
    (B : Set ℝ) (hB : MeasurableSet B)
    (hfinite : ν B < ⊤)
    (hfirst : Integrable (fun x : ℝ => x) (ν.restrict B))
    (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (hℱ : Kyprianou.Ch02.IsCompletedPoissonFiltration P ν N ℱ) :
    ∀ t : ℝ≥0, StronglyMeasurable[ℱ t] ((fun (t : ℝ≥0) ω =>
      (∫ z in (Set.Ioc (0 : ℝ) (t : ℝ) ×ˢ B), z.2 ∂(N.N ω)) -
      (t : ℝ) * (∫ x in B, x ∂ν)) t) := by
  intro t
  exact (Kyprianou.Ch02.prmFiniteCompensatedStronglyAdaptedIntegrableV1_clean
    P ν N B hB hfinite hfirst ℱ hℱ).1 t
