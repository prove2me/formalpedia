-- Prove2me | solution 1 for GlobalTheory.T.trace_element_capelli_recursion
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T01:59:40.609104+00:00
-- url     : https://prove2.me/submissions/749c073e-3e80-4f1d-8846-9d5d4558967c

import Mathlib
import Definitions.hex_0e.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceElementCapelliRecursion
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_f7.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CapelliOperatorOnUnitaryCoefficientEqDerived
import Definitions.hex_b7.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceElementCapelliRecursionStatement
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_2e.hex_15.Thm_GlobalTheory_CompanionTheory_CapelliEigen_etr_apply_of_eigen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped InnerProductSpace
set_option maxHeartbeats 1000000
theorem solution : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (m : ℕ) (E : Fin (m + 1) → Fin (m + 1) → Module.End ℂ V), Formalism.REAL.GlRel E → ∀ (P : Polynomial ℂ) (v : V), (∀ u : ℂ, Formalism.REAL.qdet E u v = P.eval u • v) → ∀ (N : ℕ) (t : ℕ → ℂ), (∀ k < N, Formalism.REAL.etr E k v = t k • v) → Formalism.REAL.etr E N v = ((-1 : Polynomial ℂ) ^ N * ((Polynomial.X - Polynomial.C (m : ℂ)) ^ (N + 1) * ((P).comp (Polynomial.X + 1) - (P)) - (P) * ∑ k ∈ Finset.range N, Polynomial.C ((-1) ^ k * t k) * (Polynomial.X - Polynomial.C (m : ℂ)) ^ (N - k))).coeff (m + 1) • v := by
  first | exact @GlobalTheory.CompanionTheory.CapelliEigen.etr_apply_of_eigen | (intros; apply GlobalTheory.CompanionTheory.CapelliEigen.etr_apply_of_eigen <;> all_goals assumption)
