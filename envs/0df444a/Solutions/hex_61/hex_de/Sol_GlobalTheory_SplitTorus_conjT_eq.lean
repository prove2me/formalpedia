-- Prove2me | solution 1 for GlobalTheory.SplitTorus.conjT_eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:55:22.845513+00:00
-- url     : https://prove2.me/submissions/9303d3bd-3eb6-4fad-ad26-ac569a1c6e80

import Mathlib
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_a7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeviFactorInverseModulusProperties
import Definitions.hex_80.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HyperbolicPairSplitTorus
import Theorems.hex_94.hex_35.Thm_GlobalTheory_SplitTorus_jm_mul_self
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S GlobalTheory.FlagMeas GlobalTheory.RealInd
noncomputable section
open GlobalTheory GlobalTheory.SplitTorus
variable {n : ℕ} {ε : Fin n → Bool}
theorem solution {M N : Matrix (Fin n) (Fin n) ℂ} (hM : Mᴴ * Jm ε * M = Jm ε) (hMN : M * N = 1) :
    Mᴴ = Jm ε * N * Jm ε := by
  calc Mᴴ = Mᴴ * (Jm ε * (M * N) * Jm ε) := by rw [hMN, Matrix.mul_one, jm_mul_self, Matrix.mul_one]
    _ = (Mᴴ * Jm ε * M) * N * Jm ε := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hM]
