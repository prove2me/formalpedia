-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SiegelND.Integ.Arch.Bound.integral_eq_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:52:30.182573+00:00
-- url     : https://prove2.me/submissions/3405c414-43a0-445b-8b2c-625410435efb

import Mathlib
import Definitions.hex_70.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableHermC
import Definitions.hex_23.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TupCoordApply
import Definitions.hex_7c.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSeminormDiffSLe
import Definitions.hex_e1.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetConjUnitary
import Definitions.hex_4a.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PiDens
import Definitions.hex_e2.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanOrbitalIntegralHuaBound
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory.CompanionTheory.SiegelND.Integ.Arch
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.SiegelND.Integ GlobalTheory.CompanionTheory.SiegelND.Integ.Arch GlobalTheory.CompanionTheory.SiegelND.Integ.Arch.Bound
namespace GlobalTheory.CompanionTheory.SiegelND.Integ.Arch.Bound
theorem _root_.solution : ∀ (W : Type) [Fintype W] (n M : ℕ) (μ : Measure (W → Fin n → Fin M → ℂ)),
    μ.IsAddHaarMeasure → ∃ c : ℝ, 0 ≤ c ∧ ∀ F : (W → Fin n → Fin M → ℂ) → ℂ,
    ∫ X, F X ∂μ = (c : ℂ) * ∫ x : TupV W n M, F (tupCoord x) := by
  intro W _ n M μ hμ
  have hν : (Measure.map tupCoord (volume : Measure (TupV W n M))).IsAddHaarMeasure :=
    tupCoord.isAddHaarMeasure_map _
  obtain ⟨c, hc⟩ : ∃ c : NNReal, μ = c • Measure.map tupCoord (volume : Measure (TupV W n M)) :=
    ⟨_, Measure.isAddLeftInvariant_eq_smul μ (Measure.map tupCoord (volume : Measure (TupV W n M)))⟩
  refine ⟨(c : ℝ), NNReal.coe_nonneg _, fun F => ?_⟩
  have hemb : MeasurableEmbedding (tupCoord : TupV W n M → (W → Fin n → Fin M → ℂ)) :=
    tupCoord.toHomeomorph.measurableEmbedding
  rw [hc, integral_smul_nnreal_measure, hemb.integral_map, NNReal.smul_def, Complex.real_smul]
end GlobalTheory.CompanionTheory.SiegelND.Integ.Arch.Bound
