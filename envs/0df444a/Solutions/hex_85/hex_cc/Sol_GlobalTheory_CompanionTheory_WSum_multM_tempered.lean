-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WSum.multM_tempered
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T01:53:56.291833+00:00
-- url     : https://prove2.me/submissions/10b450d2-de56-4ec9-93df-4f606daa5459

import Mathlib
import Definitions.hex_46.hex_29.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilSiegelTheta_BigCellDefs
import Definitions.hex_e3.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousRs
import Definitions.hex_20.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanMultiplierTemperate
import Theorems.hex_02.hex_a6.Thm_GlobalTheory_CompanionTheory_WSum_tempered_quadForm
import Theorems.hex_c7.hex_c4.Thm_GlobalTheory_CompanionTheory_WSum_multM_eq_quadForm
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC
open GlobalTheory.CompanionTheory.WSum
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WSum
variable {D : D7} {r : ℕ}
namespace GlobalTheory.CompanionTheory.WSum
theorem _root_.solution : ∀ (D : D7) (r : ℕ) (θ : InfFam D), IsInfFam θ → ∀ (α : D.host.F) (V : HSp D) (a : HermE D r), ∃ q : (D.what₂.Tau → Fin V.rank → Fin r → ℂ) → ℂ, q.HasTemperateGrowth ∧ ∀ y, ((multM θ α V a y : ℝ) : ℂ) = q (fun τ i j => compAt θ τ y i j) := by
  intro D r θ hθ α V a
  refine ⟨fun X => ((quadForm D (algebraMap D.host.F D.host.E α) (HSpace.gram V) a.1 X : ℝ) : ℂ),
    tempered_quadForm D _ _ _, fun y => ?_⟩
  rw [multM_eq_quadForm hθ]
end GlobalTheory.CompanionTheory.WSum
