-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ChartBijOf.res_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T13:22:40.041321+00:00
-- url     : https://prove2.me/submissions/bac1b61a-6e7f-47f4-86af-990d0569de5b

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_d4.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InterEqBasicOpen
import Theorems.hex_93.hex_e6.Thm_CrystallineSemistableComparison_B_ClD_res


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChartBijOf
open CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] (F : C ⥤ ModuleCat.{0} R) {Q : ObjectProperty C} (hQ : Cosieve Q)
namespace GlobalTheory.CompanionTheory.ChartBijOf
theorem _root_.solution {U₀ U₁ U₂ : ObjectProperty C} (h : U₁ ≤ U₀) (h' : U₂ ≤ U₁) (h'' : U₂ ≤ U₀) (n : ℕ) (x : (RC F U₀ hQ).H n) :
    (RC.res F hQ h').mapH n ((RC.res F hQ h).mapH n x) = (RC.res F hQ h'').mapH n x := by
  induction x using Submodule.Quotient.induction_on with
  | _ z => rfl
end GlobalTheory.CompanionTheory.ChartBijOf
