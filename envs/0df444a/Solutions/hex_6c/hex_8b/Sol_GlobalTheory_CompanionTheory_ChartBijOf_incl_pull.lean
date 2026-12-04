-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ChartBijOf.incl_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T13:13:13.687032+00:00
-- url     : https://prove2.me/submissions/a2497887-c76f-42e5-bcbd-2ae0b17dd30e

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_d4.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InterEqBasicOpen
import Theorems.hex_93.hex_e6.Thm_CrystallineSemistableComparison_B_ClD_res
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull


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
namespace GlobalTheory.CompanionTheory.ChartBijOf
theorem _root_.solution {K : Type} [Field K] {W Z Y : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of K)} {i : W ⟶ Z} {π : Y ⟶ Z}
    (a : ℕ) (hQ : Cosieve (On q i)) (hQ' : Cosieve (On (π ≫ q) (pullback.snd i π))) (V : Z.Opens)
    (D₀ D : Y.Opens) (hD : inU (π ≫ q) D ≤ inU (π ≫ q) D₀)
    (h : ∀ T, inU (π ≫ q) D₀ T → inU q V ((smS π rfl).G.obj T)) (h₁ : ∀ T, inU (π ≫ q) D T → inU q V ((smS π rfl).G.obj T))
    (h' : ∀ T, On (π ≫ q) (pullback.snd i π) T → On q i ((smS π rfl).G.obj T)) (x : (RC (G q a) (inU q V) hQ).H a) :
    (incl (G (π ≫ q) a) (inU (π ≫ q) D) hQ').mapH a ((RC.res (G (π ≫ q) a) hQ' hD).mapH a
      ((pullRC π rfl a (U := inU q V) (U' := inU (π ≫ q) D₀) hQ hQ' h h').mapH a x)) =
    (morV π rfl a h₁).pull a ((incl (G q a) (inU q V) hQ).mapH a x) := by
  induction x using Submodule.Quotient.induction_on with
  | _ z => rfl
end GlobalTheory.CompanionTheory.ChartBijOf
