-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CFin.Ratio.cnt_le_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T20:19:39.758941+00:00
-- url     : https://prove2.me/submissions/cbdbc648-0779-4f5a-9ce1-b7307d454c4a

import Mathlib
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_3e.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StabUpTo
import Definitions.hex_a4.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DeepConeWeightRatioBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.CompanionTheory.CFin
open Formalism.UG (cT)
open GlobalTheory.Orb (archMat)
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CFin GlobalTheory.CompanionTheory.CFin.Ratio
variable {r : ℕ} {c t₁ : ℝ} {t : Fin r → ℝ}
namespace GlobalTheory.CompanionTheory.CFin.Ratio
theorem _root_.solution (S : Finset (Fin r)) (i : Fin r) : cnt S i ≤ S.card := by
  unfold cnt
  exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
end GlobalTheory.CompanionTheory.CFin.Ratio
