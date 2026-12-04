-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.PairMult.HCD.adZ_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:46:29.350715+00:00
-- url     : https://prove2.me/submissions/f9b47a2b-62d5-4fe0-95fd-a5f8325e95ad

import Mathlib
import Definitions.hex_35.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveWedgeHighestCoefficient
import Definitions.hex_c7.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvaluationGenerator

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PairMult GlobalTheory.CompanionTheory.PairMult.HCD
open Formalism.REAL (GlRel)
open CompanionTheory.D.LK (Pos)
variable {n : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.CompanionTheory.PairMult.HCD
theorem _root_.solution (Z T : Module.End ℂ V) : adZ Z T = Z * T - T * Z := rfl
end GlobalTheory.CompanionTheory.PairMult.HCD
