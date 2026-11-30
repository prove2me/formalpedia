-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TorusChar.tU_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T15:32:42.470548+00:00
-- url     : https://prove2.me/submissions/e25ba0fb-bfe8-4559-aae2-c85648df2df5

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_cb.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryCharacterFacts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TorusChar
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
variable {σ : L →+* L} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.CompanionTheory.TorusChar
theorem _root_.solution {ϖ : L} (h0 : ϖ ≠ 0) (hσ : σ ϖ = ϖ) (a : Fin (n / 2) → ℤ) :
    (((tU h0 hσ n a : GU σ n) : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) =
      Matrix.diagonal (fun i => ϖ ^ eps n a i) := rfl
end GlobalTheory.CompanionTheory.TorusChar
