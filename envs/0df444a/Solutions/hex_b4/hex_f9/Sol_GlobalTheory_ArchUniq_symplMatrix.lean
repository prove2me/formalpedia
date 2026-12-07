-- Prove2me | solution 1 for GlobalTheory.ArchUniq.symplMatrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:10:08.250557+00:00
-- url     : https://prove2.me/submissions/b19443da-4e47-4869-8b2e-5f919f18f43b

import Mathlib
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairingStdP
import Definitions.hex_7a.hex_e6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RealMetaplecticRepresentation
import Definitions.hex_42.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanSymplecticSplitting
import Definitions.hex_34.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPairingCoordinatesSchrodingerFollandStatement
import Definitions.hex_ac.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymplecticGroupMatrixOfPreservesPhaseSpaceStatement
import Definitions.hex_17.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetaplecticTransfer
import Theorems.hex_60.hex_99.Thm_GlobalTheory_T_exists_symplecticGroup_matrix_of_preserves_phaseSpaceForm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped SchwartzMap Matrix
noncomputable section
open GlobalTheory GlobalTheory.ArchUniq
open GlobalTheory.RealWeil
namespace GlobalTheory.ArchUniq
theorem _root_.solution : ∀ (l : Type) [Fintype l] [DecidableEq l] (ψ : (l ⊕ l → ℝ) →ₗ[ℝ] (l ⊕ l → ℝ)),
    (∀ w w', GlobalTheory.RealWeil.sympl (ψ w) (ψ w') = GlobalTheory.RealWeil.sympl w w') →
    ∃ M : Matrix.symplecticGroup l ℝ, ∀ w, (M : Matrix (l ⊕ l) (l ⊕ l) ℝ) *ᵥ w = ψ w := GlobalTheory.T.exists_symplecticGroup_matrix_of_preserves_phaseSpaceForm
end GlobalTheory.ArchUniq
