-- Prove2me | solution 1 for GlobalTheory.BlockDecompositionExistence.leviWh_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:33:53.453076+00:00
-- url     : https://prove2.me/submissions/ae9b7348-0357-4db7-bd02-5b1f5e13bde0

import Mathlib
import Definitions.hex_db.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigCongr
import Definitions.hex_de.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsColumnCharacterEigenSubmoduleNeBotStatement
import Definitions.hex_14.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviWhittakerColumnCharacterEigenVecMulNeBotStatement
import Definitions.hex_41.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockTriVecMulEqSinglePredStatement
import Definitions.hex_61.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCommOfIrreducibleMultiplicityLeOneStatement
import Definitions.hex_c7.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankCommonFixedLeOneOfCommutingHeckeStatement
import Definitions.hex_fd.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WhittakerSpaceDimFiniteGLLeOneStatement
import Definitions.hex_66.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankLeOne
import Theorems.hex_28.hex_18.Thm_GlobalTheory_BlockDecompositionExistence_eig_ne_bot
import Theorems.hex_c8.hex_9b.Thm_GlobalTheory_BlockDecompositionExistence_finrank_le_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BlockDecompositionExistence
open GlobalTheory.FinGL GlobalTheory.FinGL.LeviWh Formalism.L2.DIV Module
namespace GlobalTheory.BlockDecompositionExistence
theorem _root_.solution (F : Type) [Field F] [Fintype F] (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (r : ℕ) (V : Type)
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (b : Fin r → ℕ)
    (σ : Representation ℂ (blockTri (κ := F) b) V) (hσ : IsCuspDatum b σ) : leviWh ψ b σ = 1 := by
  refine le_antisymm (finrank_le_one ψ hψ b σ hσ) ?_
  exact Submodule.one_le_finrank_iff.2 (eig_ne_bot ψ hψ b σ hσ)
end GlobalTheory.BlockDecompositionExistence
