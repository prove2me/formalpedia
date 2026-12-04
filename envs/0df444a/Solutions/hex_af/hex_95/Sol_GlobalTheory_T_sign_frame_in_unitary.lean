-- Prove2me | solution 1 for GlobalTheory.T.sign_frame_in_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T18:04:53.193483+00:00
-- url     : https://prove2.me/submissions/101d8b1f-5d10-4964-894e-55de9b7f3d77

import Mathlib
import Definitions.hex_32.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SignFrameInUnitary
import Mathlib
import Definitions.hex_0f.hex_8b.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SingularValueFrame
import Definitions.hex_81.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDoubledHermitianSpaceRealPlace
import Definitions.hex_93.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoublingHeightAtRealPlaceLeOne
import Definitions.hex_96.hex_78.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SignFrameInUnitaryStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_37.hex_89.Thm_GlobalTheory_Core_SignFrame_isInU_inFrame


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.IndefiniteRowSideFullHecke.RealRankSubgroupMembership
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (w : InfinitePlace F) (τ : EmbOver E w) (ε : Fin n → Bool) (b : GL (Fin n) (w.Completion ⊗[F] E)), IsSignFrame σ J ε b → ∀ g : GArch σ J w, IsInU ε (inFrame σ J τ b g) := by
  first | exact @GlobalTheory.Core.SignFrame.isInU_inFrame | exact GlobalTheory.Core.SignFrame.isInU_inFrame | (intros; apply GlobalTheory.Core.SignFrame.isInU_inFrame <;> assumption)
end _root_.GlobalTheory.T
