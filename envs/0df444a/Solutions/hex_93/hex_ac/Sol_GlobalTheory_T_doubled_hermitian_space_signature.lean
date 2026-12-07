-- Prove2me | solution 1 for GlobalTheory.T.doubled_hermitian_space_signature
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:14:41.494338+00:00
-- url     : https://prove2.me/submissions/e6f96d71-a80e-4159-b5de-f9a692a73294

import Mathlib
import Definitions.hex_40.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledHermitianSpaceSignature
import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_57.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompReixMemAdm
import Definitions.hex_51.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledHermitianSpaceSignatureStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_85.hex_b8.Thm_GlobalTheory_DblHerm_exists_isHerm_dbl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot GlobalTheory.DblBox
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E), B.IsGood σ → ∀ (n r s' : ℕ) (X : Spc F E n), X.IsHerm σ B r s' →
    ∀ X₂ : Spc F E (n + n), X₂.J = dblGram finSumFinEquiv X.J → X₂.L = sumLat finSumFinEquiv X.L X.L →
    (∀ w, X₂.θ w = blkMat finSumFinEquiv (X.θ w) (-X.θ w)) →
    ∃ bas, (Spc.mk X₂.J X₂.L X₂.θ bas).IsHerm σ B (r + s') (s' + r) := by
  first | exact @GlobalTheory.DblHerm.exists_isHerm_dbl | exact GlobalTheory.DblHerm.exists_isHerm_dbl | (intros; apply GlobalTheory.DblHerm.exists_isHerm_dbl <;> assumption)
end _root_.GlobalTheory.T
