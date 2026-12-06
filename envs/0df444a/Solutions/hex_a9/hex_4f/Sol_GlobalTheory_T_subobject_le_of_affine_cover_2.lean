-- Prove2me | solution 2 for GlobalTheory.T.subobject_le_of_affine_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:22:52.268865+00:00
-- url     : https://prove2.me/submissions/7bf76afd-56b0-456f-9806-e679dd90aa27

import Mathlib
import Definitions.hex_fb.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectLeOfAffineCover
import Definitions.hex_e0.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowIdeal
import Definitions.hex_41.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectLeOfAffineCoverStatement
import Theorems.hex_50.hex_85.Thm_GlobalTheory_CompanionTheory_GE_le_of_secs_subset_cover


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {X : Scheme.{0}} {E : X.Modules} [E.IsQuasicoherent] (S T : Subobject E), (S : X.Modules).IsQuasicoherent → (T : X.Modules).IsQuasicoherent → ∀ {ι : Type} (V : ι → X.Opens), (∀ i, IsAffineOpen (V i)) → iSup V = ⊤ → (∀ i, secs S (V i) ⊆ secs T (V i)) → S ≤ T := by
  first | exact @GlobalTheory.CompanionTheory.GE.le_of_secs_subset_cover | exact GlobalTheory.CompanionTheory.GE.le_of_secs_subset_cover | (intros; apply GlobalTheory.CompanionTheory.GE.le_of_secs_subset_cover <;> assumption)
end _root_.GlobalTheory.T
