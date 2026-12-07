-- Prove2me | solution 1 for GlobalTheory.T.linearIndependent_unitary_action_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T10:29:10.707054+00:00
-- url     : https://prove2.me/submissions/0eae783a-d770-456f-a9ea-a10ba454e99f

import Mathlib
import Definitions.hex_5a.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LinearIndependentUnitaryActionIff
import Mathlib
import Definitions.hex_df.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianMeasureData
import Definitions.hex_d4.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LinearlyIndependentFramesOpenStatement
import Definitions.hex_ee.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LinearIndependentUnitaryActionIffStatement
import Theorems.hex_47.hex_11.Thm_GlobalTheory_CompanionTheory_WeilSiegel_Free_ActFree_actW_linearIndependent_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.PiLocalization₂ GlobalTheory.CompanionTheory.SW.StageF GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R] (σ : E →ₐ[F] E) (M n : ℕ) (J : Matrix (Fin M) (Fin M) E) (h : HA R σ J) (X : Fin n → Fin M → R ⊗[F] E), LinearIndependent (R ⊗[F] E) (actW R σ J h X) ↔ LinearIndependent (R ⊗[F] E) X := by
  first | exact @GlobalTheory.CompanionTheory.WeilSiegel.Free.ActFree.actW_linearIndependent_iff | exact GlobalTheory.CompanionTheory.WeilSiegel.Free.ActFree.actW_linearIndependent_iff | (intros; apply GlobalTheory.CompanionTheory.WeilSiegel.Free.ActFree.actW_linearIndependent_iff <;> assumption)
end _root_.GlobalTheory.T
