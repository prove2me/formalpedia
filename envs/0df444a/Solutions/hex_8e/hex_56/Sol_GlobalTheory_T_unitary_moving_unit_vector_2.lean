-- Prove2me | solution 2 for GlobalTheory.T.unitary_moving_unit_vector
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:09:20.818649+00:00
-- url     : https://prove2.me/submissions/d5b36e01-cd0e-4264-a1b6-9790ebcb229c

import Mathlib
import Definitions.hex_75.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryMovingUnitVector
import Definitions.hex_71.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FreeCell
import Definitions.hex_8f.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryMovingUnitVectorStatement
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypUnit_cvec_unitary


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStage
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → ∀ (R : Type) [CommRing R] [Algebra F R] (x : Fin (M + 2) → R ⊗[F] E), IsUnit (x 0) → ∃ g : HA R σ (hypOne J), ∀ v : Fin (M + 2) → R ⊗[F] E, ((HA.mat R σ (hypOne J) g : GL (Fin (M + 2)) (R ⊗[F] E)) : Matrix (Fin (M + 2)) (Fin (M + 2)) (R ⊗[F] E)).mulVec v = cvec R σ J x v := by
  first | exact @GlobalTheory.CompanionTheory.WeilSiegel.HypUnit.cvec_unitary | exact GlobalTheory.CompanionTheory.WeilSiegel.HypUnit.cvec_unitary | (intros; apply GlobalTheory.CompanionTheory.WeilSiegel.HypUnit.cvec_unitary <;> assumption)
end _root_.GlobalTheory.T
