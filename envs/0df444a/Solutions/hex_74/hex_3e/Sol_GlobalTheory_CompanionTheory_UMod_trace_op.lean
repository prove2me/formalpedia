-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UMod.trace_op
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:32:54.197592+00:00
-- url     : https://prove2.me/submissions/1c5e65fb-b202-4d84-9a41-571420ca8657

import Mathlib
import Definitions.hex_e9.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SetupEig
import Definitions.hex_c8.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryModelHolds
import Theorems.hex_fd.hex_09.Thm_GlobalTheory_GalOfCusp_IsConjDual_trace


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory.Rg.BcB.F.Eig
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UMod
namespace GlobalTheory.CompanionTheory.UMod
theorem _root_.solution {d : ℕ} (P : Matrix (Fin d) (Fin d) ℂ) :
    LinearMap.trace ℂ _ ((op P : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) :
      EuclideanSpace ℂ (Fin d) →ₗ[ℂ] EuclideanSpace ℂ (Fin d)) = P.trace := by
  have : ((op P : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) :
      EuclideanSpace ℂ (Fin d) →ₗ[ℂ] EuclideanSpace ℂ (Fin d)) = Matrix.toEuclideanLin P := rfl
  rw [this, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq]
end GlobalTheory.CompanionTheory.UMod
