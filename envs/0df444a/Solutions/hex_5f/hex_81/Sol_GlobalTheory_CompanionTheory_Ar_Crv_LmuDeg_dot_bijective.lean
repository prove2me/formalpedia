-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Crv.LmuDeg.dot_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:27:42.903125+00:00
-- url     : https://prove2.me/submissions/35e92d2d-5338-44eb-b149-f181c8823e1e

import Mathlib
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_08.hex_4a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GapCondExample
import Definitions.hex_50.hex_40.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualLatticeDegreeNeg
import Definitions.hex_f6.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LmuNumNonneg
import Definitions.hex_db.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ConjugateEigenSubDegreeEqStatement
import Definitions.hex_d1.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LieSubDegreeBoundByDualStatement
import Definitions.hex_5e.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DegreeSumEigenSubDegreesStatement
import Definitions.hex_6f.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SubDegreeBotAndMaxExistsStatement
import Definitions.hex_e7.hex_69.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigenFlagSlopeBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Crv
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Crv.LmuDeg
namespace GlobalTheory.CompanionTheory.Ar.Crv.LmuDeg
theorem _root_.solution (K : Type) [Field K] (d : ℕ) :
    Function.Bijective
      (dotProductBilin K K : (Fin d → K) →ₗ[K] (Fin d → K) →ₗ[K] K) := by
  have hi : Function.Injective
      (dotProductBilin K K : (Fin d → K) →ₗ[K] (Fin d → K) →ₗ[K] K) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    funext r
    have := LinearMap.congr_fun hx (Pi.single r 1)
    simpa [dotProductBilin_apply_apply] using this
  refine ⟨hi, ?_⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    simp [Subspace.dual_finrank_eq])).1 hi
end GlobalTheory.CompanionTheory.Ar.Crv.LmuDeg
