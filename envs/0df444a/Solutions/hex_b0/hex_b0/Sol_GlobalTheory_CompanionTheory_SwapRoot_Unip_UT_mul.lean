-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SwapRoot.Unip.UT.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:02:19.309975+00:00
-- url     : https://prove2.me/submissions/c0d97dc2-6243-43f0-ad7b-77c549adc62a

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_03.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjTransposeAntidiagFixed
import Definitions.hex_55.hex_dc.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_UnitaryRootEmbedding
import Definitions.hex_9f.hex_75.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_UpperTriangular
import Definitions.hex_0c.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReflectionRootUnipotentShift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct GlobalTheory.CompanionTheory.SwapRoot
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SwapRoot GlobalTheory.CompanionTheory.SwapRoot.Unip
variable {L : Type} [Field L] {n : ℕ}
namespace GlobalTheory.CompanionTheory.SwapRoot.Unip
namespace UT
theorem _root_.solution {A B : Matrix (Fin n) (Fin n) L} (hA : UT A) (hB : UT B) : UT (A * B) := by
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rcases lt_or_ge k i with h | h
    · rw [hA.1 i k h, zero_mul]
    · rw [hB.1 k j (lt_of_lt_of_le hij h), mul_zero]
  · rw [Matrix.mul_apply, Fintype.sum_eq_single i]
    · rw [hA.2, hB.2, one_mul]
    · intro k hk
      rcases lt_or_gt_of_ne hk with h | h
      · rw [hA.1 i k h, zero_mul]
      · rw [hB.1 k i h, mul_zero]
end UT
end GlobalTheory.CompanionTheory.SwapRoot.Unip
