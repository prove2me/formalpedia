-- Prove2me | solution 1 for GlobalTheory.HermGauss.beta_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:40:16.060051+00:00
-- url     : https://prove2.me/submissions/0be776c9-20ad-4b8c-b0a1-53ca0d195c0d

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_ac.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdxEqRelIndex
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinsumNormNeg
import Definitions.hex_b8.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTraceOneIntegerConjDiffPrimeTo
import Definitions.hex_ed.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FrameEmbeddingUniqueFixedStatement
import Definitions.hex_ce.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AbsNormCmPrimeInertPrimeSignStatement
import Definitions.hex_3b.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumCompSurjective
import Definitions.hex_2f.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardMulCardOrth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.RatEqui GlobalTheory.InertParity
open scoped BigOperators Pointwise
open GlobalTheory GlobalTheory.HermGauss
variable {R : Type} [CommRing R] {σ : R →+* R} {M : Type} [AddCommGroup M] [Module R M]
  {φ : M → ℂ} {β : M → M → ℂ}
namespace GlobalTheory.HermGauss
theorem _root_.solution (h0 : ∀ x, φ x ≠ 0) (h1 : ∀ x y, φ (x + y) = φ x * φ y * β x y) (x y : M) :
    β x y = β y x := by
  have := h1 x y
  rw [add_comm, h1, mul_comm (φ y)] at this
  exact (mul_left_cancel₀ (mul_ne_zero (h0 x) (h0 y)) this).symm
end GlobalTheory.HermGauss
