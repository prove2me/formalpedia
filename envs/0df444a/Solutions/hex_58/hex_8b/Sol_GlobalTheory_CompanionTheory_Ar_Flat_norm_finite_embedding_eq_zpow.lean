-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.norm_finite_embedding_eq_zpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:20:26.588341+00:00
-- url     : https://prove2.me/submissions/327a73b8-d5b6-4540-be6e-ee2422475509

import Mathlib
import Definitions.hex_ae.hex_93.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProdNormEmbeddingsEqAbsNorm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
namespace GlobalTheory.CompanionTheory.Ar.Flat
theorem _root_.solution (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (α : F) (k : ℤ)
    (h : v.valuation F α = WithZero.exp (-k)) :
    ‖FinitePlace.embedding v α‖ = (Ideal.absNorm v.asIdeal : ℝ) ^ (-k) := by
  rw [FinitePlace.norm_def', h, WithZeroMulInt.toNNReal_neg_apply _ (WithZero.exp_ne_zero (a := -k))]
  have hk : Multiplicative.toAdd (WithZero.unzero (WithZero.exp_ne_zero (a := -k))) = -k := rfl
  rw [hk, NNReal.coe_zpow]
  rfl
end GlobalTheory.CompanionTheory.Ar.Flat
