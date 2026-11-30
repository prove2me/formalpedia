-- Prove2me | solution 1 for GlobalTheory.T.eigen_projector_field_embedding
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:22:41.840081+00:00
-- url     : https://prove2.me/submissions/ad4bf4bd-8c03-4d99-8d39-3e1298f2d403

import Mathlib
import Definitions.hex_de.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenProjectorFieldEmbedding
import Mathlib
import Definitions.hex_52.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenProjectorFieldEmbeddingStatement
import Theorems.hex_31.hex_d1.Thm_GlobalTheory_CompanionTheory_TraceProj_exists_eigen_projector


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (K : Type) [Field K] [CharZero K] (σ : 𝓞 E →+* K), ∃ (n : ℕ) (e : Fin n → 𝓞 E) (c : Fin n → K), ∑ k, c k * σ (e k) = 1 ∧ ∀ (L W : Type) [Field L] [AddCommGroup W] [Module L W] (j : K →+* L) (ρ : 𝓞 E →+* Module.End L W) (a : 𝓞 E) (w : W), ρ a (∑ k, j (c k) • ρ (e k) w) = j (σ a) • ∑ k, j (c k) • ρ (e k) w := by
  first | exact @GlobalTheory.CompanionTheory.TraceProj.exists_eigen_projector | exact GlobalTheory.CompanionTheory.TraceProj.exists_eigen_projector | (intros; apply GlobalTheory.CompanionTheory.TraceProj.exists_eigen_projector <;> assumption)
end _root_.GlobalTheory.T
