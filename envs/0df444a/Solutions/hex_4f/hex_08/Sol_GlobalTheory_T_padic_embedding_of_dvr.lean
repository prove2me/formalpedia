-- Prove2me | solution 1 for GlobalTheory.T.padic_embedding_of_dvr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:38:41.525483+00:00
-- url     : https://prove2.me/submissions/4929787a-9959-4d9b-8a46-4b9910ac0343

import Mathlib
import Definitions.hex_35.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicEmbeddingOfDvr
import Mathlib
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_48.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicEmbeddingOfDvrStatement
import Theorems.hex_21.hex_c1.Thm_GlobalTheory_EmbedReadsValuation_exists_embedding_norm_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Pj
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {K : Type} [Field K] [NumberField K] (pl : HeightOneSpectrum (𝓞 K)) (p : ℕ) [Fact p.Prime], (p : 𝓞 K) ∈ pl.asIdeal → ∀ (T : CDVR) (io : K →+* T.Fr) (e : ℕ), OverLa pl T.V io e → T.FinRes → ∃ jm : T.Fr →+* ℂ_[p], ∀ z : T.Fr, z ≠ 0 → ‖jm z‖ = (p : ℝ) ^ (-((vV T.V z : ℝ) / (vV T.V (io (p : K)) : ℝ))) := by
  first | exact @GlobalTheory.EmbedReadsValuation.exists_embedding_norm_eq | exact GlobalTheory.EmbedReadsValuation.exists_embedding_norm_eq | (intros; apply GlobalTheory.EmbedReadsValuation.exists_embedding_norm_eq <;> assumption)
end _root_.GlobalTheory.T
