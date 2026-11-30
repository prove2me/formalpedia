-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.EigLat.card_embeddings
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:18:59.03103+00:00
-- url     : https://prove2.me/submissions/126211c6-928a-42ca-93e9-432ca2bd4a9b

import Mathlib
import Definitions.hex_51.hex_7e.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_EigenLatDifferent
import Definitions.hex_0f.hex_79.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProjSumSumEmbeddingsEqTrace
import Definitions.hex_7f.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DifferentGeneratorDualIntegral
import Definitions.hex_fa.hex_96.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_GeneralBFactThird
import Definitions.hex_be.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EigenLatticesDifferentStatementHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.EigLat
open NumberField GroundTheory.Heights₂.Heights.NineStatements GlobalTheory.CompanionTheory.Ar
open scoped nonZeroDivisors
variable {E : Type} [Field E] [NumberField E] {K : Type} [Field K] [NumberField K] {N : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.EigLat
theorem _root_.solution [Fintype (E →+* K)] (ι : K →+* ℂ)
    (h : ∀ σ : E →+* ℂ, ∃ t : E →+* K, ι.comp t = σ) :
    Fintype.card (E →+* K) = Module.finrank ℚ E := by
  classical
  rw [← Embeddings.card E ℂ]
  refine Fintype.card_of_bijective (f := fun t : E →+* K => ι.comp t) ⟨fun a b hab => ?_, h⟩
  ext x
  exact ι.injective (DFunLike.congr_fun hab x)
end GlobalTheory.CompanionTheory.Ar.EigLat
