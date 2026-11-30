-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.EigLat.eigenLat_eq_diffLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:59:01.241243+00:00
-- url     : https://prove2.me/submissions/b3776db2-6094-47ab-bb45-77f782fe9978

import Mathlib
import Definitions.hex_51.hex_7e.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_EigenLatDifferent
import Definitions.hex_0f.hex_79.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProjSumSumEmbeddingsEqTrace
import Definitions.hex_7f.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DifferentGeneratorDualIntegral
import Definitions.hex_fa.hex_96.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_GeneralBFactThird
import Definitions.hex_be.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EigenLatticesDifferentStatementHolds
import Theorems.hex_9e.hex_67.Thm_GlobalTheory_CompanionTheory_Ar_EigLat_card_embeddings
import Theorems.hex_96.hex_af.Thm_GlobalTheory_CompanionTheory_Ar_EigLat_eigenLat_le
import Theorems.hex_26.hex_09.Thm_GlobalTheory_CompanionTheory_Ar_EigLat_diffLat_le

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
theorem _root_.solution : EigenLatDifferent.Statement := by
  intro E _ _ K _ _ ι hι N I hI s
  haveI : Finite (E →+* K) := Finite.of_injective (fun t : E →+* K => ι.comp t) (fun a b hab => by
    ext x
    exact ι.injective (DFunLike.congr_fun hab x))
  letI := Fintype.ofFinite (E →+* K)
  exact le_antisymm (eigenLat_le (card_embeddings ι hι) I hI s) (diffLat_le I s)
end GlobalTheory.CompanionTheory.Ar.EigLat
