-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WhittakerTrans.rt_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:06:08.890306+00:00
-- url     : https://prove2.me/submissions/5847a14b-1b79-4075-97b8-3e2503dcb0ac

import Mathlib
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_d9.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerRightTranslation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.SchwartzSpaceL2
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhittakerTrans
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.WhittakerTrans
theorem _root_.solution {φ : (Fin 2 → F) → ℂ} (hφ : φ ∈ GodementSectionLocal.schwartzBruhat2 F)
    (k : GL (Fin 2) F) : rt φ k ∈ GodementSectionLocal.schwartzBruhat2 F :=
  ⟨hφ.1.comp_continuous (continuous_vecMul_gl k),
    hφ.2.comp_isClosedEmbedding (vecMulHomeo k).isClosedEmbedding⟩
end GlobalTheory.CompanionTheory.WhittakerTrans
