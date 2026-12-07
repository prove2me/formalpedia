-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GL2LocalData.wRepN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:40:41.986257+00:00
-- url     : https://prove2.me/submissions/05f22062-2abe-4b9a-bbdf-52d2980636e5

import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_99.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RWMulN
import Theorems.hex_1a.hex_df.Thm_GlobalTheory_CompanionTheory_GL2LocalData_WRepNProof_rW_mul_n

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
noncomputable section
namespace GlobalTheory.CompanionTheory.GL2LocalData
theorem _root_.solution : Ad3.K.GL2LocalData.WRepN := by
  intro F _ _ _ _ _ _ _ χ _ _ E _ _ _ _ _ _ _ hfin _ σ _ η _ g _ b Φ _
  exact GlobalTheory.CompanionTheory.GL2LocalData.WRepNProof.rW_mul_n hfin χ σ _ _ g b Φ
end GlobalTheory.CompanionTheory.GL2LocalData
