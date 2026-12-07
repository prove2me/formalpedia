-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LFTrans.sTrans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:20:18.261485+00:00
-- url     : https://prove2.me/submissions/4d93d97e-946c-450d-9652-8c857796bc36

import Definitions.hex_20.hex_73.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_SSmoothW
import Definitions.hex_5a.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalSectionTranslation
import Theorems.hex_ff.hex_37.Thm_GlobalTheory_CompanionTheory_LFTrans_rtr_mem_SB
import Theorems.hex_51.hex_ac.Thm_GlobalTheory_CompanionTheory_LFTrans_Wp_mul_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFTrans
open Ad3 Ad3.LFS
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.LFTrans
theorem _root_.solution : Ad3.LFS.STrans := by
  intro F _ _ _ _ _ _ ψ W' Φ h hΦ
  exact ⟨rtr_mem_SB h hΦ, funext fun g => Wp_mul_right ψ W' Φ h g⟩
end GlobalTheory.CompanionTheory.LFTrans
