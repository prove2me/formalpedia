-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RealTateConv.measurableEmbedding_units_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:15:15.728578+00:00
-- url     : https://prove2.me/submissions/48bfb702-0587-4839-ba75-3bb2b32735f0

import Mathlib
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_30.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanTateIntegral
import Theorems.hex_71.hex_eb.Thm_GlobalTheory_CompanionTheory_RealTateConv_range_units_val
import Theorems.hex_ca.hex_97.Thm_GroundTheory_LocalField_FormalGroup_IdealPoint_val_injective
import Theorems.hex_d5.hex_14.Thm_GroundTheory_LocalField_NormalLatticeData_val_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Ad3 Set Filter
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealTateConv
namespace GlobalTheory.CompanionTheory.RealTateConv
theorem _root_.solution : MeasurableEmbedding (Units.val : ℝˣ → ℝ) := by
  refine ⟨Units.val_injective, ?_, ?_⟩
  · exact measurable_iff_comap_le.2 le_rfl
  · intro s hs
    obtain ⟨t, ht, rfl⟩ := hs
    rw [Set.image_preimage_eq_inter_range, range_units_val]
    exact ht.inter (measurableSet_singleton 0).compl
end GlobalTheory.CompanionTheory.RealTateConv
