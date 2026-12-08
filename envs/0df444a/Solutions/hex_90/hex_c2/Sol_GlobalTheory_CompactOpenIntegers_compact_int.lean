-- Prove2me | solution 1 for GlobalTheory.CompactOpenIntegers.compact_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T03:58:15.742637+00:00
-- url     : https://prove2.me/submissions/b3d77c7d-04b6-489e-a81e-ec5db7932d82

import Definitions.hex_11.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HzUnit
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_eb.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_T2SpaceAdeleRingNumberField
import Theorems.hex_bf.hex_5c.Thm_GlobalTheory_CompactOpenIntegers_finite_res

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain NumberField Matrix Topology
open scoped TensorProduct Pointwise
noncomputable section
open GlobalTheory GlobalTheory.CompactOpenIntegers
variable (F : Type) [Field F] [NumberField F]
namespace GlobalTheory.CompactOpenIntegers
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) :
    IsCompact (v.adicCompletionIntegers F : Set (v.adicCompletion F)) := by
  have h : CompactSpace (Valued.integer (v.adicCompletion F)) := by
    rw [Valued.integer.compactSpace_iff_completeSpace_and_isDiscreteValuationRing_and_finite_residueField]
    refine ⟨?_, (inferInstance : IsDiscreteValuationRing (v.adicCompletionIntegers F)), finite_res F v⟩
    exact (Valued.isClosed_integer (v.adicCompletion F)).completeSpace_coe
  exact isCompact_iff_compactSpace.2 h
end GlobalTheory.CompactOpenIntegers
