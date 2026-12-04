-- Prove2me | solution 1 for GlobalTheory.LastStepParam.entry_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:20:33.882888+00:00
-- url     : https://prove2.me/submissions/7e221b39-c67e-424b-8cd6-d335c39f56c6

import Mathlib
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TotalDegreeSubstFLe
import Definitions.hex_63.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HcParameterEAddHalfShiftLeBSucc
import Definitions.hex_42.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LastStepParametersPartitionExtendedByZeros
import Theorems.hex_90.hex_fa.Thm_GlobalTheory_ForcedWeights_entry_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.Chain GlobalTheory.CompactHowe Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LastStepParam
namespace GlobalTheory.LastStepParam
theorem _root_.solution {R : Ranks} (P : HCParam R) (j : ℕ) (y : ℚ) (h : IsEntry P j y) : ∃ z : ℤ, y = z := by
  rcases h with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, -, a, ha, rfl⟩
  · exact P.v_int i
  · exact GlobalTheory.ForcedWeights.entry_int P (.inr (.inl i))
  · exact GlobalTheory.ForcedWeights.entry_int P (.inr (.inr (i, ⟨a, ha⟩)))
end GlobalTheory.LastStepParam
