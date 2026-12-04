-- Prove2me | solution 1 for GlobalTheory.LastStepParam.entry_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:20:29.961957+00:00
-- url     : https://prove2.me/submissions/4df71750-7d5f-4406-8bfe-a197d94cb192

import Mathlib
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TotalDegreeSubstFLe
import Definitions.hex_63.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HcParameterEAddHalfShiftLeBSucc
import Definitions.hex_42.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LastStepParametersPartitionExtendedByZeros
import Theorems.hex_d1.hex_47.Thm_Formalism_L2_Col_RowPar_gap_be
import Theorems.hex_fd.hex_12.Thm_GlobalTheory_ForcedWeights_be
import Theorems.hex_dc.hex_df.Thm_GlobalTheory_ForcedWeights_eb
import Theorems.hex_7a.hex_1b.Thm_GlobalTheory_ForcedWeights_negb_lt_v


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
theorem _root_.solution {R : Ranks} (P : HCParam R) (k : Fin R.m) (hk : (k : ℕ) + 1 = R.m) (y : ℚ)
    (h : IsEntry P k y) : -P.e k + ((R.t : ℚ) + 3) / 2 ≤ y := by
  have h0 := P.gap_be k
  rcases h with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, hi, a, ha, rfl⟩
  · have := GlobalTheory.ForcedWeights.negb_lt_v P i k
    linarith
  · have := GlobalTheory.ForcedWeights.be P (i := i) (j := k) (by have := i.2; rw [Fin.le_def]; omega)
    linarith
  · have := GlobalTheory.ForcedWeights.eb P (i := i) (j := k) hi
    have ha' : (a : ℚ) + 1 ≤ R.t := by exact_mod_cast ha
    linarith
end GlobalTheory.LastStepParam
