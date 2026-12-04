-- Prove2me | solution 1 for GlobalTheory.PsCo.PcEF.vandermonde_splits_compactNoncompact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T11:28:19.699866+00:00
-- url     : https://prove2.me/submissions/c99706b7-786c-4f61-900d-ac12a47b0636

import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_2c.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_VdmSplit
import Definitions.hex_1e.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeSplitsCompactNoncompact
import Theorems.hex_a1.hex_8d.Thm_GlobalTheory_PsCo_PcEF_VandermondeCompactNoncompactSplit_lhs_eq
import Theorems.hex_1f.hex_f6.Thm_GlobalTheory_PsCo_PcEF_VandermondeCompactNoncompactSplit_wden_eq
import Theorems.hex_d0.hex_24.Thm_GlobalTheory_PsCo_PcEF_VandermondeCompactNoncompactSplit_mode_eq
import Theorems.hex_92.hex_c3.Thm_GlobalTheory_PsCo_PcEF_VandermondeCompactNoncompactSplit_sign_eq
import Theorems.hex_b1.hex_fd.Thm_GlobalTheory_PsCo_PcEF_VandermondeCompactNoncompactSplit_swap_eq
import Theorems.hex_54.hex_f6.Thm_GlobalTheory_PsCo_PcEF_VandermondeCompactNoncompactSplit_mode_split
import Theorems.hex_b1.hex_58.Thm_GlobalTheory_PsCo_PcEF_VandermondeCompactNoncompactSplit_lhs_split
import Theorems.hex_19.hex_35.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_sign_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PsCo.PcEG
open Finset
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcEF
open VandermondeCompactNoncompactSplit
namespace GlobalTheory.PsCo.PcEF
theorem _root_.solution : VdmSplit := by
  intro n ε t
  rw [lhs_eq, wden_eq, mode_eq, mode_split, sign_eq, swap_eq, lhs_split]
  have hs : ((-1 : ℂ) ^ ReciprocityTheory.ChartRestriction.DS.TRGap.sDeg ε) * (-1) ^ ReciprocityTheory.ChartRestriction.DS.TRGap.sDeg ε = 1 := by
    rw [← mul_pow]; norm_num
  generalize (-1 : ℂ) ^ ReciprocityTheory.ChartRestriction.DS.TRGap.sDeg ε = s at hs ⊢
  linear_combination (-((∏ x : Fin n × Fin n, if x.1 < x.2 ∧ ε x.1 = ε x.2 then t x.1 - t x.2 else 1) *
    (∏ x : Fin n × Fin n, if ε x.1 = true ∧ ε x.2 = false ∧ x.1 < x.2 then t x.1 - t x.2 else 1) *
    ∏ x : Fin n × Fin n, if ε x.2 = true ∧ ε x.1 = false ∧ x.1 < x.2 then t x.1 - t x.2 else 1)) * hs
end GlobalTheory.PsCo.PcEF
