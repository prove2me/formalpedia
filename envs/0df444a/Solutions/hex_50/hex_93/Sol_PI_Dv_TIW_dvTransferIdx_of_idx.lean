-- Prove2me | solution 1 for PI.Dv.TIW.dvTransferIdx_of_idx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:19:03.550011+00:00
-- url     : https://prove2.me/submissions/09af8a27-e7d9-4dbf-9192-9427455d8df5

import Mathlib
import Definitions.hex_86.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TransferIndices_BlockMain
import Definitions.hex_f5.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TransferIndices_SumIndexFormula
import Definitions.hex_b4.hex_59.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TransferIndices_DvTransferIdxOfIdx
import Theorems.hex_3f.hex_4a.Thm_P2M_PI_Dv_TIW_volume_finite__4c8f653d0763
import Theorems.hex_92.hex_b8.Thm_PI_Dv_TIW_block_index_formula
import Theorems.hex_02.hex_d7.Thm_PI_Dv_TIW_dvTransferIdx_of
import Theorems.hex_6c.hex_a0.Thm_PI_Dv_TIW_sum_index_formula
import Theorems.hex_f1.hex_3b.Thm_PI_Dv_TIW_volume_nonneg
import Theorems.hex_e9.hex_1b.Thm_PI_Dv_TIW_volume_sum_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.Dv PI.Dv.TIW
namespace PI.Dv.TIW
theorem _root_.solution (hI : PI.Dv.IdxCalc) (hG : GrpData) : ∃ C : ℝ, PI.Dv.Conclusion4b C :=
  ⟨1, dvTransferIdx_of (block_index_formula hI) (sum_index_formula hI) hG volume_nonneg volume_finite' volume_sum_le⟩
end PI.Dv.TIW
