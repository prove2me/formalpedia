-- Prove2me | solution 1 for MassDataIdxAdA.glK_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:48:15.97935+00:00
-- url     : https://prove2.me/submissions/cd729874-8783-4276-98c0-c509b8df4444

import Definitions.hex_ff.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ExistsGlOfLeftInv
import Definitions.hex_f7.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_FrAIntReindex
import Definitions.hex_eb.hex_4a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SecondCoordsMulGL
import Theorems.hex_bc.hex_30.Thm_MassDataIdxAdA_glK_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxAdA
open Matrix
variable {K : Type*} [Field K] (O : ValuationSubring K) {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace MassDataIdxAdA
theorem _root_.solution (c : GL ι O) (i j : ι) : ((glK O c : GL ι K) : Matrix ι ι K) i j ∈ O := by
  rw [glK_val]; exact ((c : Matrix ι ι O) i j).2
end MassDataIdxAdA
