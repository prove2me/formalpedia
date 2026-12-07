-- Prove2me | solution 2 for MassDataIdxAdA.glK_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:38:38.81018+00:00
-- url     : https://prove2.me/submissions/fe817987-c806-44da-b789-b5500e6111c7

import Definitions.hex_ff.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ExistsGlOfLeftInv
import Definitions.hex_f7.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_FrAIntReindex
import Definitions.hex_eb.hex_4a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SecondCoordsMulGL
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
theorem solution (c : GL ι O) : ((glK O c : GL ι K) : Matrix ι ι K) = (c : Matrix ι ι O).map O.subtype := by 
  rfl
