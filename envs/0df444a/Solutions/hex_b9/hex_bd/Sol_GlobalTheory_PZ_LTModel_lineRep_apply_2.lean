-- Prove2me | solution 2 for GlobalTheory.PZ.LTModel.lineRep_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:43:08.383427+00:00
-- url     : https://prove2.me/submissions/ec2c8b41-00b8-4f46-9cf4-70addef3fd47

import Mathlib
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LtSeries
import Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries
import Definitions.hex_ca.hex_be.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LubinTateSeriesEqOfCoeffOneEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Filter Topology
open GlobalTheory GlobalTheory.PZ GlobalTheory.PZ.LTModel
theorem solution {l : ℕ} [Fact l.Prime] {K LL : FinExt l} (χ : ↥(GK K) →* (↥LL.1)ˣ) (g : ↥(GK K))
    (v : Fin 1 → ↥LL.1) : lineRep χ g v = (χ g : ↥LL.1) • v := by 
  rfl
