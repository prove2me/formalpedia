-- Prove2me | solution 1 for Formalism.IndefR.Eqv.MU.upq_rightInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T16:24:41.25641+00:00
-- url     : https://prove2.me/submissions/fed0cfdc-9d55-476d-b2e9-02bb60743df4

import Definitions.hex_97.hex_7c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_HaarDensityNeZero
import Definitions.hex_e4.hex_44.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HaarScaling_MapEqSelfOfIterate
import Definitions.hex_7d.hex_40.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_UnimodGA
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_fe.hex_20.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_MinfLev
import Definitions.hex_6a.hex_78.Def_Formalism_LocalToGlobal_IndefiniteReal_HaarTransfer_MinfUniqueP
import Definitions.hex_01.hex_cf.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_MeasUpq
import Theorems.hex_be.hex_ec.Thm_Formalism_IndefR_Eqv_uJ_rightInv
import Theorems.hex_98.hex_12.Thm_Formalism_IndefR_Leaf_Proofs_transferStatement_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Formalism.BasicNotions
open Formalism Formalism.IndefR Formalism.IndefR.Eqv Formalism.IndefR.Eqv.MU
namespace Formalism.IndefR.Eqv.MU
theorem _root_.solution (p q : ℕ) (μ : Measure (UpqT p q)) (hμ : μ.IsHaarMeasure) : μ.IsMulRightInvariant :=
  Leaf.Proofs.transferStatement_holds (Formalism.REAL.UJ (epsPQ p q)) (UpqT p q) (phiPQ p q).symm
    (fun ν hν => uJ_rightInv (epsPQ p q) ν hν) μ hμ
end Formalism.IndefR.Eqv.MU
