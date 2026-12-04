-- Prove2me | solution 1 for Formalism.IndefR.Eqv.MU.isMinf_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:13:20.938994+00:00
-- url     : https://prove2.me/submissions/398bba0e-ed06-449a-b6a5-cc49bb608ab4

import Definitions.hex_97.hex_7c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_HaarDensityNeZero
import Definitions.hex_e4.hex_44.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HaarScaling_MapEqSelfOfIterate
import Definitions.hex_7d.hex_40.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_UnimodGA
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_fe.hex_20.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_MinfLev
import Definitions.hex_6a.hex_78.Def_Formalism_LocalToGlobal_IndefiniteReal_HaarTransfer_MinfUniqueP
import Definitions.hex_01.hex_cf.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_MeasUpq
import Theorems.hex_fd.hex_a8.Thm_Formalism_IndefR_Eqv_minfDensity_ne_top
import Theorems.hex_02.hex_e1.Thm_Formalism_IndefR_Eqv_minfDensity_ne_zero
import Theorems.hex_16.hex_a0.Thm_Formalism_IndefR_Leaf_Proofs_exists_haar_measure_with_density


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
theorem _root_.solution (p q : ℕ) : ∃ m : Measure (UpqT p q), Lev.IsMinf m :=
  Leaf.Proofs.exists_haar_measure_with_density p q _ (minfDensity_ne_zero (p + q)) (minfDensity_ne_top (p + q))
end Formalism.IndefR.Eqv.MU
