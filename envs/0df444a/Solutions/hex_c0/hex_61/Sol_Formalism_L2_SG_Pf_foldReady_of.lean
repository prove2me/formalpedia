-- Prove2me | solution 1 for Formalism.L2.SG.Pf.foldReady_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:24:38.57473+00:00
-- url     : https://prove2.me/submissions/ceb0e3d3-9345-42c6-b483-80c2cf9b7a2c

import Mathlib
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
import Definitions.hex_3b.hex_62.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ExplicitFormulaBoundHolds
import Definitions.hex_64.hex_a1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermOp
import Definitions.hex_4b.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PoincareConstantEq
import Definitions.hex_29.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionA
import Definitions.hex_a2.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionB
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Theorems.hex_4e.hex_e9.Thm_Formalism_L2_SG_Pf_gf_discrete
import Theorems.hex_14.hex_5a.Thm_Formalism_L2_SG_Pf_finite_adeles_group_t2
import Theorems.hex_63.hex_8b.Thm_Formalism_L2_SG_Pf_gf_lc
import Theorems.hex_f8.hex_11.Thm_Formalism_L2_SG_Pf_gf_sc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Topology Formalism.MainNotions.S Matrix
open scoped Pointwise
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open MeasureTheory
variable (I : AutInst)
namespace Formalism.L2.SG.Pf
theorem _root_.solution (hK : KCompact I) (hC : KCountIdx I) : Formalism.L2.SG.Count.FoldReady I := by
  have := gf_lc I hK
  have := finite_adeles_group_t2 I
  have := gf_sc I hK hC
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, gf_discrete I⟩
end Formalism.L2.SG.Pf
