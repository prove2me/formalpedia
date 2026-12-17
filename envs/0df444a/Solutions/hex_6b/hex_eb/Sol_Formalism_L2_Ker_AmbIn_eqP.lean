-- Prove2me | solution 1 for Formalism.L2.Ker.AmbIn.eqP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:57:17.987561+00:00
-- url     : https://prove2.me/submissions/671260d3-6689-4ac1-bc77-ecc24e958fa8

import Mathlib
import Definitions.hex_83.hex_4d.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData
import Definitions.hex_2b.hex_b7.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_BaseLinkOfNonzeroDelta
import Definitions.hex_51.hex_53.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_BaseExP
import Definitions.hex_7a.hex_82.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_Smooth
import Definitions.hex_96.hex_22.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_AmbOfENeSd
import Definitions.hex_78.hex_94.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_Imports
import Definitions.hex_87.hex_b2.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_SplitPairOfGen
import Definitions.hex_f5.hex_74.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_DiagramFitsSourceRank
import Definitions.hex_42.hex_79.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_XiEquivD
import Definitions.hex_d8.hex_75.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_XiEquivCOf
import Definitions.hex_7d.hex_c8.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ColDatK
import Theorems.hex_2a.hex_4b.Thm_Formalism_L2_Ker_AmbIn_ambient_isTwelfthRootDisc
import Theorems.hex_e4.hex_1d.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_SqG_eqP_car
import Theorems.hex_7a.hex_0f.Thm_Formalism_L2_Ker_Cd_isCurveIdeal_ccK


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.MainNotions Formalism.L2.Col Formalism.L2.GlobalTheoryTheory.Jets
variable (d : ColDat)
variable {d}
namespace Formalism.L2.Ker
namespace AmbIn
theorem _root_.solution (I : AmbIn d) (hχ : Cd.TaylorLogMetric.IsChi (carD d) I.χ) : I.B.EqP I.χ :=
  Cd.PairingIndexBounds.Eq.SqG.eqP_car I.B (Cd.isCurveIdeal_ccK (carD d)) I.ambient_isTwelfthRootDisc I.χ hχ
end AmbIn
end Formalism.L2.Ker
