-- Prove2me | solution 1 for Formalism.L2.Ker.ambIn_ok_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:59:37.102884+00:00
-- url     : https://prove2.me/submissions/aeb8e8cd-07cd-4483-bbfb-a6d8a2bed50a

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
import Theorems.hex_69.hex_14.Thm_Formalism_L2_Ker_ambIn_nonempty
import Theorems.hex_42.hex_47.Thm_Formalism_L2_Ker_AmbIn_ok_of
import Theorems.hex_1f.hex_50.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_exists_chi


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
theorem _root_.solution (d : ColDat) (K : CurveDat d.host d.what₂.embLL d.eTau) : ∃ I : AmbIn d, I.K = K ∧ I.Ok := by
  obtain ⟨χ, hχ⟩ := Cd.IntegralLatticeDensity.exists_chi (carD d)
  obtain ⟨I, hK, hI⟩ := ambIn_nonempty d K χ
  exact ⟨I, hK, I.ok_of (hI ▸ hχ)⟩
end Formalism.L2.Ker
