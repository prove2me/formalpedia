-- Prove2me | solution 1 for Formalism.L2.Ker.ambIn_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T11:03:34.234385+00:00
-- url     : https://prove2.me/submissions/7a7ba20d-cdb4-4ef7-a232-51da78eef103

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
import Theorems.hex_c7.hex_b6.Thm_Formalism_L2_Ker_curve_delta_ne
import Theorems.hex_df.hex_73.Thm_Formalism_L2_Ker_Cd_baseExists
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
namespace Formalism.L2.Ker
theorem _root_.solution (K : CurveDat d.host d.what₂.embLL d.eTau) (χ : Cd.TaylorLogMetric.IdE (carD d) → ℂ) :
    ∃ I : AmbIn d, I.K = K ∧ I.χ = χ := by
  obtain ⟨B⟩ := Cd.baseExists (carD d) d.host.ccK (Cd.isCurveIdeal_ccK (carD d)) K.δ (curve_delta_ne d K)
  exact ⟨⟨K, B, χ⟩, rfl, rfl⟩
end Formalism.L2.Ker
