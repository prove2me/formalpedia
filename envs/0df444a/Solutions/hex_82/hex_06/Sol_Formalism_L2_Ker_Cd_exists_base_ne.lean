-- Prove2me | solution 1 for Formalism.L2.Ker.Cd.exists_base_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T10:44:58.076552+00:00
-- url     : https://prove2.me/submissions/74eb9daa-8651-427c-b9d2-b0d37a281b78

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
import Theorems.hex_0b.hex_29.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_stdOK
import Theorems.hex_77.hex_c5.Thm_Formalism_L2_Ker_AmbIn_stdOK
import Theorems.hex_5c.hex_04.Thm_Formalism_L2_Ker_Base_latAll
import Theorems.hex_0e.hex_5b.Thm_Formalism_L2_Ker_Base_stdOK
import Theorems.hex_1e.hex_7f.Thm_Formalism_L2_Ker_Base_thMoved_ne_zero
import Theorems.hex_a1.hex_e8.Thm_Formalism_L2_Ker_Base_thZeroMem
import Theorems.hex_d8.hex_24.Thm_Formalism_L2_Ker_Cd_Base_latAll
import Theorems.hex_b6.hex_c0.Thm_Formalism_L2_Ker_Cd_Base_stdOK
import Theorems.hex_6b.hex_54.Thm_Formalism_L2_Ker_Cd_Base_thMoved_ne_zero
import Theorems.hex_47.hex_dc.Thm_Formalism_L2_Ker_Cd_Base_thZeroMem
import Theorems.hex_2f.hex_fe.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_SO_stdOK
import Theorems.hex_df.hex_73.Thm_Formalism_L2_Ker_Cd_baseExists
import Theorems.hex_7a.hex_0f.Thm_Formalism_L2_Ker_Cd_isCurveIdeal_ccK
import Theorems.hex_af.hex_1f.Thm_Formalism_L2_Ker_Cd_twelfth_root_disc_ne_zero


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
namespace Formalism.L2.Ker
namespace Cd
theorem _root_.solution (D : Car) : ∃ (δ : ℂ) (B : Cd.Base D D.host.ccK δ), Cd.TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D D.host.ccK δ ∧ B.StdOK ∧
    ∀ N N' L L', Cd.TaylorLogMetric.admitted D N N' L L' → B.thMoved N N' L L' ≠ 0 := by
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq (TaylorLogMetric.discr (Cd.TaylorLogMetric.lamOf D D.host.ccK 1)) (by norm_num : 0 < 12)
  have h0 := Cd.twelfth_root_disc_ne_zero D D.host.ccK D.host.ccK_ne_bot hδ
  obtain ⟨B⟩ := Cd.baseExists D D.host.ccK (Cd.isCurveIdeal_ccK D) δ h0
  have hS := B.stdOK (Cd.isCurveIdeal_ccK D) hδ
  exact ⟨δ, B, hδ, hS, fun N N' L L' hA =>
    B.thMoved_ne_zero hS (B.latAll (Cd.isCurveIdeal_ccK D) hδ h0) (B.thZeroMem hS N N') hA⟩
end Cd
end Formalism.L2.Ker
