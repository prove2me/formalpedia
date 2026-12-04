-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.equation_base_link
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:00:52.193512+00:00
-- url     : https://prove2.me/submissions/d1c76424-a854-4384-a6b1-bc69acfba0bd

import Mathlib
import Definitions.hex_4e.hex_28.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageAtSplitPrime
import Definitions.hex_63.hex_55.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_RecursiveLatticeMembership_MemLamOfIff
import Definitions.hex_81.hex_ec.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_LinkThetaStatementFamily
import Theorems.hex_5e.hex_98.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_delta_nonzero_link
import Theorems.hex_0b.hex_29.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_stdOK
import Theorems.hex_42.hex_35.Thm_Formalism_L2_Ker_Base_eNat_zero
import Theorems.hex_6b.hex_49.Thm_Formalism_L2_Ker_Base_eq_change_left
import Theorems.hex_01.hex_c2.Thm_Formalism_L2_Ker_Base_eq_change_right
import Theorems.hex_5c.hex_04.Thm_Formalism_L2_Ker_Base_latAll


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Classical
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
theorem _root_.solution : LinkEqBase := by
  intro D cc hcc δ hδ B χ hχ N N' L L' hA
  have hS := SO.stdOK B hcc hδ
  have hL := B.latAll hcc hδ (delta_nonzero_link D cc hcc δ hδ)
  exact ⟨B.eq_change_right hS hL χ hχ hA, B.eq_change_left hS hL χ hχ hA, B.eNat_zero hS hL χ hχ hA.1 hA.2.1⟩
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
