-- Prove2me | solution 1 for CompanionTheory.D.Upq.QuotSetU.quotient_measure_unitary_group
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:06:13.809904+00:00
-- url     : https://prove2.me/submissions/a43daeb2-2d0e-45fd-bc1b-945ae047e7c8

import Mathlib
import Definitions.hex_e5.hex_da.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_PolarUH
import Definitions.hex_d7.hex_34.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SecondCountableQuotients_StabilizerModularFunctionTrivial
import Definitions.hex_6d.hex_35.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SecondCountableQuotients_ModExists
import Definitions.hex_66.hex_59.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SecondCountableQuotients_QuotientMeasureUnitaryGroup
import Theorems.hex_d0.hex_40.Thm_CompanionTheory_D_Upq_ModEx_exists_modular_function
import Theorems.hex_22.hex_9d.Thm_CompanionTheory_D_Upq_QuotSetU_stabilizer_closed_matrix_group
import Theorems.hex_b0.hex_3c.Thm_CompanionTheory_D_Upq_QuotSetU_stabilizer_modular_function_trivial
import Theorems.hex_89.hex_19.Thm_CompanionTheory_D_Upq_unitary_group_modular_function_trivial
import Theorems.hex_16.hex_4f.Thm_PI_QuotSetU_UnitaryGroupMassFormula_siegel_set_subset
import Theorems.hex_94.hex_8b.Thm_PI_QuotSetU_UnitaryGroupMassFormula_unitary_hermitian_group


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.QuotSetU
open PI PI.QuotSetU PI.QuotSetU.UnitaryGroupMassFormula
namespace CompanionTheory.D.Upq.QuotSetU
theorem _root_.solution : PI.QuotSetU := by
  intro k r z hz hT
  have hG := unitary_hermitian_group k r
  have hS := stabilizer_closed_matrix_group k r z hz hT
  obtain ⟨DG, hDG, hRG⟩ := ModEx.exists_modular_function _ _ hG
  obtain ⟨DS, hDS, hRS⟩ := ModEx.exists_modular_function _ _ hS
  exact ⟨hG, hS, siegel_set_subset k r z, hRG (unitary_group_modular_function_trivial k r DG hDG),
    hRS (stabilizer_modular_function_trivial k r z hz hT DS hDS)⟩
end CompanionTheory.D.Upq.QuotSetU
