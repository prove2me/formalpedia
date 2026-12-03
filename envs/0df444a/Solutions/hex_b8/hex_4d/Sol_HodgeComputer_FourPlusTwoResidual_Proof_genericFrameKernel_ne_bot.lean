-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.genericFrameKernel_ne_bot
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T19:42:03.027464+00:00
-- url     : https://prove2.me/submissions/900c05cc-e4be-4179-8186-b9b475a9fdd6

import Definitions.hex_fd.hex_1d.Def_HodgeComputerFPT_DerivedBridge_OffGraph
import Theorems.hex_bc.hex_e5.Thm_HodgeComputer_FourPlusTwoResidual_Proof_nonempty_frameKernel_ne_bot_of_exists_biEigen
import Theorems.hex_a4.hex_50.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBinding_exists_nonzero_biEigen

set_option autoImplicit false

theorem solution : FptSymbols.genericFrameKernel ≠ ⊥ := by
  obtain ⟨w, hw_ne, hw_σ, hw_A0⟩ :=
    HodgeComputer.FourPlusTwoResidual.Proof.gysinBinding_exists_nonzero_biEigen
  exact HodgeComputer.FourPlusTwoResidual.Proof.nonempty_frameKernel_ne_bot_of_exists_biEigen
    FptNormContactMap.genericH_isHomogeneous
    FptSymbols.genericH_ne_zero
    FptDerivedBridge.genericH_smoothSextic
    FptNormContactMap.zeta3K FptNormContactMap.zeta3K_sq_add_add_one
    FptDerivedBridge.genericH_sigmaP3
    FptDerivedBridge.genericH_span_B6
    FptDerivedBridge.genericH_span_B12
    FptDerivedBridge.A0_cyclic
    FptDerivedBridge.A0_cyclic_le_openTH
    FptDerivedBridge.hA0_cyclic_cov
    FptDerivedBridge.jA0_cyclic_to_openTH
    FptDerivedBridge.jA0_cyclic_to_openTH_comp_ι
    FptDerivedBridge.jA0_cyclic_to_openTH_comp_sTH
    FptDerivedBridge.secA0CyclicToCubicFrac
    FptDerivedBridge.secA0CyclicToCubicFrac_comp_res_openTH_mk
    w hw_ne hw_σ hw_A0
