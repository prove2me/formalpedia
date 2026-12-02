-- Prove2me | solution 1 for QEC.Distillation.BK05T.bk05TFidelityDistillation
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:31:50.611752+00:00
-- url     : https://prove2.me/submissions/e1fffc60-7600-419c-9b3c-95af5e8665c0

import Theorems.hex_c2.hex_75.Thm_QEC_Distillation_BK05T_tTwirl_canonicalizedInput_eq_diagonalInput
import Theorems.hex_18.hex_78.Thm_QEC_Distillation_BK05T_fiveQubitMagicStateProtocol_reportedOutput_tInputError_of_tFidelity
import Theorems.hex_c8.hex_6d.Thm_QEC_Distillation_BK05T_bk05TIteration_eventually_lt_of_tFidelity
import Definitions.hex_ac.hex_7d.Def_QEC_Distillation_FiveQubitT_Postselection
import Definitions.hex_4e.hex_e4.Def_QEC_Distillation_FiveQubitT_Recurrence
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.BK05T
open Semantics Semantics.Qubit
open OneQubitMagic

theorem solution
    (rho : DensityOperator QubitSpace)
    (hfidelity : bk05TFidelityThreshold < tFidelity rho)
    (target : Real) (htarget : 0 < target) :
    tTwirl (tCanonicalizedInput rho) =
        tDiagonalInput (bk05TFidelityError rho)
          (bk05TFidelityError_nonneg rho) (bk05TFidelityError_le_one rho) ∧
      tInputError
          ((fiveQubitMagicStateProtocol (bk05TFidelityError rho)
            (bk05TFidelityError_nonneg rho)
            (bk05TFidelityError_le_one rho)).run.reportedOutput
            (fiveQubitMagicStateProtocol (bk05TFidelityError rho)
              (bk05TFidelityError_nonneg rho)
              (bk05TFidelityError_le_one rho)).behavior) =
        bk05TRecurrence (bk05TFidelityError rho) ∧
      ∃ rounds : Nat,
        bk05TIteration (bk05TFidelityError rho) rounds < target := by
  exact ⟨tTwirl_canonicalizedInput_eq_diagonalInput rho,
    fiveQubitMagicStateProtocol_reportedOutput_tInputError_of_tFidelity rho hfidelity,
    bk05TIteration_eventually_lt_of_tFidelity rho hfidelity target htarget⟩
