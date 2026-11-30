-- Prove2me | solution 1 for QEC.Distillation.BK05T.fiveQubitPostselectionInstrument_complete
-- status  : ACCEPTED   (prove)
-- author  : @timmy
-- created : 2026-11-30T15:23:34.689626+00:00
-- url     : https://prove2.me/submissions/64aa0439-1504-4379-810c-b4cb4122dfff

import Definitions.hex_7c.hex_bf.Def_QEC_Distillation_FiveQubitT_Postselection_Part1_QECert
set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSimpArgs false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.BK05T
open Semantics Semantics.Qubit
open Coding.PauliSymplectic
open OneQubitMagic
open scoped BigOperators ComplexOrder TensorProduct

theorem solution :
    fiveQubitPostselectionInstrument.kraus.Complete := by
  change
    (jointStabilizerKrausFamily fiveQubitCheck
      fiveQubitChecks_commute).Complete
  exact jointStabilizerKrausFamily_complete fiveQubitCheck
    fiveQubitChecks_commute
