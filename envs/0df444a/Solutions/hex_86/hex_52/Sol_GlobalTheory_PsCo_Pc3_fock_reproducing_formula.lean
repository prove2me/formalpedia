-- Prove2me | solution 1 for GlobalTheory.PsCo.Pc3.fock_reproducing_formula
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T11:11:42.044208+00:00
-- url     : https://prove2.me/submissions/51e38ff9-191e-4fd7-8827-21e05d4f0927

import Mathlib
import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Definitions.hex_c1.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsReproducingPolynomialValueAtOneMaxCompact
import Theorems.hex_7a.hex_f2.Thm_GlobalTheory_PsCo_Pc3_ReproPf_fock_reproducing_formula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory MvPolynomial
open Formalism.REAL (UJ KG toM toMK muK)
open GlobalTheory.PsCo.Pc1
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.Pc3
theorem solution : Repro := by
  exact GlobalTheory.PsCo.Pc3.ReproPf.fock_reproducing_formula
