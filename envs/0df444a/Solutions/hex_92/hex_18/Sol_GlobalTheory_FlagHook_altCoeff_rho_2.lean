-- Prove2me | solution 2 for GlobalTheory.FlagHook.altCoeff_rho
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:35:12.474323+00:00
-- url     : https://prove2.me/submissions/53acdecf-ec2e-4d2f-ae90-fa638e460412

import Mathlib
import Definitions.hex_52.hex_7f.Def_Formalism_DegreeFormula_FlagDegFormula
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open GlobalTheory GlobalTheory.FlagHook
theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ} (P : MvPolynomial (ι × Fin N) ℝ) :
    altCoeff (fun _ => rho N) P = Formalism.DegreeFormula.degFl ι N P := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
