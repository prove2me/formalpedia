-- Prove2me | solution 3 for Formalism.CohomologicalDescent.LR.formB_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:55:12.887407+00:00
-- url     : https://prove2.me/submissions/98943054-e781-4de2-8cd0-dbc9062823e9

import Definitions.hex_d1.hex_83.Def_Formalism_PieriBlockIdeals_StatementLR
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f1.hex_ff.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HighestWeightMemWZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LR
open Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
theorem solution (p q w : ℕ) (lam2 : Fin q → ℕ) (x y : VQ p q w lam2) :
    formB p q w lam2 x y = fockQ (x : MvPolynomial (Fin (p + q) × Fin (p + q)) ℚ) y /
      fockQ (hw ℚ le_rfl (LD.blockWt p q w lam2)) (hw ℚ le_rfl (LD.blockWt p q w lam2)) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold MvPolynomial; try unfold fockQ; try unfold le_rfl; first | rfl | simp_all | ring | omega | grind | aesop)
