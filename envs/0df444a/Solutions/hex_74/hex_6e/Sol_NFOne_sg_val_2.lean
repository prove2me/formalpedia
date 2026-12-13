-- Prove2me | solution 2 for NFOne.sg_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:51:49.609855+00:00
-- url     : https://prove2.me/submissions/cb6c7b51-f029-4668-8e9b-a52b68b30791

import Mathlib
import Definitions.hex_d5.hex_6f.Def_Formalism_HermitianCurvature_OperatorsCommuteTranslations
import Definitions.hex_91.hex_34.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormFormOneUnitary_PRowWSColW
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Formalism.QuantumDeterminants
noncomputable section
open NFOne
theorem solution (k r : ℕ) (i : Fin (2 * r + k + 1)) : (sg k r i).val = 2 * r + k - i.val := by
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
  | (try unfold val; try unfold i.val; first | rfl | simp_all | ring | omega | grind | aesop)
