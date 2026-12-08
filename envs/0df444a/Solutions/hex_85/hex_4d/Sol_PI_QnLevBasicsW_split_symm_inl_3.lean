-- Prove2me | solution 3 for PI.QnLevBasicsW.split_symm_inl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:47:22.818794+00:00
-- url     : https://prove2.me/submissions/9a1e9062-f4b5-4d33-b53d-3d5cca1587fd

import Definitions.hex_5d.hex_38.Def_Formalism_FormalDegreeBessel_StatementRP
import Definitions.hex_4b.hex_1b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelLiftBasics_SplitInvInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open PI PI.QnLevBasicsW
open Formalism.QuantumDeterminants
variable {k i r' : ℕ}
theorem solution (a : Fin (2 * r' + k + 1)) :
    ((split k i r').symm (Sum.inl a)).val = a.val + i := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold split; try unfold symm; try unfold Sum.inl; first | rfl | omega | ring | norm_num | simp_all | grind)
