-- Prove2me | solution 3 for PI.ScRefExists.GlueA.natCast_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:06:21.844903+00:00
-- url     : https://prove2.me/submissions/00e14e02-8b5e-4fe0-a023-9e6e605abece

import Mathlib
import Definitions.hex_08.hex_b7.Def_Formalism_PeriodIntegrals_ScRefExists
import Definitions.hex_cb.hex_7a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeReferenceFrame_HANegRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.S
open scoped TensorProduct
open PI PI.ScRefExists PI.ScRefExists.GlueA
variable (I : Formalism.MainNotions.S.AutInst)
theorem solution (m : ℕ) : (m : (I.E ⊗[I.F] Af I.F)) = Formalism.UG.inclE (F := I.F) (Af I.F) (m : I.E) := by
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
  | (try unfold I.E; first | rfl | omega | ring | norm_num | simp_all | grind)
