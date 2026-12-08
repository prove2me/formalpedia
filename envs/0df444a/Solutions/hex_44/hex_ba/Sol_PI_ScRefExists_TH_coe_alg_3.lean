-- Prove2me | solution 3 for PI.ScRefExists.TH.coe_alg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:39:11.587463+00:00
-- url     : https://prove2.me/submissions/e58862d3-66fb-493e-b13b-b5b9367e1ce2

import Mathlib
import Definitions.hex_03.hex_de.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeReferenceFrame_Development
import Definitions.hex_ab.hex_a9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeReferenceFrame_ThetaA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.S IsDedekindDomain
open scoped TensorProduct
open PI PI.ScRefExists PI.ScRefExists.TH
variable (I : Formalism.MainNotions.S.AutInst)
theorem solution (c : 𝓞 I.F) :
    ((algebraMap (𝓞 I.F) (𝓞 I.E) c : 𝓞 I.E) : I.E) = algebraMap I.F I.E (c : I.F) := by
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
  | (try unfold I.F; first | rfl | simp_all | ring | omega | grind | aesop)
