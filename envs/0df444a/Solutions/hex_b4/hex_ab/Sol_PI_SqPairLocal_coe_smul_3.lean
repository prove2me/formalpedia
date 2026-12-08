-- Prove2me | solution 3 for PI.SqPairLocal.coe_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:37:33.097394+00:00
-- url     : https://prove2.me/submissions/4ca3faf2-9a63-45e4-af36-bbcb1fd94aff

import Mathlib
import Definitions.hex_22.hex_76.Def_Formalism_PeriodIntegrals_SqPair
import Definitions.hex_77.hex_66.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SquarePairLocal_SqPairLocalOfSteps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open PI PI.SqPairLocal
open PI.SqPair Formalism.L2.PairingIndexBounds.Eq.SqG
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable {N : ℕ}
theorem solution (r : 𝓞 E) (v : Fin N → E) : (r : E) • v = r • v := by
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
