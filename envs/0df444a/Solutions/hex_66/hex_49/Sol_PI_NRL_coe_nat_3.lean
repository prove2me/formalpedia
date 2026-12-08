-- Prove2me | solution 3 for PI.NRL.coe_nat
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:28:59.1432+00:00
-- url     : https://prove2.me/submissions/23f5dd59-4508-46f1-a5a8-db9b26406325

import Mathlib
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_a0.hex_61.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_GlobalDual
import Definitions.hex_e5.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_PreRowvec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.NRL
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
theorem solution (N : ℕ) : ((N : 𝓞 E) : E) = (N : E) := by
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
