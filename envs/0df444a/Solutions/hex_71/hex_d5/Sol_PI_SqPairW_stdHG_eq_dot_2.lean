-- Prove2me | solution 2 for PI.SqPairW.stdHG_eq_dot
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:55:16.532973+00:00
-- url     : https://prove2.me/submissions/c2060456-a9be-4245-bc4c-809fc6f362a7

import Mathlib
import Definitions.hex_fb.hex_c2.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_SplitPairGen
import Definitions.hex_e6.hex_33.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SquarePairGluing_ConjTransposeMemLam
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
open PI PI.SqPairW
open Formalism.L2.PairingIndexBounds.Eq.SqG
variable {E : Type} [Field E] [NumberField E] [StarRing E] {N : ℕ}
theorem solution (x y : Fin N → E) : stdHG E N x y = star x ⬝ᵥ y := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
