-- Prove2me | solution 3 for PI.SqPairW.stdHG_eq_dot
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:19:35.021844+00:00
-- url     : https://prove2.me/submissions/2595ae42-85f9-418a-a1c4-448683e62f14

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
  | (try unfold stdHG; try unfold star; first | rfl | omega | ring | norm_num | simp_all | grind)
