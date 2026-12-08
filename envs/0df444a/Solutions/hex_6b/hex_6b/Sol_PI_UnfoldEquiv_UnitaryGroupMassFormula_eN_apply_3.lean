-- Prove2me | solution 3 for PI.UnfoldEquiv.UnitaryGroupMassFormula.eN_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:37:46.635502+00:00
-- url     : https://prove2.me/submissions/7bc518c0-637c-4a87-8beb-4e4465f99061

import Definitions.hex_19.hex_4f.Def_Formalism_PeriodIntegrals_UnfoldEquiv
import Definitions.hex_dd.hex_f6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnfoldingEquivalence_ExtractFreeFillMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI.UnfoldEquiv PI.UnfoldEquiv.Loc
noncomputable section
open PI PI.UnfoldEquiv PI.UnfoldEquiv.UnitaryGroupMassFormula
variable {k : Type} [CommRing k]
theorem solution (N i : ℕ) (l : Fin N) : eN k N i l = if l.1 = i then 1 else 0 := by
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
