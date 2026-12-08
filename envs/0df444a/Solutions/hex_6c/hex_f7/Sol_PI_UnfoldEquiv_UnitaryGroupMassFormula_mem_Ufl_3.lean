-- Prove2me | solution 3 for PI.UnfoldEquiv.UnitaryGroupMassFormula.mem_Ufl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:10:21.524265+00:00
-- url     : https://prove2.me/submissions/f56a9313-4f78-438f-abaf-21b956e5cf48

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
theorem solution {n c i : ℕ} {v : Fin (n + c) → k} :
    v ∈ Ufl k n c i ↔ ∀ l : Fin (n + c), ¬ (l.1 < n + i) → v l = 0 := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
