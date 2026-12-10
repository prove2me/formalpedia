-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.tg_ioD_xi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T06:07:18.652619+00:00
-- url     : https://prove2.me/submissions/0c028841-44b6-4004-999f-7297e0f9132a

import Definitions.hex_60.hex_a9.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TgProdPlaces
import Definitions.hex_cb.hex_25.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_IoDVariableLastEqTopEnd
import Theorems.hex_31.hex_41.Thm_Formalism_MainNotions_ColumnSystems_Pf_sl_xi
import Theorems.hex_98.hex_09.Thm_Formalism_MainNotions_ColumnSystems_Pf_sv_xi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
variable {C0 CE1 CE2 mu : ℝ} {X : Loc} [NeZero X.m] {β : GlobalTheory X}
variable (O : Type) [CommRing O] [IsDomain O]
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (j : Fin (numSeg X.TT)) (c : Fin X.m) :
    ioD O C0 CE1 CE2 mu X β j (MvPolynomial.X (xiVar (2 * segS X.TT j + 1) X.m (BDk C0 CE1 CE2 mu X β j).T.t c)) =
      MvPolynomial.X ((topEnd X j, false), c.succ) := by
  have h := MvPolynomial.aeval_X (R := KK O) (fun v => (MvPolynomial.X (symVar C0 CE1 CE2 X j v) : RHH O X) ^
    symLev X.p C0 CE1 CE2 X j v) (Sum.inl (Fin.last (2 * segS X.TT j + 1), c))
  rw [sv_xi, sl_xi, pow_one] at h
  exact h
end Formalism.MainNotions.ColumnSystems.Pf
