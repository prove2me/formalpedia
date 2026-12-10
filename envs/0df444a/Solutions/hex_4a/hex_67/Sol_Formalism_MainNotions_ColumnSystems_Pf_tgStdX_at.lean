-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.tgStdX_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T04:46:21.197921+00:00
-- url     : https://prove2.me/submissions/6466a044-8f4e-4d4b-ba42-74fec4f8f7de

import Definitions.hex_60.hex_a9.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TgProdPlaces
import Definitions.hex_cb.hex_25.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_IoDVariableLastEqTopEnd
import Theorems.hex_3f.hex_71.Thm_Formalism_MainNotions_ColumnSystems_Pf_tgTop_bij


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
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (h2 : 2 ≤ numSeg X.TT) (L : LvDat C0 CE1 CE2 mu X β) (pl : TgPlace X) (b : Bool) (c : Fin (X.m + 1)) :
    tgStdX h2 L ((tgTop X pl, b), c) = tgStdE L pl b c := by
  unfold tgStdX
  rw [Finsupp.equivFunOnFinite_symm_apply_apply]
  show tgStdE L ((Equiv.ofBijective _ (tgTop_bij X h2)).symm (tgTop X pl)) b c = _
  rw [Equiv.ofBijective_symm_apply_apply]
end Formalism.MainNotions.ColumnSystems.Pf
