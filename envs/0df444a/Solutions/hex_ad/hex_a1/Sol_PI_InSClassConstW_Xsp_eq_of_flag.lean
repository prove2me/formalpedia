-- Prove2me | solution 1 for PI.InSClassConstW.Xsp_eq_of_flag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:26:43.541608+00:00
-- url     : https://prove2.me/submissions/c9f5ce3c-44e9-4ae0-9f84-b3688aa5d920

import Mathlib
import Definitions.hex_6f.hex_90.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_FourParts
import Definitions.hex_2d.hex_41.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagClassConstancy_FlagOfInSFRight
import Theorems.hex_4e.hex_7e.Thm_Formalism_L2_SG_FourParts_Xflag_r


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
open PI PI.InSClassConstW
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.FourParts
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
namespace PI.InSClassConstW
theorem _root_.solution {T T' : E} {F : LFlag S r T} {G : LFlag S r T'} (h : ∀ j, Xflag G j = Xflag F j) :
    Xsp G = Xsp F := by
  rw [← Xflag_r G, ← Xflag_r F]
  exact h r
end PI.InSClassConstW
