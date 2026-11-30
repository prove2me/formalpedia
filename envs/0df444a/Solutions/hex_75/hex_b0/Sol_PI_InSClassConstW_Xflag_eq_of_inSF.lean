-- Prove2me | solution 1 for PI.InSClassConstW.Xflag_eq_of_inSF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:35:12.064043+00:00
-- url     : https://prove2.me/submissions/f9eead2c-f8a8-4c7a-9f55-060fbf46a42d

import Mathlib
import Definitions.hex_6f.hex_90.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_FourParts
import Definitions.hex_2d.hex_41.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagClassConstancy_FlagOfInSFRight
import Theorems.hex_90.hex_ad.Thm_PI_InSClassConstW_Xflag_le_of_inSF
import Theorems.hex_03.hex_33.Thm_PI_InSClassConstW_Xflag_ge_of_inSF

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
theorem _root_.solution {T T' : E} {F : LFlag S r T} {G : LFlag S r T'} (h : InSF F G) (j : ℕ) :
    Xflag G j = Xflag F j := le_antisymm (Xflag_le_of_inSF h j) (Xflag_ge_of_inSF h j)
end PI.InSClassConstW
