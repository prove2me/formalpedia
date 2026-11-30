-- Prove2me | solution 1 for Formalism.HC.Der.tauN_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-24T19:57:42.949873+00:00
-- url     : https://prove2.me/submissions/edbc06f8-0d16-4c46-95a7-586639772966

import Definitions.hex_8e.hex_c1.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_DecompTypeI
import Definitions.hex_c4.hex_d2.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_ArtinMapSecondEqJacobiSymOfModEq
import Definitions.hex_e6.hex_f6.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_CycBasic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IntermediateField Ideal
open scoped Pointwise
noncomputable section
open Formalism Formalism.HC Formalism.HC.Der
open Formalism.FrobeniusOrbits
variable (N : ℕ) [NeZero N]
namespace Formalism.HC.Der
theorem _root_.solution (u : (ZMod N)ˣ) (w : Cond.Cyc N) (hw : w ^ N = 1) : tauN N u w = w ^ (u : ZMod N).val := by
  rw [IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq N (Cond.Cyc N) _ hw, tauN, MulEquiv.apply_symm_apply]
end Formalism.HC.Der
