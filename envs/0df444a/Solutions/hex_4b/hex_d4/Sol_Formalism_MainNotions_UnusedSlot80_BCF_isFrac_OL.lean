-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.BCF.isFrac_OL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T16:19:11.637922+00:00
-- url     : https://prove2.me/submissions/33541b24-dfd0-4fc0-baec-2d4f688e0e62

import Definitions.hex_e6.hex_b8.Def_Formalism_SharpRestriction_LevelLetterCocycles_MatOfEquiv
import Definitions.hex_3c.hex_67.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsFracOL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.BCF
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.UnusedSlot80.BCW
variable {l : ℕ} [Fact l.Prime]
namespace Formalism.MainNotions.UnusedSlot80.BCF
theorem _root_.solution (LL : FinExt l) : IsFractionRing ↥(OL LL) ↥LL.1 := by
  haveI : FiniteDimensional ℚ_[l] ↥LL.1 := LL.2
  haveI : IsIntegralClosure ↥(OL LL) ℤ_[l] ↥LL.1 := integralClosure.isIntegralClosure ℤ_[l] ↥LL.1
  exact IsIntegralClosure.isFractionRing_of_finite_extension ℤ_[l] ℚ_[l] ↥LL.1 ↥(OL LL)
end Formalism.MainNotions.UnusedSlot80.BCF
