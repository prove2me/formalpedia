-- Prove2me | solution 1 for Formalism.MainNotions.WachCoordinates.Br.arc_parameters_shift_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:22:56.656054+00:00
-- url     : https://prove2.me/submissions/a553546b-bc1a-40a8-b416-2607c64b254b

import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_07.hex_40.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcParametersShiftInvariant
import Theorems.hex_64.hex_91.Thm_Formalism_MainNotions_WachCoordinates_Br_ellMax_sh
import Theorems.hex_88.hex_c9.Thm_Formalism_MainNotions_WachCoordinates_Br_rrPar_sh

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
variable {n : ℕ} (a : ZMod n)
variable [NeZero n]
namespace Formalism.MainNotions.WachCoordinates.Br
theorem _root_.solution (l j g h : ℕ) (H₁ H₂ : ZMod n → ℕ) (cuts : Finset (ZMod n)) (arcLen : ZMod n → ℕ) :
    initialExponentBound l n j g h (sh a H₁) (sh a H₂) (shC a cuts) (sh a arcLen) =
      initialExponentBound l n j g h H₁ H₂ cuts arcLen := by
  unfold initialExponentBound
  rw [rrPar_sh, ellMax_sh]
end Formalism.MainNotions.WachCoordinates.Br
