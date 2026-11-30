-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.app_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T13:00:13.935057+00:00
-- url     : https://prove2.me/submissions/228769f9-320b-4ad9-9efe-2fefde162c39

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_71.hex_7a.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_AntitoneOfAppend

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution {r K : ℕ} (u : Fin r → ℤ) (v : Fin K → ℤ) (x : Fin (r + K)) (h : r ≤ x.val) :
    Fin.append u v x = v ⟨x.val - r, by omega⟩ := by
  have hlt := x.isLt
  have hx : x = Fin.natAdd r ⟨x.val - r, by omega⟩ := Fin.ext (show x.val = r + (x.val - r) by omega)
  calc Fin.append u v x = Fin.append u v (Fin.natAdd r ⟨x.val - r, by omega⟩) := congrArg (Fin.append u v) hx
    _ = v ⟨x.val - r, by omega⟩ := Fin.append_right u v _
end Formalism.MainNotions.LemmaBAlt
