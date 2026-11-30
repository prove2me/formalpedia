-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.joinPT_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:07:02.816057+00:00
-- url     : https://prove2.me/submissions/d85db3a8-201c-47e1-b2ba-820c56f4685a

import Definitions.hex_8f.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_PsiCutSupported
import Definitions.hex_07.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DplusLeBeS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {N r : ℕ}
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution {K : ℕ} (μ : Fin (N + 1) → Fin (r + K) → ℤ) : joinPT (plPart μ) (tanPart μ) = μ := by
  funext i
  exact Fin.append_castAdd_natAdd
end Formalism.MainNotions.SelectionLemmas.Pf
