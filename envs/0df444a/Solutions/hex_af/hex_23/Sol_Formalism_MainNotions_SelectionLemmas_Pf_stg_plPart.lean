-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.stg_plPart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:49:35.390227+00:00
-- url     : https://prove2.me/submissions/bf1ead8c-b1f8-4a22-968c-3be980ef16a3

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
theorem _root_.solution {K : ℕ} (μ : Fin (N + 1) → Fin (r + K) → ℤ) (i : ℕ) (m : Fin r) :
    stg (plPart μ) i m = stg μ i (Fin.castAdd K m) := by
  unfold stg
  split_ifs <;> rfl
end Formalism.MainNotions.SelectionLemmas.Pf
