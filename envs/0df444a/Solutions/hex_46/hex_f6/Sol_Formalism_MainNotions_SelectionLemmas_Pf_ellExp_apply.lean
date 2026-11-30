-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.ellExp_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:49:35.245045+00:00
-- url     : https://prove2.me/submissions/0cbf2397-4705-4482-85be-472e26d9673d

import Definitions.hex_b0.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_TopDegreeComparison
import Definitions.hex_43.hex_9e.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_CoarseLabelFactorisation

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
variable {n' r : ℕ} [NeZero n'] [NeZero r] (X : Dat n' r) (p K : ℕ)
open Classical
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution (l : Fin n' × Fin (r + K) →₀ ℕ) (j : ℤ) (v : ℤ × Fin (r + K)) :
    ellExp X p K l j v = if v.1 ∈ X.toLate j then l (posOf n' v.1, v.2) / p ^ X.F.dist j v.1 else 0 := rfl
end Formalism.MainNotions.SelectionLemmas.Pf
