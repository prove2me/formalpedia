-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.segRen_PsiTan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:15:12.961061+00:00
-- url     : https://prove2.me/submissions/470b17bd-78ee-4971-a37e-6e416eab060f

import Definitions.hex_07.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DplusLeBeS
import Definitions.hex_9a.hex_fc.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_SumSingleApplyZero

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
variable {n' r : ℕ} [NeZero n'] [NeZero r] (X : Dat n' r) (K : ℕ)
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution (O : Type) [CommRing O] (j : ℤ) (κ : Fin (segN X.F j + 1) → Fin K → ℤ)
    (I : ℤ → Finset (Fin K)) :
    segRen X.F j O (r + K) (PsiTan O κ I) = rename (gt X K j) (Psi O κ I) := by
  unfold segRen PsiTan
  rw [rename_rename]
  rfl
end Formalism.MainNotions.SelectionLemmas.Pf
