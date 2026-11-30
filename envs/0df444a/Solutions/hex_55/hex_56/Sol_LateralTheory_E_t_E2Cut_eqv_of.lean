-- Prove2me | solution 1 for LateralTheory.E.t_E2Cut.eqv_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:44:40.218713+00:00
-- url     : https://prove2.me/submissions/e02f4b5b-a601-4082-b736-9d63502ba3b0

import Definitions.hex_f7.hex_ab.Def_Development_EtaleCohomology_EtaleSheaves_EtaleChapterETwo
import Definitions.hex_92.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_LineHigh

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.t_E2Cut
namespace LateralTheory.E.t_E2Cut
theorem _root_.solution (h9 : A9) {q : ℕ} {i : ℤ} {E E' : Spc} (f : E ⟶ E') (h0 : Function.Bijective (pull _ f (tw q i) 0))
    (h : ∀ n, 0 < n → Subsingleton (Ht q E n i)) (h' : ∀ n, 0 < n → Subsingleton (Ht q E' n i)) : Eqv _ f (tw q i) := by
  intro n
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · have := (h9 _ (tw q i)).1 E n hn
    have := (h9 _ (tw q i)).1 E' n hn
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
  · exact h0
  · have := h n hn
    have := h' n hn
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
end LateralTheory.E.t_E2Cut
