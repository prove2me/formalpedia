-- Prove2me | solution 1 for LateralTheory.E.t_E2Cut.IT.bc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:55:27.36924+00:00
-- url     : https://prove2.me/submissions/3a8871d4-7c11-4e76-9e0e-e41297d1f9f2

import Definitions.hex_f7.hex_ab.Def_Development_EtaleCohomology_EtaleSheaves_EtaleChapterETwo
import Definitions.hex_92.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_LineHigh
import Theorems.hex_a2.hex_e2.Thm_LateralTheory_E_t_E2Cut_IsLine_bc
import Theorems.hex_95.hex_8a.Thm_LateralTheory_E_t_E2Cut_IL_bc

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
namespace IT
theorem _root_.solution {X S : Scheme.{0}} {p : X ⟶ S} (h : IT p) {S' : Scheme.{0}} (t : S' ⟶ S) :
    ∀ {X' : Scheme.{0}} {a : X' ⟶ X} {p' : X' ⟶ S'}, IsPullback a p' p t → IT p' := by
  induction h with
  | int p hp => exact fun w => IT.int _ (MorphismProperty.of_isPullback w hp)
  | step c k p _ hc e ih =>
    intro X' a p' w
    subst e
    have e : (a ≫ c) ≫ k = p' ≫ t := by rw [Category.assoc, w.w]
    have w' : IsPullback a (pullback.lift (a ≫ c) p' e) c (pullback.fst k t) :=
      IsPullback.of_bot (by rw [pullback.lift_snd]; exact w) (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback k t)
    exact IT.step _ _ _ (ih (IsPullback.of_hasPullback k t)) (hc.bc w') (pullback.lift_snd _ _ _)
end IT
end LateralTheory.E.t_E2Cut
