-- Prove2me | solution 1 for LateralTheory.E.t_E2Cut.IL.bc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:49:06.727346+00:00
-- url     : https://prove2.me/submissions/dddaa7d5-e465-446d-92a7-8b982ad25cf3

import Definitions.hex_f7.hex_ab.Def_Development_EtaleCohomology_EtaleSheaves_EtaleChapterETwo
import Definitions.hex_92.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_LineHigh
import Theorems.hex_a2.hex_e2.Thm_LateralTheory_E_t_E2Cut_IsLine_bc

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
namespace IL
theorem _root_.solution {Z S Z' S' : Scheme.{0}} {c : Z ⟶ S} (h : IL c) {a : Z' ⟶ Z} {c' : Z' ⟶ S'} {t : S' ⟶ S}
    (w : IsPullback a c' c t) : IL c' := by
  obtain ⟨L, u, l, hu, hl, rfl⟩ := h
  have e : (a ≫ u) ≫ l = c' ≫ t := by rw [Category.assoc, w.w]
  refine ⟨pullback l t, pullback.lift (a ≫ u) c' e, pullback.snd l t, ?_, hl.bc (IsPullback.of_hasPullback l t), pullback.lift_snd _ _ _⟩
  have w' : IsPullback a (pullback.lift (a ≫ u) c' e) u (pullback.fst l t) :=
    IsPullback.of_bot (by rw [pullback.lift_snd]; exact w) (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback l t)
  exact MorphismProperty.of_isPullback w' hu
end IL
end LateralTheory.E.t_E2Cut
