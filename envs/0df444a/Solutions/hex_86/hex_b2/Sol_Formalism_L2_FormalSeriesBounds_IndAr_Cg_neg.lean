-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.IndAr.Cg.neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:51:37.838764+00:00
-- url     : https://prove2.me/submissions/5a97f1a0-3c2b-4fd8-8f81-4b78581a812e

import Definitions.hex_99.hex_5b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTAvg
import Definitions.hex_12.hex_cb.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePIndAr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
namespace IndAr
variable {C : Type} [Field C] {V : VF C}
private theorem ge_neg_lemma_4 {w : ℝ} {a : C} (ha : V.Ge w a) : V.Ge w (-a) := by
  unfold VF.Ge at *
  rwa [AddValuation.map_neg]
end IndAr
namespace IndAr
variable {C : Type} [Field C] {V : VF C}
variable {O : Type} [CommRing O] {d : ℕ} [NeZero d]
end IndAr
namespace IndAr
variable {C : Type} [Field C] {V : VF C} {O : Type} [CommRing O] {d : ℕ} [NeZero d]
end IndAr
namespace IndAr
variable {C : Type} [Field C] {V : VF C} {O : Type} [CommRing O] {d : ℕ} [NeZero d]
end IndAr
end Formalism.L2.FormalSeriesBounds
end
end

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
open Formalism.L2.FormalSeriesBounds.IndAr
variable {C : Type} [Field C] {V : VF C} {O : Type} [CommRing O] {d : ℕ} [NeZero d]
namespace Formalism.L2.FormalSeriesBounds.IndAr
namespace Cg
theorem _root_.solution {δ : ℝ} {x y : C} (h : Cg V δ x y) : Cg V δ (-x) (-y) := by
  unfold Cg at *
  rw [show -x - -y = -(x - y) by ring]
  exact ge_neg_lemma_4 h
end Cg
end Formalism.L2.FormalSeriesBounds.IndAr
