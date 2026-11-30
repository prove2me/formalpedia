-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.IndAr.Cg.sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:05:48.010243+00:00
-- url     : https://prove2.me/submissions/9ba3a341-4920-4e92-bc2e-c8f4b84b3ba8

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
private theorem ge_add_lemma {w : ℝ} {a b : C} (ha : V.Ge w a) (hb : V.Ge w b) : V.Ge w (a + b) :=
  le_trans (le_min ha hb) (V.v.map_add a b)
private theorem ge_zero_lemma_6 (w : ℝ) : V.Ge w (0 : C) := by
  unfold VF.Ge
  rw [AddValuation.map_zero]
  exact le_top
private theorem ge_sum_lemma_7 {ι : Type} (s : Finset ι) {f : ι → C} {w : ℝ} (h : ∀ i ∈ s, V.Ge w (f i)) :
    V.Ge w (∑ i ∈ s, f i) := by
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    rw [Finset.sum_empty]
    exact ge_zero_lemma_6 w
  · intro a s ha ih h
    rw [Finset.sum_insert ha]
    exact ge_add_lemma (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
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
variable {C : Type} [Field C] {V : VF C}
namespace Formalism.L2.FormalSeriesBounds.IndAr
namespace Cg
theorem _root_.solution {ι : Type} (s : Finset ι) {f g : ι → C} {δ : ℝ} (h : ∀ i ∈ s, Cg V δ (f i) (g i)) :
    Cg V δ (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  unfold Cg
  rw [← Finset.sum_sub_distrib]
  exact ge_sum_lemma_7 s h
end Cg
end Formalism.L2.FormalSeriesBounds.IndAr
