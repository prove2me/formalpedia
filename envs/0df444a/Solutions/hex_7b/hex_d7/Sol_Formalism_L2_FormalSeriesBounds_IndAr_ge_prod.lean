-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.IndAr.ge_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:48:40.919003+00:00
-- url     : https://prove2.me/submissions/af0d9022-9aa0-4ff6-8029-70faa8bbd52b

import Definitions.hex_99.hex_5b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTAvg
import Definitions.hex_12.hex_cb.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePIndAr
import Theorems.hex_cc.hex_a6.Thm_Formalism_L2_FormalSeriesBounds_IndAr_valuation_ge_mul_of_nonneg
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
private theorem ge_one_lemma_5 : V.Ge 0 (1 : C) := by
  unfold VF.Ge
  rw [AddValuation.map_one]
  simp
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
theorem _root_.solution {ι : Type} (s : Finset ι) {f : ι → C} (h : ∀ i ∈ s, V.Ge 0 (f i)) : V.Ge 0 (∏ i ∈ s, f i) := by
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    rw [Finset.prod_empty]
    exact ge_one_lemma_5
  · intro a s ha ih h
    rw [Finset.prod_insert ha]
    exact valuation_ge_mul_of_nonneg (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
end Formalism.L2.FormalSeriesBounds.IndAr
