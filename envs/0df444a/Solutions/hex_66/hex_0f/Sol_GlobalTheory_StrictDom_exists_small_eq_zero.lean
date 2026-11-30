-- Prove2me | solution 1 for GlobalTheory.StrictDom.exists_small_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:31:51.52645+00:00
-- url     : https://prove2.me/submissions/374ba3f9-587a-44dd-8653-953d86ede04b

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_fb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetDetNormPos
import Definitions.hex_64.hex_02.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIsFundamentalDomainAndQuotMeasureEq
import Definitions.hex_20.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImportsLast
import Definitions.hex_59.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSmallEqZero
import Theorems.hex_9e.hex_ae.Thm_GlobalTheory_SmallIntegerVanishing_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
noncomputable section
open GlobalTheory GlobalTheory.StrictDom
open Topology Filter
namespace GlobalTheory.StrictDom
theorem _root_.solution (E : Type) [Field E] [NumberField E] (j : ℕ)
    (Λ : Submodule (𝓞 E) (Fin j → E)) (hΛ : Λ.FG) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ Λ, (∀ (w : InfinitePlace E) a, w (y a) < δ) → y = 0 := by
  first
  | exact @_root_.GlobalTheory.SmallIntegerVanishing.main
  | exact _root_.GlobalTheory.SmallIntegerVanishing.main
  | (apply _root_.GlobalTheory.SmallIntegerVanishing.main <;> assumption)
  | (intros; apply _root_.GlobalTheory.SmallIntegerVanishing.main <;> assumption)
  | (intros; apply @_root_.GlobalTheory.SmallIntegerVanishing.main <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.SmallIntegerVanishing.main ..)
end GlobalTheory.StrictDom
