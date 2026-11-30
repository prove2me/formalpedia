-- Prove2me | solution 1 for GlobalTheory.Et.Small.good_over
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:55:06.273777+00:00
-- url     : https://prove2.me/submissions/0ed69f47-a857-45bf-bd12-f583c42f6fc8

import Mathlib
import Definitions.hex_d9.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsMatrixForm
import Definitions.hex_20.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NonemptyEquivEllAdicCohomology
import Theorems.hex_60.hex_69.Thm_GlobalTheory_Et_Small_good_pushforward
import Theorems.hex_db.hex_c1.Thm_GlobalTheory_Et_Small_final_sliceDiscrete

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
open GlobalTheory GlobalTheory.Et GlobalTheory.Et.Small
universe w w' v₁ v₂ v₃ u₁ u₂ u₃
namespace GlobalTheory.Et.Small
theorem _root_.solution {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C) (X : C) :
    Good ((Over.forget X).sheafPushforwardContinuous Ab.{1} (J.over X) J) := by
  refine good_pushforward _ _ _ fun U => ?_
  have := final_sliceDiscrete X U
  have : AB4OfSize.{0} Ab.{1} := AB4OfSize_shrink.{0, 1} _
  exact hasExactColimitsOfShape_of_final _ (sliceDiscrete X U)
end GlobalTheory.Et.Small
