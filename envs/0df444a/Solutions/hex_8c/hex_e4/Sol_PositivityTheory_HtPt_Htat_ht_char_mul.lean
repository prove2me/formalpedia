-- Prove2me | solution 1 for PositivityTheory.HtPt.Htat.ht_char_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:39:56.661044+00:00
-- url     : https://prove2.me/submissions/2854f5c1-142f-4b69-be82-8de87360c93c

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_cc.hex_7f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HasValues
import Definitions.hex_78.hex_a2.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwhopfSec
import Definitions.hex_fb.hex_79.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHopfMul
import Theorems.hex_1e.hex_26.Thm_PositivityTheory_HtPt_Htat_SeparatedTensorPullback_charValues_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT
noncomputable section
namespace PositivityTheory.HtPt.Htat
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] (T : Type) [CommGroup T] [Finite T] (Γ : QFGroup R T) (χ : T →* Rˣ) (s : Γ(Γ.G.left, ⊤)), Γ.HasValues s (fun t => ((χ t : Rˣ) : R)) → ∀ (Y : Over (Spec (CommRingCat.of R))), (∀ y z : Y ⟶ Γ.G, (y * z).left.appTop s = y.left.appTop s * z.left.appTop s) ∧ (1 : Y ⟶ Γ.G).left.appTop s = 1 :=
  @PositivityTheory.HtPt.Htat.SeparatedTensorPullback.charValues_mul
end PositivityTheory.HtPt.Htat
