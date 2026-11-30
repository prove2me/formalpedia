-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MorphismAlgebraisation.retr_snd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:10:55.379799+00:00
-- url     : https://prove2.me/submissions/82d415e8-d8e6-4fd3-89d4-bfec8c925895

import Mathlib
import Definitions.hex_0b.hex_98.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_FormalAlgebraisation_GEClosedProj
import Definitions.hex_1f.hex_70.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__FormalAlgebraisation_7c2ebf494af3a4ae
import Definitions.hex_34.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalMorphismExistence

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out PositivityTheory.FormalThickening
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MorphismAlgebraisation
variable {S Se X Z Y : Scheme.{0}} (hX : X ⟶ S) (hZ : Z ⟶ S) (t : Se ⟶ S) {b : Y ⟶ X} {y : Y ⟶ Se}
namespace GlobalTheory.CompanionTheory.MorphismAlgebraisation
theorem _root_.solution (h : IsPullback b y hX t) : retr hX hZ t h ≫ y = pullback.snd _ t :=
  h.lift_snd _ _ _
end GlobalTheory.CompanionTheory.MorphismAlgebraisation
