-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MorphismAlgebraisation.isClosedImmersion_graph
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:10:54.96851+00:00
-- url     : https://prove2.me/submissions/360542e5-fc5b-4f0a-bce9-66efa60a1510

import Mathlib
import Definitions.hex_0b.hex_98.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_FormalAlgebraisation_GEClosedProj
import Definitions.hex_1f.hex_70.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__FormalAlgebraisation_7c2ebf494af3a4ae
import Definitions.hex_34.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalMorphismExistence
import Theorems.hex_b5.hex_0a.Thm_GlobalTheory_CompanionTheory_MorphismAlgebraisation_isPullback_retr
import Theorems.hex_4f.hex_4b.Thm_GlobalTheory_CompanionTheory_MorphismAlgebraisation_graph_retr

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
theorem _root_.solution [IsSeparated hZ] (h : IsPullback b y hX t) (f : Y ⟶ Z)
    (hf : f ≫ hZ = y ≫ t) : IsClosedImmersion (graph hX hZ t h f hf) := by
  have : IsSeparated (retr hX hZ t h) :=
    MorphismProperty.of_isPullback (P := @IsSeparated) (isPullback_retr hX hZ t h) inferInstance
  have : IsClosedImmersion (graph hX hZ t h f hf ≫ retr hX hZ t h) := by
    rw [graph_retr]; infer_instance
  exact IsClosedImmersion.of_comp _ (retr hX hZ t h)
end GlobalTheory.CompanionTheory.MorphismAlgebraisation
