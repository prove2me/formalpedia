-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MorphismAlgebraisation.graph_retr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:59:01.152476+00:00
-- url     : https://prove2.me/submissions/3c986e7a-adb3-407f-aca2-ece6256e2878

import Mathlib
import Definitions.hex_0b.hex_98.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_FormalAlgebraisation_GEClosedProj
import Definitions.hex_1f.hex_70.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__FormalAlgebraisation_7c2ebf494af3a4ae
import Definitions.hex_34.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalMorphismExistence
import Theorems.hex_a1.hex_44.Thm_GlobalTheory_CompanionTheory_MorphismAlgebraisation_retr_fst
import Theorems.hex_52.hex_2f.Thm_GlobalTheory_CompanionTheory_MorphismAlgebraisation_retr_snd
import Theorems.hex_b4.hex_ed.Thm_GlobalTheory_CompanionTheory_MorphismAlgebraisation_graph_fst_fst
import Theorems.hex_92.hex_c3.Thm_GlobalTheory_CompanionTheory_MorphismAlgebraisation_graph_fst_snd
import Theorems.hex_90.hex_bf.Thm_GlobalTheory_CompanionTheory_MorphismAlgebraisation_graph_snd
import Theorems.hex_d2.hex_87.Thm_GlobalTheory_Published_FormalAlgebraisation_Morphisms_hom_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero


attribute [reassoc (attr := simp)] GlobalTheory.CompanionTheory.MorphismAlgebraisation.graph_fst_fst
attribute [reassoc (attr := simp)] GlobalTheory.CompanionTheory.MorphismAlgebraisation.graph_fst_snd
attribute [reassoc (attr := simp)] GlobalTheory.CompanionTheory.MorphismAlgebraisation.graph_snd

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out PositivityTheory.FormalThickening
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MorphismAlgebraisation
variable {S Se X Z Y : Scheme.{0}} (hX : X ⟶ S) (hZ : Z ⟶ S) (t : Se ⟶ S) {b : Y ⟶ X} {y : Y ⟶ Se}
namespace GlobalTheory.CompanionTheory.MorphismAlgebraisation
theorem _root_.solution (h : IsPullback b y hX t) (f : Y ⟶ Z) (hf : f ≫ hZ = y ≫ t) :
    graph hX hZ t h f hf ≫ retr hX hZ t h = 𝟙 Y := by
  apply h.hom_ext
  · simp [retr_fst]
  · simp [retr_snd]
end GlobalTheory.CompanionTheory.MorphismAlgebraisation
