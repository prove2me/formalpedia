-- Prove2me | solution 1 for ModelDimension.Near.gt_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:23:57.746814+00:00
-- url     : https://prove2.me/submissions/ae9d19ad-67c0-4413-b7b8-00d8a2bd6b13

import Mathlib
import Definitions.hex_9c.hex_41.Def_Formalism_LocalToGlobal_ProjectiveLattices_VAtVNeBot
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_09.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieCombBaseChange
import Definitions.hex_46.hex_99.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IsEigenvectorIffLieBasisCoordinates
import Definitions.hex_ec.hex_46.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_CombComb
import Theorems.hex_57.hex_fe.Thm_ModelDimension_Near_one_push
import Theorems.hex_eb.hex_77.Thm_ModelDimension_Near_alg_fst
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ModelDimension ModelDimension.Near
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Chart (dualMapR)
open scoped CategoryTheory.Obj
variable {X X' : Scheme.{0}} {R R' : Type} [CommRing R] [CommRing R']
variable {G : Over X} [GrpObj G] {G' : Over X'} [GrpObj G'] {f : X' ⟶ X} {φ : G'.left ⟶ G.left}
namespace ModelDimension.Near
theorem _root_.solution (h : IsGrpPullback G' G f φ) {x : Sp R ⟶ X'} {w : Sp (DualNumber R) ⟶ G'.left}
    (h1 : w ≫ G'.hom = spMap (algebraMap R (DualNumber R)) ≫ x) (hw : GT G (x ≫ f) (w ≫ φ)) : GT G' x w := by
  refine ⟨h1, h.1.hom_ext ?_ ?_⟩
  · rw [Category.assoc, hw.2, one_push h]
  · rw [Category.assoc, h1, ← Category.assoc, alg_fst, Category.id_comp]
    exact (Over.w (1 : Over.mk x ⟶ G')).symm
end ModelDimension.Near
