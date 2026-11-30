-- Prove2me | solution 1 for ModelDimension.Near.one_push
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:58:39.370476+00:00
-- url     : https://prove2.me/submissions/f588814a-d13f-436e-8383-f00236fa4336

import Mathlib
import Definitions.hex_9c.hex_41.Def_Formalism_LocalToGlobal_ProjectiveLattices_VAtVNeBot
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_09.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieCombBaseChange
import Definitions.hex_46.hex_99.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IsEigenvectorIffLieBasisCoordinates
import Definitions.hex_ec.hex_46.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_CombComb
import Theorems.hex_2b.hex_9b.Thm_GlobalTheory_LieCombBaseChange_prod_left_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
theorem _root_.solution (h : IsGrpPullback G' G f φ) {S : Scheme.{0}} (x : S ⟶ X') :
    (1 : Over.mk x ⟶ G').left ≫ φ = (1 : Over.mk (x ≫ f) ⟶ G).left := by
  have e := GlobalTheory.LieCombBaseChange.prod_left_comp h (T := Over.mk (x ≫ f)) (T' := Over.mk x) (𝟙 S)
    (Category.id_comp _) (n := 0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
  simp only [List.ofFn_zero, List.prod_nil] at e
  exact e.trans (Category.id_comp _)
end ModelDimension.Near
