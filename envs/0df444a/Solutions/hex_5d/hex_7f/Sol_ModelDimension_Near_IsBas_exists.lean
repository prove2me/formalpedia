-- Prove2me | solution 1 for ModelDimension.Near.IsBas.exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:22:43.922729+00:00
-- url     : https://prove2.me/submissions/93d0921b-98fa-4987-aed7-a2b914bf6175

import Mathlib
import Definitions.hex_9c.hex_41.Def_Formalism_LocalToGlobal_ProjectiveLattices_VAtVNeBot
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_09.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieCombBaseChange
import Definitions.hex_46.hex_99.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IsEigenvectorIffLieBasisCoordinates
import Definitions.hex_ec.hex_46.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_CombComb
import Theorems.hex_12.hex_55.Thm_ModelDimension_Near_gc_iff
import Theorems.hex_61.hex_69.Thm_ModelDimension_Near_exists_lift
import Theorems.hex_de.hex_9b.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tan_push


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
variable [IsCommMonObj G] {x : Sp R ⟶ X} {n : ℕ} {V : Fin n → (Sp (DualNumber R) ⟶ G.left)}
omit [IsCommMonObj G]
namespace ModelDimension.Near
namespace IsBas
theorem _root_.solution (hV : IsBas G x V) {w : Sp (DualNumber R) ⟶ G.left} (hw : GT G x w) : ∃ cv, GC G x V cv w := by
  obtain ⟨A, _, _, φ, h, v, hv, hb⟩ := hV
  obtain rfl : (fun j => (v j).left ≫ φ) = V := funext hv
  obtain ⟨w', rfl⟩ := exists_lift h hw.1
  obtain ⟨cv, hcv⟩ := (hb.2 w' ((ReciprocityTheory.ChartRestriction.G.Chart.tan_push h w').2 hw.2)).exists
  exact ⟨cv, (gc_iff h _ _ _).1 hcv⟩
end IsBas
end ModelDimension.Near
