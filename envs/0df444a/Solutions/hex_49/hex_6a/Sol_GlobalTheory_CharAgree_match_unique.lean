-- Prove2me | solution 1 for GlobalTheory.CharAgree.match_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:10:04.411989+00:00
-- url     : https://prove2.me/submissions/dbe5586c-9898-471d-8d73-8a0560b85776

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_0c.hex_48.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValTorusPointAndTranslate
import Definitions.hex_a5.hex_58.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnifPreAbelianPartIso
import Definitions.hex_19.hex_53.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsAddEquivOfSplitTorusIso
import Definitions.hex_e1.hex_79.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ValueAtUnitSection
import Definitions.hex_6f.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnifPreCharacterGroupIso
import Theorems.hex_25.hex_f1.Thm_GlobalTheory_CharAgree_comp_q_eq_one_iff
import Theorems.hex_95.hex_62.Thm_GlobalTheory_CharAgree_connected_thick
import Theorems.hex_6f.hex_c4.Thm_GlobalTheory_SplitTorusHom_charUnit_injective
import Theorems.hex_d1.hex_42.Thm_GlobalTheory_TorusCoord_val_torus_point_and_translate
import Theorems.hex_93.hex_60.Thm_GlobalTheory_TorusNil_exists_chart
import Theorems.hex_27.hex_be.Thm_GlobalTheory_gtCoord_i_comp_q
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.CharAgree
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D D' : DegPre R} {e : ℕ}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
variable [IsLocalRing R] [IsNoetherianRing R] (hI : I ≠ ⊤)
include hI
namespace GlobalTheory.CharAgree
theorem _root_.solution (g : GtCoord I D e G) (g' : GtCoord I D' e G) {f f' : D'.X → D.X}
    (h : Match g g' f) (h' : Match g g' f') : f = f' := by
  funext x
  have := connected_thick hI e
  refine SplitTorusHom.charUnit_injective (S := Spec (CommRingCat.of (R ⧸ I ^ (e + 1))))
    (congrArg Units.val (unit_ext fun z _ => ?_))
  choose J hJ using fun ψ : (splitTorus _ D.X).left ⟶ D.P.A.left => exists_chart D.P.isLB (ψ z)
  choose J' hJ' using fun ψ : (splitTorus _ D.X).left ⟶ D'.P.A.left => exists_chart D'.P.isLB (ψ z)
  have c := (comp_q_eq_one_iff g g.i).1 g.isKernel.w
  have c' := (comp_q_eq_one_iff g' g.i).1 (gtCoord_i_comp_q hI g' g)
  have k := fun χ =>
    (TorusCoord.val_torus_point_and_translate R I D e G g _ (𝟙 _) 1 z J hJ χ).1
  simp only [Category.id_comp] at k
  exact (k _).symm.trans (((h _ _ z J J' hJ hJ' c c' x).trans
    (h' _ _ z J J' hJ hJ' c c' x).symm).trans (k _))
end GlobalTheory.CharAgree
