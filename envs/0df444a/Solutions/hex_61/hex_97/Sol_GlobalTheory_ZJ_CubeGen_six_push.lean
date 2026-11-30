-- Prove2me | solution 1 for GlobalTheory.ZJ.CubeGen.six_push
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T04:41:23.421302+00:00
-- url     : https://prove2.me/submissions/966feb45-4564-4a9f-b7fc-dbefb25e5833

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_3b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianSchemeProperClosureDataBasicProperties
import Definitions.hex_b7.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MemPadicAlgClValuationSubringIffNormLeOne
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_69.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFacOfClosedPoint
import Theorems.hex_30.hex_22.Thm_GlobalTheory_ZJ_CubeGen_six_map
import Theorems.hex_8b.hex_6d.Thm_GlobalTheory_ZJ_CubeGen_six_comp
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
noncomputable section
open GlobalTheory GlobalTheory.ZJ GlobalTheory.ZJ.CubeGen
variable {S S' : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G] {G' : Over S'} [GrpObj G']
namespace GlobalTheory.ZJ.CubeGen
theorem _root_.solution {f : S' ⟶ S} {a : G'.left ⟶ G.left} (h : IsGrpPullback G' G f a) {T : Over S} {T' : Over S'}
    (r : T'.left ⟶ T.left) (x b c : T ⟶ G) (x' b' c' : T' ⟶ G')
    (hx : x'.left ≫ a = r ≫ x.left) (hb : b'.left ≫ a = r ≫ b.left) (hc : c'.left ≫ a = r ≫ c.left) (i : Fin 6) :
    (six x' b' c' i).left ≫ a = r ≫ (six x b c i).left :=
  (congrArg (fun q => q.left) (six_map (pushHom h T') x' b' c' i)).trans
    (six_comp (T' := Over.mk (T'.hom ≫ f)) r x b c _ _ _ hx hb hc i)
end GlobalTheory.ZJ.CubeGen
