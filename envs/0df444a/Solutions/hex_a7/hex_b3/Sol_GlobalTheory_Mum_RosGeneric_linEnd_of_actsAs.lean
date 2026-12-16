-- Prove2me | solution 1 for GlobalTheory.Mum.RosGeneric.linEnd_of_actsAs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T08:20:24.216265+00:00
-- url     : https://prove2.me/submissions/a9fde3bf-0cf1-42f2-ac40-2124861fd24c

import Definitions.hex_3a.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusEndOfPadd
import Definitions.hex_0f.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LinEndOfOLinear
import Definitions.hex_34.hex_52.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RosatiAdjointAbelianPartAndClassifyingMapLinear
import Definitions.hex_6a.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsGenRosati
import Definitions.hex_54.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosatiAdjGenericOfCube
import Theorems.hex_52.hex_e0.Thm_GlobalTheory_Mum_EndModel_thickMap_map
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.RosGeneric
namespace GlobalTheory.Mum.RosGeneric
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
    {A : PolAV (Sp (FractionRing R))} {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G]
    (U : UnifPre I D A G) {b : D.toPre.P.A ⟶ D.toPre.P.A} {h : D.toPre.X →+ D.toPre.X} {g : G ⟶ G} [IsMonHom g]
    (hg : ActsAs U b h g) : LinEnd U b h g :=
  ⟨inferInstance, fun _ => inferInstance, fun e => GlobalTheory.Mum.EndModel.thickMap_map g e, fun e => (hg e).1,
    fun e => (hg e).2⟩
end GlobalTheory.Mum.RosGeneric
