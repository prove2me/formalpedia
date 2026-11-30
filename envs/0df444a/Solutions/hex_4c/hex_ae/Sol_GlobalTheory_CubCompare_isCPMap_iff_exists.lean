-- Prove2me | solution 1 for GlobalTheory.CubCompare.isCPMap_iff_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:19:44.072371+00:00
-- url     : https://prove2.me/submissions/280ca2a1-999e-49ae-976b-46435e878d01

import Mathlib
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_ee.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_CubicalSymmetricTriv
import Definitions.hex_d1.hex_14.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsAffineWeightUnits
import Definitions.hex_18.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueRigMulRight
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.UU GlobalTheory.IndefiniteRowSideFullHecke.CubicalSymmetricTriv
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CubCompare
variable {S S' : Scheme.{0}}
variable {G : Over S} {G' : Over S'} [GrpObj G] [IsCommMonObj G] [GrpObj G'] [IsCommMonObj G']
namespace GlobalTheory.CubCompare
theorem _root_.solution {f : S' ⟶ S} {F : G'.left ⟶ G.left} (hw : F ≫ G.hom = G'.hom ≫ f) (P' : CP G') (P : CP G)
    (w : LB.Iso P'.L.L (P.L.L.pull F)) : IsCPMap P' P f F hw w ↔
      ∃ mul : ∀ (T : Over S') (x y : T ⟶ G'), toBase hw (x * y) = toBase hw x * toBase hw y,
        IsCubSymIso (cubeMapOf mul) (toCubSym P') (toCubSym P) w :=
  ⟨fun h => ⟨h.mul, (isCPMap_iff (cubeMapOf h.mul) P' P w).1 h⟩,
    fun ⟨mul, h⟩ => (isCPMap_iff (cubeMapOf mul) P' P w).2 h⟩
end GlobalTheory.CubCompare
