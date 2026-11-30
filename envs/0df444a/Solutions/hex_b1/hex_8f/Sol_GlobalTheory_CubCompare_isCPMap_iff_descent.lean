-- Prove2me | solution 1 for GlobalTheory.CubCompare.isCPMap_iff_descent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T05:07:37.174836+00:00
-- url     : https://prove2.me/submissions/12536b24-f1e6-4eff-bcc1-3ce0a349313d

import Mathlib
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_ee.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_CubicalSymmetricTriv
import Definitions.hex_d1.hex_14.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsAffineWeightUnits
import Definitions.hex_18.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueRigMulRight
import Theorems.hex_c9.hex_04.Thm_GlobalTheory_CubCompare_descent_unique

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
variable {G H B : Over S} [GrpObj G] [IsCommMonObj G] [GrpObj H] [IsCommMonObj H] [GrpObj B] [IsCommMonObj B]
  {i : H ⟶ G} [IsMonHom i] {q : G ⟶ B} [IsMonHom q] {P : CP G} {M : CP B} {w : LB.Iso P.L.L (M.L.L.pull q.left)}
namespace GlobalTheory.CubCompare
theorem _root_.solution (hq : q.left ≫ B.hom = G.hom ≫ 𝟙 S) (hk : i ≫ q = 1) :
    IsCPMap P M (𝟙 S) q.left hq w ↔ ∃! p : LB.Gen (lamOn i P.L.L) × LB.Gen (P.L.L.pull i.left),
      IsBiextTriv P.c i p.1 ∧ IsCubTriv P.c i p.2 ∧ IsEven (toCubSym P) i p.2 ∧ Induces i p.2 p.1 ∧
        IsCubSymDescent (toCubSym P) i p.1 p.2 q (toCubSym M) w := by
  refine ⟨fun h => ?_, fun ⟨_, h, _⟩ => (isCPMap_iff_ofHom hq).2 h.2.2.2.2.2⟩
  obtain ⟨s, σ, a⟩ := exists_descent h hk
  refine ⟨(s, σ), a, fun p b => ?_⟩
  have := descent_unique b.1 a.1 b.2.1.gen a.2.1.gen b.2.2.2.2.1 a.2.2.2.2.1
  exact Prod.ext this.1 this.2
end GlobalTheory.CubCompare
