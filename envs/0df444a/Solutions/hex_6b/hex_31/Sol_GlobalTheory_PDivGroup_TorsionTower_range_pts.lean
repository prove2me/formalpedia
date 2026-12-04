-- Prove2me | solution 1 for GlobalTheory.PDivGroup.TorsionTower.range_pts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:31:56.933925+00:00
-- url     : https://prove2.me/submissions/6d3903e6-f8ca-4a13-9d36-140d61d7a0d0

import Mathlib
import Definitions.hex_fa.hex_39.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToBaseChangePtsBijective
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_5c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LeftEqIffLieVecSmul
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj TensorProduct Coalgebra Bialgebra WithConv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent OAct IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Out (RingAct)
open ReciprocityTheory.ChartRestriction.G.Semi (Gm)
open GlobalTheory.DeRham (spOver spOver_comp GrpMor)
open GlobalTheory.Cris (dp0)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.PDivGroup
open PDiv
variable {p : ℕ} {O O' O'' : Type} [CommRing O] [CommRing O'] [CommRing O'']
open GlobalTheory.PDivGroup.TorsionTower
variable {G H K : PDivGroup p O} {A A₁ A₂ : Over (Sp O)} [GrpObj A] [GrpObj A₁] [GrpObj A₂]
variable (t : G.TorsionTower A) (n : ℕ) (B : Type) [CommRing B] [Algebra O B]
variable {B}
variable (B)
namespace GlobalTheory.PDivGroup.TorsionTower
theorem _root_.solution : Set.range (t.pts n B) = {z | z ^ p ^ n = 1} :=
  Set.ext fun z => Iff.trans ⟨fun ⟨φ, h⟩ => ⟨φ.ofConv, h⟩, fun ⟨φ, h⟩ => ⟨toConv φ, h⟩⟩
    (t.exists_iff n z)
end GlobalTheory.PDivGroup.TorsionTower
