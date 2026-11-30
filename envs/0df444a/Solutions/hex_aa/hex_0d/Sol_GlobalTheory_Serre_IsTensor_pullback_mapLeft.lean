-- Prove2me | solution 1 for GlobalTheory.Serre.IsTensor.pullback_mapLeft
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T08:20:32.27938+00:00
-- url     : https://prove2.me/submissions/b583e44e-ed4c-4455-a997-7463abd01825

import Mathlib
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_ec.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_DegProd
import Definitions.hex_f6.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_RosatiAdj
import Definitions.hex_be.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentation
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PowObjGeometricallyConnected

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
  CartesianMonoidalCategory MonObj TensorProduct
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Serre
variable {S : Scheme.{0}}
variable {O : Type} [CommRing O] {S' : Scheme.{0}} {G H : Over S} {G₁ H₁ : Over S'}
  [GrpObj G] [GrpObj H] [GrpObj G₁] [GrpObj H₁]
variable [IsCommMonObj G] [IsCommMonObj H] [IsCommMonObj G₁] [IsCommMonObj H₁]
  {a : OAct O G} {b : OAct O H} {a₁ : OAct O G₁} {b₁ : OAct O H₁} {f : S' ⟶ S}
  {φ : G₁.left ⟶ G.left} {ψ : H₁.left ⟶ H.left}
open GlobalTheory.Serre.IsTensor
variable {M : Type} [AddCommGroup M] [Module O M]
namespace GlobalTheory.Serre.IsTensor
theorem _root_.solution {H' : Over S} [GrpObj H'] [IsCommMonObj H'] {b' : OAct O H'} {M' : Type}
    [AddCommGroup M'] [Module O M'] (h : IsTensor H b G a M) (h' : IsTensor H' b' G a M')
    (f : S' ⟶ S) (l : M →ₗ[O] M') :
    (h.pullback f).mapLeft (h'.pullback f) l = (Over.pullback f).map (h.mapLeft h' l) :=
  (h.pullback f).hom_ext fun m ↦ by
    rw [tmul_mapLeft, pullback_tmul, pullback_tmul, ← Functor.map_comp, tmul_mapLeft]
end GlobalTheory.Serre.IsTensor
