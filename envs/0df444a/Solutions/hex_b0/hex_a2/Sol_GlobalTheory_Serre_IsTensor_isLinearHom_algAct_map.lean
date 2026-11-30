-- Prove2me | solution 1 for GlobalTheory.Serre.IsTensor.isLinearHom_algAct_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:18:21.427394+00:00
-- url     : https://prove2.me/submissions/f88ff395-6d1d-4afa-81c7-10aded8ba979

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
open GlobalTheory.Serre.IsTensor
variable {O : Type} [CommRing O]
  {G G' G'' H H' H'' : Over S} [GrpObj G] [GrpObj G'] [GrpObj G''] [GrpObj H] [GrpObj H']
  [GrpObj H''] [IsCommMonObj G] [IsCommMonObj G'] [IsCommMonObj G''] [IsCommMonObj H]
  [IsCommMonObj H'] [IsCommMonObj H'']
  {a : OAct O G} {a' : OAct O G'} {a'' : OAct O G''} {b : OAct O H} {b' : OAct O H'}
  {b'' : OAct O H''}
  {M M' M'' : Type} [AddCommGroup M] [Module O M] [AddCommGroup M'] [Module O M']
  [AddCommGroup M''] [Module O M''] {T T' : Over S}
variable (h : IsTensor H b G a M) (O' : Type) [CommRing O'] [Algebra O O'] [Module O' M]
  [IsScalarTower O O' M]
variable {O'}
namespace GlobalTheory.Serre.IsTensor
theorem _root_.solution [Module O' M'] [IsScalarTower O O' M']
    (h' : IsTensor H' b' G' a' M') (φ : M →ₗ[O'] M') {f : G ⟶ G'} (hf : IsLinearHom a a' f) :
    IsLinearHom (h.algAct O') (h'.algAct O') (h.map h' (φ.restrictScalars O) hf) :=
  ⟨inferInstance, fun c ↦ by
    have := (h.algAct O').hom c
    have := (h'.algAct O').hom c
    exact h.hom_ext fun m ↦ by simp⟩
end GlobalTheory.Serre.IsTensor
