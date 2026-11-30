-- Prove2me | solution 1 for GlobalTheory.Serre.IsTensor.pow_mapLeft_pr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:43:38.510602+00:00
-- url     : https://prove2.me/submissions/c8dede91-53aa-48f4-b618-a9a3fcfefa70

import Mathlib
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_ec.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_DegProd
import Definitions.hex_f6.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_RosatiAdj
import Definitions.hex_be.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentation
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PowObjGeometricallyConnected
import Theorems.hex_a3.hex_62.Thm_GlobalTheory_Serre_IsTensor_tmul_sum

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
variable {O : Type} [CommRing O] {G G' H H' : Over S} [GrpObj G] [GrpObj G'] [GrpObj H] [GrpObj H']
variable [IsCommMonObj G] [IsCommMonObj G'] [IsCommMonObj H] [IsCommMonObj H']
open GlobalTheory.Serre.IsTensor
variable {a : OAct O G} {b : OAct O H} {b' : OAct O H'} {M M' : Type} [AddCommGroup M] [Module O M]
  [AddCommGroup M'] [Module O M']
namespace GlobalTheory.Serre.IsTensor
theorem _root_.solution {n k : ℕ} (p : IsPowGrp G' G n) (q : IsPowGrp H G k) (a : OAct O G)
    (A : Matrix (Fin k) (Fin n) O) (i : Fin k) :
    (pow p a).mapLeft (pow q a) (Matrix.toLin' A) ≫ q.pr i = ∏ j, p.pr j ≫ a.act (A i j) := by
  have key : ∀ (T : Over S) (y : T ⟶ G'), y ≫ ∏ j, p.pr j ≫ a.act (A i j) =
      ∏ j, y ≫ p.pr j ≫ a.act (A i j) := fun T y ↦ map_prod (preHom y) _ _
  have := q.hom i
  have : IsMonHom (∏ j, p.pr j ≫ a.act (A i j)) := isMonHom_of_mul_comp _ fun T x y ↦ by
    simp only [key, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have := p.hom j
    have := a.hom (A i j)
    exact MonObj.mul_comp _ _ _
  refine (pow p a).hom_ext fun v ↦ ?_
  simp only [tmul_mapLeft_assoc, pow_tmul_pr, key, pow_tmul_pr_assoc, ← a.mul]
  rw [← self_tmul, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, tmul_sum]
  simp [mul_comm]
end GlobalTheory.Serre.IsTensor
