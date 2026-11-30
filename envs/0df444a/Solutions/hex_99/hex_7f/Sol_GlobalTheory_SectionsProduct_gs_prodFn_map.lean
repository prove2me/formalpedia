-- Prove2me | solution 1 for GlobalTheory.SectionsProduct.gs_prodFn_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-24T20:56:06.901554+00:00
-- url     : https://prove2.me/submissions/77599c22-b978-4c8d-a19a-9eceefd19ada

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_e2.hex_22.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_MemRangeRTensorOfForallDual
import Definitions.hex_c6.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SectionLinCombFiberProductSeparated
import Theorems.hex_04.hex_41.Thm_GlobalTheory_SectionsProduct_gs_prodFn_tmul
import Theorems.hex_b7.hex_3e.Thm_GlobalTheory_SectionsProduct_gs_prodFn_add
import Theorems.hex_aa.hex_78.Thm_GlobalTheory_SectionsProduct_gs_prodFn_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open TensorProduct TopologicalSpace
noncomputable section
open GlobalTheory GlobalTheory.SectionsProduct
open GlobalTheory.KuennethOne
variable {B Y T S X₁ X₂ W : Scheme.{0}} {L : LB B} {K : Type} [Fintype K]
variable {p : W ⟶ X₁} {q : W ⟶ X₂} {i₁ : X₁ ⟶ S} {i₂ : X₂ ⟶ S} (H : IsPullback p q i₁ i₂)
variable {U U' : X₁.Opens} {V V' : X₂.Opens} (r : T ⟶ W) (z : T) (hz : r z ∈ p ⁻¹ᵁ U ⊓ q ⁻¹ᵁ V)
include hz
namespace GlobalTheory.SectionsProduct
theorem _root_.solution (hz' : r z ∈ p ⁻¹ᵁ U' ⊓ q ⁻¹ᵁ V') (f : Fn i₁ U →ₗ[Γ(S, ⊤)] Fn i₁ U')
    (g : Fn i₂ V →ₗ[Γ(S, ⊤)] Fn i₂ V') (c d : T.presheaf.stalk z)
    (hf : ∀ a, gs (r ≫ p) z U' (f a) = c * gs (r ≫ p) z U a) (hg : ∀ a, gs (r ≫ q) z V' (g a) = d * gs (r ≫ q) z V a)
    (t) : gs r z _ (prodFn H U' V' (TensorProduct.map f g t)) = c * d * gs r z _ (prodFn H U V t) := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, gs_prodFn_zero H r z hz, gs_prodFn_zero H r z hz', mul_zero]
  | tmul a b => rw [TensorProduct.map_tmul, gs_prodFn_tmul H r z hz, gs_prodFn_tmul H r z hz', hf, hg]; ring
  | add x y hx hy => rw [map_add, gs_prodFn_add H r z hz, gs_prodFn_add H r z hz', hx, hy, mul_add]
end GlobalTheory.SectionsProduct
