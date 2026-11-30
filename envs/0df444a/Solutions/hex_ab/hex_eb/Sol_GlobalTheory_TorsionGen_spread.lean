-- Prove2me | solution 1 for GlobalTheory.TorsionGen.spread
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:22:20.153299+00:00
-- url     : https://prove2.me/submissions/b106fc2e-71bf-49f7-bea1-df8fb7c7277a

import Mathlib
import Definitions.hex_0c.hex_c7.Def_ReciprocityTheory_DualLattices_TowerZeroSurjective
import Definitions.hex_f4.hex_79.Def_ReciprocityTheory_DualLattices_LinPairStatement
import Definitions.hex_59.hex_e7.Def_ReciprocityTheory_DualLattices_SubMemOfCompat
import Definitions.hex_ac.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_LePreimageOfNil
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_11.hex_56.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_Biextensions_GenericFiberCubeInclusion
import Definitions.hex_77.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_AlWellDefSt
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_cd.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ProdCocycleMul
import Theorems.hex_90.hex_75.Thm_GlobalTheory_TorsionGen_exists_first
import Theorems.hex_53.hex_38.Thm_GlobalTheory_TorsionGen_exists_second
import Theorems.hex_50.hex_dd.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_unique__84c95b4ccdb0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct IsLocalRing Matrix CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.PGsh ReciprocityTheory.PGsh.Up ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Be2 ReciprocityTheory.ChartRestriction.G.Chart
open scoped CategoryTheory.Obj CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.TorsionGen
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G] {P : LB (G ⊗ G).left} (β : IsBiext G P)
namespace GlobalTheory.TorsionGen
theorem _root_.solution {T : Over S} (x y : T ⟶ G) (n : ℕ) (hx : x ^ n = 1) (hy : y ^ n = 1)
    (h : ∀ (z : T.left) (J), Good P z J → ∏ k ∈ Finset.range n, val β.law1 (lift (x ^ k) (lift x y)).left z J =
      ∏ k ∈ Finset.range n, val β.law2 (lift x (lift (y ^ k) y)).left z J)
    (T' : Over S) (ρ : T' ⟶ T) (z : T'.left) (J) (hJ : Good P z J) :
    ∏ k ∈ Finset.range n, val β.law1 (lift ((ρ ≫ x) ^ k) (lift (ρ ≫ x) (ρ ≫ y))).left z J =
      ∏ k ∈ Finset.range n, val β.law2 (lift (ρ ≫ x) (lift ((ρ ≫ y) ^ k) (ρ ≫ y))).left z J := by
  obtain ⟨t₁, g₁, v₁⟩ := exists_first β x y n
  obtain ⟨t₂, g₂, v₂⟩ := exists_second β x y n
  rw [← v₁ T' ρ z J hJ, ← v₂ T' ρ z J hJ]
  refine gen_unique' β.isLB (fun U _ k => ?_) (𝟙 T.left) (𝟙 T.left) (Category.id_comp _)
    (fun a => ⟨a, by simp⟩) g₁ g₂ (fun w I hI => ?_) _ ρ.left z J hJ
  · rw [hx, hy]
    simp [Fin.prod_univ_succ]
  · have e₁ := v₁ T (𝟙 T) w I hI
    have e₂ := v₂ T (𝟙 T) w I hI
    simp only [Category.id_comp] at e₁ e₂
    exact e₁.trans ((h w I hI).trans e₂.symm)
end GlobalTheory.TorsionGen
