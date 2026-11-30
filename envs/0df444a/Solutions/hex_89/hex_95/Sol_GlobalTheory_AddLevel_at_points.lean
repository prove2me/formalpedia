-- Prove2me | solution 1 for GlobalTheory.AddLevel.at_points
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:01:40.709423+00:00
-- url     : https://prove2.me/submissions/da3ec530-70a5-4282-a9f1-420fc33dbefa

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_bc.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PsiScal
import Definitions.hex_99.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueSamePt
import Definitions.hex_19.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorusCoordAdd
import Definitions.hex_31.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AdditionFactorThroughCubicalEvenIso
import Definitions.hex_c4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CubCoordMulMulInv
import Definitions.hex_72.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorusCoordinateSumDifferenceAdditionFactor
import Theorems.hex_fa.hex_72.Thm_GlobalTheory_AddLevel_expand_alg
import Theorems.hex_0d.hex_ea.Thm_GlobalTheory_AddLevel_exp_at
import Theorems.hex_df.hex_a1.Thm_GlobalTheory_AddLevel_additionFormulaFactor_comparisonIso_value
import Theorems.hex_f4.hex_6d.Thm_GlobalTheory_AddLevel_torusCoordinate_sum_difference_additionFactor
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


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
open GlobalTheory.UU
open GlobalTheory GlobalTheory.AddLevel
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegPre R}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
  {e : ℕ}
namespace GlobalTheory.AddLevel
theorem _root_.solution (hGF : GlobalFnsSt) (U : PreU I D A G) (θ : U.SecGT (𝟙_ _) 1) (f₀ : ∀ α, SecBT D (𝟙_ _) 1 α) (r : R)
    (n : ℕ) (σ σ' : Fin n → U.SecGT (𝟙_ _) 2) (f f' : Fin n → ∀ α, SecBT D (𝟙_ _) 2 α) (hA : U.AddG θ r σ σ')
    (hθ : U.ExpT (𝟙_ _) 1 θ f₀) (hσ : ∀ i, U.ExpT (𝟙_ _) 2 (σ i) (f i) ∧ U.ExpT (𝟙_ _) 2 (σ' i) (f' i)) (e : ℕ) :
    ∃ s₀ : Finset D.X, ∀ (T' : Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1))))) (x' y' : T' ⟶ thickObj R I e G)
      (x y : (Over.map (thick R I e)).obj T' ⟶ D.P.A), x = toB (U.gt e) T' x' → y = toB (U.gt e) T' y' →
      ∀ (z : ((Over.map (thick R I e)).obj T').left) (J), Good D.P.L z J →
      (∀ a ∉ s₀, sval (f₀ a) (lift (toUnit _) (x * y)).left z J = 0 ∧
        sval (f₀ a) (lift (toUnit _) (x * y⁻¹)).left z J = 0) ∧ ∀ s : Finset D.X, s₀ ⊆ s →
      ∑ α ∈ s, ∑ β ∈ s, (∑ i, sval (f i α) (lift (toUnit _) x).left z J * sval (f' i β) (lift (toUnit _) y).left z J) *
        ((val (Z := ((Over.map (thick R I e)).obj T').left) ((U.gt e).t α) x'.left z J).val *
          (val (Z := ((Over.map (thick R I e)).obj T').left) ((U.gt e).t β) y'.left z J).val) =
      ∑ a ∈ s₀, ∑ b ∈ s₀, gs (𝟙 _) z ⊤ (scal ((Over.map (thick R I e)).obj T').hom r) * (kapV D a b z J x y).val *
        (sval (f₀ a) (lift (toUnit _) (x * y)).left z J * sval (f₀ b) (lift (toUnit _) (x * y⁻¹)).left z J) *
        ((val (Z := ((Over.map (thick R I e)).obj T').left) ((U.gt e).t (a + b)) x'.left z J).val *
          (val (Z := ((Over.map (thick R I e)).obj T').left) ((U.gt e).t (a - b)) y'.left z J).val) := by
  classical
  obtain ⟨s₁, h₁⟩ := exp_at U hθ e
  choose s₂ h₂ using fun i => exp_at U (hσ i).1 e
  choose s₃ h₃ using fun i => exp_at U (hσ i).2 e
  obtain ⟨s₀, a₁, a₂, a₃⟩ : ∃ s₀ : Finset D.X, s₁ ⊆ s₀ ∧ (∀ i, s₂ i ⊆ s₀) ∧ ∀ i, s₃ i ⊆ s₀ :=
    ⟨s₁ ∪ (Finset.univ.biUnion s₂ ∪ Finset.univ.biUnion s₃), Finset.subset_union_left,
      fun i => ((Finset.subset_biUnion_of_mem s₂ (Finset.mem_univ i)).trans Finset.subset_union_left).trans
        Finset.subset_union_right,
      fun i => ((Finset.subset_biUnion_of_mem s₃ (Finset.mem_univ i)).trans Finset.subset_union_right).trans
        Finset.subset_union_right⟩
  refine ⟨s₀, fun T x y _ _ hx hy z J hJ => ?_⟩
  subst hx hy
  obtain ⟨JG, hG⟩ := exists_good_pt U.P.L.isLB z
  have p := h₁ T (x * y) z JG J hG hJ
  have m := h₁ T (x * y⁻¹) z JG J hG hJ
  simp only [map_mul, map_inv] at p m
  refine ⟨fun a ha => ⟨p.1 a fun h => ha (a₁ h), m.1 a fun h => ha (a₁ h)⟩, fun s hs => ?_⟩
  exact expand_alg s s₀ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun i => (h₂ i T x z JG J hG hJ).2 s ((a₂ i).trans hs)) (fun i => (h₃ i T y z JG J hG hJ).2 s ((a₃ i).trans hs))
    (p.2 s₀ a₁) (m.2 s₀ a₁) (hA _ (toG G T x) (toG G T y) z JG hG) (additionFormulaFactor_comparisonIso_value U hG hJ _ (fun _ => rfl) x y)
    (torusCoordinate_sum_difference_additionFactor hGF (U.gt e) hJ x y)
end GlobalTheory.AddLevel
