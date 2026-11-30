-- Prove2me | solution 1 for GlobalTheory.TorsionTranslate.exists_ratio_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T07:57:22.913321+00:00
-- url     : https://prove2.me/submissions/19b2ba72-15fe-4621-b621-71e2e7f69953

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_4d.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifPowOf3
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_a6.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigIsoCongr
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Definitions.hex_ae.hex_82.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ComparisonTorusInvariant
import Definitions.hex_e3.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpandsAtTranslateTorsion
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory
open GlobalTheory.TorsionTranslate
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace GlobalTheory.TorsionTranslate
theorem _root_.solution {S T E B G : Scheme.{0}} {M : LB B} {L : LB G} {F : E ⟶ B} {F' : E ⟶ G}
    (w : LB.Iso (L.pull F') (M.pull F)) (hw : w.IsGen) {K : Type} [Fintype K] {ε : K → ℤ} (φ : K → (S ⟶ B))
    (φ' : K → (S ⟶ G)) (θ : T ⟶ S) (p : K → (T ⟶ E)) (hp : ∀ k, p k ≫ F = θ ≫ φ k) (hp' : ∀ k, p k ≫ F' = θ ≫ φ' k)
    (t : LB.Gen (LB.LinComb M φ ε)) (ht : t.IsGen) (t' : LB.Gen (LB.LinComb L φ' ε)) (ht' : t'.IsGen)
    (j₀ : K → M.ι) (h₀ : LB.wchart M φ j₀ = ⊤) (j₀' : K → L.ι) (h₀' : LB.wchart L φ' j₀' = ⊤) :
    ∃ ρ : Γ(T, ⊤)ˣ, ∀ (Z : Scheme.{0}) (r : Z ⟶ T) (z : Z) (j : K → M.ι) (j' : K → L.ι),
      (r ≫ θ) z ∈ LB.wchart M φ j → (r ≫ θ) z ∈ LB.wchart L φ' j' →
      gm r z ⊤ ρ * gm (r ≫ θ) z (LB.wchart M φ j) (t.s j) =
        gm (r ≫ θ) z (LB.wchart L φ' j') (t'.s j') * ∏ k, gw w (r ≫ p k) z (j k) (fun _ => j' k) ^ ε k := by
  have pg := (isGen_iff w).1 hw
  have m : ∀ (j : K → M.ι) (y : T), θ y ∈ LB.wchart M φ j → ∀ k, F (p k y) ∈ M.U (j k) := fun j y hy k =>
    (congrArg (fun g => g y ∈ M.U (j k)) (hp k)).mpr (Set.mem_iInter.1 hy k)
  have m' : ∀ (j : K → L.ι) (y : T), θ y ∈ LB.wchart L φ' j → ∀ k, F' (p k y) ∈ L.U (j k) := fun j y hy k =>
    (congrArg (fun g => g y ∈ L.U (j k)) (hp' k)).mpr (Set.mem_iInter.1 hy k)
  have a₀ : ∀ s, s ∈ LB.wchart M φ j₀ := fun s => by rw [h₀]; trivial
  have a₀' : ∀ s, s ∈ LB.wchart L φ' j₀' := fun s => by rw [h₀']; trivial
  have l₁ : (⊤ : T.Opens) ≤ θ ⁻¹ᵁ LB.wchart M φ j₀ := fun y _ => a₀ _
  have l₂ : (⊤ : T.Opens) ≤ θ ⁻¹ᵁ LB.wchart L φ' j₀' := fun y _ => a₀' _
  have l₃ : ∀ k, (⊤ : T.Opens) ≤ p k ⁻¹ᵁ ((M.pull F).U (fun _ => j₀ k) ⊓ (L.pull F').U (fun _ => j₀' k)) :=
    fun k y _ => ⟨mem_pull.2 (m j₀ y (a₀ _) k), mem_pull.2 (m' j₀' y (a₀' _) k)⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Γ(T, ⊤)ˣ, ∀ (Z : Scheme.{0}) (r : Z ⟶ T) (z : Z), gm r z ⊤ ρ =
      gm (r ≫ θ) z (LB.wchart L φ' j₀') (t'.s j₀') * (∏ k, gw w (r ≫ p k) z (j₀ k) (fun _ => j₀' k) ^ ε k) *
        (gm (r ≫ θ) z (LB.wchart M φ j₀) (t.s j₀))⁻¹ :=
    ⟨res l₂ (pullU θ _ (t'.s j₀')) * (∏ k, res (l₃ k) (pullU (p k) _ (w.s (fun _ => j₀ k, fun _ => j₀' k))) ^ ε k) *
      (res l₁ (pullU θ _ (t.s j₀)))⁻¹, fun Z r z => (map_mul _ _ _).trans (congrArg₂ (· * ·)
        ((map_mul _ _ _).trans (congrArg₂ (· * ·)
          ((gm_res r z l₂ trivial _).trans (gm_pull r θ z _ (a₀' _) _))
          ((map_prod _ _ _).trans (Finset.prod_congr rfl fun k _ => (map_zpow _ _ _).trans (congrArg (· ^ ε k)
            ((gm_res r z (l₃ k) trivial _).trans (gm_pull r (p k) z _ (l₃ k trivial) _)))))))
        ((map_inv _ _).trans (congrArg (·⁻¹) ((gm_res r z l₁ trivial _).trans (gm_pull r θ z _ (a₀ _) _)))))⟩
  refine ⟨ρ, fun Z r z j j' hj hj' => ?_⟩
  have e₁ := gen_trans ht (r ≫ θ) z hj (a₀ _)
  have e₂ := gen_trans ht' (r ≫ θ) z hj' (a₀' _)
  have e₃ : ∏ k, gw w (r ≫ p k) z (j k) (fun _ => j' k) ^ ε k = trF φ ε (r ≫ θ) z j j₀ * (trF φ' ε (r ≫ θ) z j' j₀')⁻¹ *
      ∏ k, gw w (r ≫ p k) z (j₀ k) (fun _ => j₀' k) ^ ε k := by
    rw [trF, trF, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [pg Z (r ≫ p k) z (j k) (j₀ k) (fun _ => j' k) (fun _ => j₀' k) (m j _ hj k) (m j₀ _ (a₀ _) k)
      (mem_pull.2 (m' j' _ hj' k)) (mem_pull.2 (m' j₀' _ (a₀' _) k)),
      gm_pull_g L F' (r ≫ p k) z (fun _ => j' k) (fun _ => j₀' k) (mem_pull.2 (m' j' _ hj' k))
        (mem_pull.2 (m' j₀' _ (a₀' _) k)), mul_zpow, mul_zpow, inv_zpow, Category.assoc, Category.assoc, hp, hp',
      Category.assoc, Category.assoc]
  rw [hρ, e₁, e₂, e₃]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel
end GlobalTheory.TorsionTranslate
