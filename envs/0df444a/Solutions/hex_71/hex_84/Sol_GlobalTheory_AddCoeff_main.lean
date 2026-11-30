-- Prove2me | solution 1 for GlobalTheory.AddCoeff.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T17:08:11.393627+00:00
-- url     : https://prove2.me/submissions/2f8528c8-d3fd-4449-a0c3-4db0262f7dd9

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_bc.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PsiScal
import Definitions.hex_99.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueSamePt
import Definitions.hex_72.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorusCoordinateSumDifferenceAdditionFactor
import Definitions.hex_3d.hex_93.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSecFinsum
import Definitions.hex_c0.hex_16.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RepSymInv
import Definitions.hex_f9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AdditionFormulaCoefficientsAbelianSquare
import Theorems.hex_6e.hex_59.Thm_GlobalTheory_AddCoeff_sum_diff_inj
import Theorems.hex_9b.hex_de.Thm_GlobalTheory_AddCoeff_reindex
import Theorems.hex_cf.hex_e3.Thm_GlobalTheory_AddCoeff_sval_zero_of
import Theorems.hex_71.hex_ee.Thm_GlobalTheory_AddCoeff_gs_scal
import Theorems.hex_ac.hex_b3.Thm_GlobalTheory_AddCoeff_exists_sub_scale
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_fa.hex_a2.Thm_GlobalTheory_LiftTest_main
import Theorems.hex_b7.hex_66.Thm_GlobalTheory_UU_BoxSec_main
import Theorems.hex_2a.hex_48.Thm_GlobalTheory_WeightTwo_main
import Theorems.hex_c9.hex_60.Thm_GlobalTheory_addition_formula_expanded_at_level
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
open GlobalTheory GlobalTheory.AddCoeff
open ReciprocityTheory.ChartRestriction.G.DVR
namespace GlobalTheory.AddCoeff
theorem _root_.solution : GlobalFnsSt → (AllPre fun {V} _ _ _ {D} {A} {G} _ _ U => ∀ (θ : U.SecGT (𝟙_ _) 1) (f₀ : ∀ α, SecBT D (𝟙_ _) 1 α) (r : V) (n : ℕ) (σ σ' : Fin n → U.SecGT (𝟙_ _) 2) (f f' : Fin n → ∀ α, SecBT D (𝟙_ _) 2 α), U.AddG θ r σ σ' → U.ExpT (𝟙_ _) 1 θ f₀ → (∀ i, U.ExpT (𝟙_ _) 2 (σ i) (f i) ∧ U.ExpT (𝟙_ _) 2 (σ' i) (f' i)) → AddB D (𝟙_ _) f₀ r f f') := by
  classical
  intro hGF V _ _ _ hV D A G _ _ U θ f₀ r n σ σ' f f' hA hθ hσ
  have hlev := GlobalTheory.addition_formula_expanded_at_level hGF V hV D A G U θ f₀ r n σ σ' f f' hA hθ hσ
  have hbox := GlobalTheory.UU.BoxSec.main V D (𝟙_ _) (toUnit _)
  have hd : ∀ p : D.X × D.X, ∃ d : LB.Sec (LB.LinComb D.P.L (K := Fin 4 ⊕ Fin 4) (Sum.elim (fun i => (fst D.P.A D.P.A).left ≫ D.famφB p.1 i) (fun i => (snd D.P.A D.P.A).left ≫ D.famφB p.2 i)) (Sum.elim (DegPre.famε 2) (DegPre.famε 2))),
      ∀ (T : Over (Spec (CommRingCat.of V))) (x y : T ⟶ D.P.A) (z : T.left) (J), Good D.P.L z J →
        (∀ a b, p.1 = a + b → p.2 = a - b → sval d (lift x y).left z J =
          ∑ i, sval (f i p.1) (lift (toUnit T) x).left z J * sval (f' i p.2) (lift (toUnit T) y).left z J -
          gs (𝟙 _) z ⊤ (scal T.hom r) * (kapV D a b z J x y).val *
            (sval (f₀ a) (lift (toUnit T) (x * y)).left z J * sval (f₀ b) (lift (toUnit T) (x * y⁻¹)).left z J)) ∧
        ((¬ ∃ a b, p.1 = a + b ∧ p.2 = a - b) → sval d (lift x y).left z J =
          ∑ i, sval (f i p.1) (lift (toUnit T) x).left z J * sval (f' i p.2) (lift (toUnit T) y).left z J) := by
    rintro ⟨α, β⟩
    obtain ⟨d₁, h₁⟩ := (hbox α β).1 n (fun i => f i α) (fun i => f' i β)
    simp only [comp_toUnit] at h₁
    by_cases h : ∃ a b, α = a + b ∧ β = a - b
    · obtain ⟨a, b, ha, hb⟩ := h
      obtain ⟨d₂, h₂⟩ := (hbox α β).2 a b (f₀ a) (f₀ b) ha hb
      simp only [comp_toUnit] at h₂
      obtain ⟨d, hd⟩ := exists_sub_scale d₁ d₂ (scal (D.P.A ⊗ D.P.A).hom r)
      refine ⟨d, fun T x y z J hJ => ⟨fun a' b' ha' hb' => ?_, fun h => absurd ⟨a, b, ha, hb⟩ h⟩⟩
      obtain ⟨rfl, rfl⟩ := sum_diff_inj (ha.symm.trans ha') (hb.symm.trans hb')
      rw [hd _ _ z J hJ, h₁ T x y z J hJ, h₂ T x y z J hJ, gs_scal, Over.w, _root_.mul_assoc]
    · exact ⟨d₁, fun T x y z J hJ => ⟨fun a b ha hb => absurd ⟨a, b, ha, hb⟩ h, fun _ => h₁ T x y z J hJ⟩⟩
  choose d hd using hd
  have h0 := GlobalTheory.WeightTwo.main V hV D A G U 2 2 d (fun e => by
    obtain ⟨s₀, H⟩ := hlev e
    refine ⟨s₀ ∪ Finset.image₂ (· + ·) s₀ s₀ ∪ Finset.image₂ (· - ·) s₀ s₀,
      fun s hs T x y xe ye hx hy hxy z J hJ => ?_⟩
    obtain ⟨H₁, H₂⟩ := H T x y xe ye hx hy hxy z J hJ
    have hs₀ : s₀ ⊆ s := (Finset.subset_union_left.trans Finset.subset_union_left).trans hs
    have R := reindex s₀ s (fun a ha b hb =>
        ⟨hs (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image₂_of_mem ha hb))),
          hs (Finset.mem_union_right _ (Finset.mem_image₂_of_mem ha hb))⟩)
      (fun a b => gs (𝟙 _) z ⊤ (scal T.hom r) * (kapV D a b z J x y).val *
        (sval (f₀ a) (lift (toUnit T) (x * y)).left z J * sval (f₀ b) (lift (toUnit T) (x * y⁻¹)).left z J))
      (fun α β => ∑ i, sval (f i α) (lift (toUnit T) x).left z J * sval (f' i β) (lift (toUnit T) y).left z J -
        sval (d (α, β)) (lift x y).left z J)
      (fun α β => (val ((U.gt e).t α) xe z J).val * (val ((U.gt e).t β) ye z J).val)
      (by
        rintro a b (h | h)
        · rw [(H₁ a h).1, zero_mul, mul_zero]
        · rw [(H₁ b h).2, mul_zero, mul_zero])
      (fun a b => by rw [(hd (a + b, a - b) T x y z J hJ).1 a b rfl rfl, sub_sub_cancel])
      (fun α β h => by rw [(hd (α, β) T x y z J hJ).2 h, sub_self])
    rw [← H₂ s hs₀] at R
    simp only [sub_mul, Finset.sum_sub_distrib] at R
    exact sub_eq_self.1 R)
  intro T ρ x y z J hJ
  obtain rfl : ρ = toUnit T := toUnit_unique _ _
  refine ⟨fun a b α β hα hβ => ?_, fun α β h => ?_⟩
  · exact sub_eq_zero.1 (((hd (α, β) T x y z J hJ).1 a b hα hβ).symm.trans (sval_zero_of _ (h0 _) _ z hJ))
  · exact ((hd (α, β) T x y z J hJ).2 h).symm.trans (sval_zero_of _ (h0 _) _ z hJ)
end GlobalTheory.AddCoeff
