-- Prove2me | solution 1 for GlobalTheory.NormalUnique.exists_frame_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:21:45.229025+00:00
-- url     : https://prove2.me/submissions/7e77529e-8e2e-4549-8922-4687947622c7

import Mathlib
import Definitions.hex_21.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KaRuleK
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_2b.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_GenMain
import Definitions.hex_d5.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaLawSymplecticNormalForm
import Definitions.hex_5c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsEqCexpQuadraticOfEquivalentFactors
import Definitions.hex_7c.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CharEqOfThetaCharEqMul
import Definitions.hex_72.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLinearOfIsMonHom
import Definitions.hex_43.hex_97.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HolomorphicUniformizationTangentUnimodularRiemann
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_71.hex_24.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaFrameValueIndependentNormalForm
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_df.hex_85.Thm_GlobalTheory_PullHermitian_exists_chart
import Theorems.hex_f8.hex_db.Thm_GlobalTheory_top_le_preimage_iff_mem
import Theorems.hex_10.hex_f4.Thm_GlobalTheory_top_le_preimage_inf
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyPow GlobalTheory.KeyKa
open GlobalTheory GlobalTheory.NormalUnique
namespace GlobalTheory.NormalUnique
theorem _root_.solution {A : Over (Sp ℂ)} [GrpObj A] {L : LB A.left} (hL : L.IsLB) {g : ℕ} (u u' : HolUnif A L g)
    (φ : (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ)) (hφ : ∀ z, u.ex (φ z) = u'.ex z) :
    ∃ e : (Fin g → ℂ) → ℂ, Differentiable ℂ e ∧ (∀ z, e z ≠ 0) ∧
      (∀ rig, u.IsRig rig → u'.IsRig rig → e 0 = 1) ∧
      ∀ s θ θ', u.IsFn s θ → u'.IsFn s θ' → ∀ z, θ' z = e z * θ (φ z) := by
  have cover : ∀ z, ∃ j, ⊤ ≤ (u'.ex z).left ⁻¹ᵁ L.U j := fun z => by
    obtain ⟨j, hj⟩ := exists_chart hL ((u'.ex z).left (default : PrimeSpectrum ℂ))
    exact ⟨j, (top_le_preimage_iff_mem _ _).2 hj⟩
  choose J hJ using cover
  have tr : ∀ j z, ⊤ ≤ (u'.ex z).left ⁻¹ᵁ L.U j → ⊤ ≤ (u.ex (φ z)).left ⁻¹ᵁ L.U j :=
    fun j z h => by rw [hφ]; exact h
  have key : ∀ j z, ⊤ ≤ (u'.ex z).left ⁻¹ᵁ L.U j →
      u.fr j (φ z) = u.fr (J z) (φ z) / u'.fr (J z) z * u'.fr j z := fun j z h => by
    have h1 : ⊤ ≤ (u'.ex z).left ⁻¹ᵁ (L.U j ⊓ L.U (J z)) := (top_le_preimage_inf _ _ _).2 ⟨h, hJ z⟩
    have e1 := u'.fr_compat j (J z) z h1
    have e2 := u.fr_compat j (J z) (φ z) (by rw [hφ]; exact h1)
    rw [hφ] at e2
    have := u'.fr_ne _ _ (hJ z)
    rw [e1, e2]
    field_simp
  obtain ⟨ρ, hρ⟩ : ∃ ρ : (Fin g → ℂ) → ℂ, ∀ j z, ⊤ ≤ (u'.ex z).left ⁻¹ᵁ L.U j →
      u.fr j (φ z) = ρ z * u'.fr j z := ⟨_, key⟩
  refine ⟨ρ, fun z => ?_, fun z h => u.fr_ne _ _ (tr _ _ (hJ z)) (by rw [hρ _ _ (hJ z), h, zero_mul]),
    fun rig h h' => ?_, fun s θ θ' h h' z => ?_⟩
  · have hz := (u'.hol (L.U (J z)) 0).1.mem_nhds (hJ z)
    have dl : Differentiable ℂ φ := (LinearMap.toContinuousLinearMap φ).differentiable
    have d2 : DifferentiableOn ℂ (fun z' => u.fr (J z) (φ z')) {z' | ⊤ ≤ (u'.ex z').left ⁻¹ᵁ L.U (J z)} :=
      (u.fr_hol (J z)).comp dl.differentiableOn (fun z' h => tr _ _ h)
    have d3 := (d2.mul ((u'.fr_hol (J z)).inv (fun z' h => u'.fr_ne _ _ h))).congr (f₁ := ρ) (fun z' h => by
      have := u'.fr_ne _ _ h
      show ρ z' = u.fr (J z) (φ z') * (u'.fr (J z) z')⁻¹
      rw [hρ _ _ h]; field_simp)
    exact d3.differentiableAt hz
  · have h0 : (u'.ex 0).left = eSec A := by
      rw [(u'.ker 0).2 u'.Λ.zero_mem]
      change (toUnit _ ≫ η[A]).left = η[A].left
      rw [toUnit_unit, Category.id_comp]
    have hj : ⊤ ≤ (L.pull (eSec A)).U (fun _ => J 0) := fun y hy => by
      rw [mem_pull, ← h0]
      exact hJ 0 hy
    have e := hρ _ _ (hJ 0)
    rw [map_zero, (h _ hj).trans (h' _ hj).symm] at e
    exact (mul_eq_right₀ (u'.fr_ne _ _ (hJ 0))).1 e.symm
  · have e1 := h (J z) (φ z) (tr _ _ (hJ z))
    rw [hφ, h' (J z) z (hJ z), hρ _ _ (hJ z)] at e1
    apply mul_right_cancel₀ (u'.fr_ne _ _ (hJ z))
    rw [e1]
    ring
end GlobalTheory.NormalUnique
