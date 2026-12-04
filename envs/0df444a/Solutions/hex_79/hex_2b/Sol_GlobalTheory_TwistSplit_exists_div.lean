-- Prove2me | solution 1 for GlobalTheory.TwistSplit.exists_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:39:19.185694+00:00
-- url     : https://prove2.me/submissions/6555c3cd-0a92-405a-9c06-00e5d58ffa8f

import Mathlib
import Definitions.hex_b9.hex_40.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SectionsHaveFiniteDimension
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_45.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SectionsHaveFiniteDimensionInvarianceIsomorphism
import Definitions.hex_f9.hex_91.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqBasicOpen
import Definitions.hex_9f.hex_43.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_NonemptyEquivPiOfWeights
import Definitions.hex_1a.hex_00.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenTranslEqPairing
import Definitions.hex_5a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsIffCommIsOfAndLiftSubsingleton
import Definitions.hex_d5.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueDescendOfTorsionInvariant
import Definitions.hex_d7.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FinrankSectionsPullbackMulByNTwists
import Theorems.hex_5c.hex_32.Thm_GlobalTheory_TwistSplit_pv_compat
import Theorems.hex_00.hex_30.Thm_GlobalTheory_TwistSplit_pv_tr
import Theorems.hex_03.hex_2e.Thm_GlobalTheory_TwistSplit_pv_smul
import Theorems.hex_58.hex_df.Thm_GlobalTheory_TwistSplit_ext_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_1c.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_div
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZV
noncomputable section
open GlobalTheory GlobalTheory.TwistSplit
open GlobalTheory.MulSplit GlobalTheory.SecDim
variable {K : Type} [Field K] {Y : Scheme.{0}} {M N : LB Y} {q : Y ⟶ Y} {G : Type} {τ : G → (Y ⟶ Y)}
namespace GlobalTheory.TwistSplit
theorem _root_.solution (H : Descends q τ) (hτq : ∀ g, τ g ≫ q = q) (p : Y ⟶ Sp K) (u : ∀ l, Γ(Y, q ⁻¹ᵁ N.U l)ˣ)
    (hu : ∀ (y : Y) l l', q y ∈ N.U l → q y ∈ N.U l' → gm (𝟙 Y) y (q ⁻¹ᵁ N.U l) (u l) =
      gm (𝟙 Y ≫ q) y (N.U l ⊓ N.U l') (N.g l l') * gm (𝟙 Y) y (q ⁻¹ᵁ N.U l') (u l')) (χ : G → K)
    (hχ : ∀ g (y : Y) l, q y ∈ N.U l → (gm (𝟙 Y ≫ τ g) y (q ⁻¹ᵁ N.U l) (u l)).val =
      cst (𝟙 Y ≫ p) y (χ g) * (gm (𝟙 Y) y (q ⁻¹ᵁ N.U l) (u l)).val)
    (v : (M.pull q).Sec) (hv : ∀ g, tr (hτq g) v = constHom p (χ g) • v) :
    ∃ s : (LB.div M N).Sec, ∀ (y : Y) (i : M.ι) (l : N.ι), q y ∈ M.U i → q y ∈ N.U l →
      pv v (𝟙 Y) y i = qv s (𝟙 Y ≫ q) y i l * (gm (𝟙 Y) y (q ⁻¹ᵁ N.U l) (u l)).val := by
  have le : ∀ a : M.ι × N.ι, q ⁻¹ᵁ (M.U a.1 ⊓ N.U a.2) ≤ q ⁻¹ᵁ N.U a.2 := fun a y hy => hy.2
  have le' : ∀ a : M.ι × N.ι, q ⁻¹ᵁ (M.U a.1 ⊓ N.U a.2) ≤ (M.pull q).U fun _ => a.1 :=
    fun a y hy => mem_pull.2 hy.1
  obtain ⟨t, val⟩ : ∃ t : ∀ a : M.ι × N.ι, Γ(Y, q ⁻¹ᵁ (M.U a.1 ⊓ N.U a.2)), ∀ (r : Y ⟶ Y) (y : Y) (a : M.ι × N.ι),
      q (r y) ∈ M.U a.1 ⊓ N.U a.2 → gs r y _ (t a) = pv v r y a.1 * ((gm r y (q ⁻¹ᵁ N.U a.2) (u a.2))⁻¹).val :=
    ⟨fun a => resG Y (le' a) (v.f fun _ => a.1) * resG Y (le a) ((u a.2)⁻¹).val, fun r y a hy =>
      (gs_mul r y _ hy _ _).trans (congrArg₂ (· * ·) (gs_res r y _ hy _)
        ((gs_res r y _ hy _).trans ((gs_unit r y _ (le a hy) _).trans (congrArg Units.val (map_inv _ _)))))⟩
  have ex : ∀ a : M.ι × N.ι, ∃ b, (q.app (M.U a.1 ⊓ N.U a.2)).hom b = t a := fun a => H.2 _ _ fun g y hy => by
    have hy' : q ((𝟙 Y ≫ τ g) y) ∈ M.U a.1 ⊓ N.U a.2 :=
      (congrArg (fun t => t y ∈ M.U a.1 ⊓ N.U a.2) (hτq g)).mpr hy
    have e₁ := val (𝟙 Y ≫ τ g) y a hy'
    have e₂ := (pv_tr (hτq g) v (𝟙 Y) y hy.1).symm.trans ((congrArg (fun w => pv w (𝟙 Y) y a.1) (hv g)).trans
      (pv_smul p (χ g) v (𝟙 Y) y hy.1))
    have e₃ := hχ g y a.2 hy.2
    rw [← Category.id_comp (τ g), e₁, val (𝟙 Y) y a hy, Units.mul_inv_eq_iff_eq_mul, e₂, e₃]
    linear_combination (-(cst (𝟙 Y ≫ p) y (χ g) * pv v (𝟙 Y) y a.1)) *
      (gm (𝟙 Y) y (q ⁻¹ᵁ N.U a.2) (u a.2)).inv_mul
  choose b hb using ex
  have key : ∀ (y : Y) (a : M.ι × N.ι), q y ∈ M.U a.1 ⊓ N.U a.2 → gs (𝟙 Y ≫ q) y (M.U a.1 ⊓ N.U a.2) (b a) =
      pv v (𝟙 Y) y a.1 * ((gm (𝟙 Y) y (q ⁻¹ᵁ N.U a.2) (u a.2))⁻¹).val := fun y a hy =>
    (gs_pull (𝟙 Y) q y _ hy _).symm.trans ((congrArg (gs (𝟙 Y) y _) (hb a)).trans (val (𝟙 Y) y a hy))
  refine ⟨⟨b, fun a a' => ext_pull H.1 fun y hy => ?_⟩, fun y i l hi hl => ?_⟩
  · have hm : (𝟙 Y ≫ q) y ∈ M.U a.1 ⊓ N.U a.2 ⊓ (M.U a'.1 ⊓ N.U a'.2) := hy
    refine ((gs_res _ y _ hm _).trans (key y a hy.1)).trans (Eq.trans ?_ ((gs_mul _ y _ hm _ _).trans
      (congrArg₂ (· * ·) ((gs_unit _ y _ hm _).trans (congrArg Units.val (gm_div N M (𝟙 Y ≫ q) y a a' hm)))
        ((gs_res _ y _ hm _).trans (key y a' hy.2)))).symm)
    rw [pv_compat v (𝟙 Y) y hy.1.1 hy.2.1, hu y a.2 a'.2 hy.1.2 hy.2.2, mul_inv, Units.val_mul, Units.val_mul,
      _root_.mul_mul_mul_comm]
  · exact ((congrArg (· * _) (key y (i, l) ⟨hi, hl⟩)).trans (Units.inv_mul_cancel_right _ _)).symm
end GlobalTheory.TwistSplit
