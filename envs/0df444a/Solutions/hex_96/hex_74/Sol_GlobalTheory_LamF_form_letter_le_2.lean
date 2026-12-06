-- Prove2me | solution 2 for GlobalTheory.LamF.form_letter_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T22:28:00.747184+00:00
-- url     : https://prove2.me/submissions/9c3a67c5-06f7-4b86-8001-b0093c51fcc2

import Mathlib
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_LamLetters
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_22.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsFibreOfIffIsPolFibre
import Definitions.hex_fe.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_GramStdBasisPosDefAndHq
import Definitions.hex_b3.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_TopLieVectorNormSqEqGramDetStatement
import Definitions.hex_63.hex_27.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HermitianLengthImageEigenBasisVectorLeStatement
import Definitions.hex_42.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LamEqOfWeilIsAllPoints
import Definitions.hex_e8.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_VecLineNormSqEqForm
import Definitions.hex_1c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LinearIndependentOfIsLieBasis
import Definitions.hex_b6.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_FormLetterLe
import Theorems.hex_5e.hex_4c.Thm_GlobalTheory_CM_LieMetric_exists_unique_isHerm
import Theorems.hex_04.hex_68.Thm_GlobalTheory_CM_LieMetric_vecLine_norm_sq_eq_form
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_6b.hex_59.Thm_GlobalTheory_LamF_isFibreOf_iff_isPolFibre
import Theorems.hex_57.hex_41.Thm_GlobalTheory_LamF_lamEq_of_weilIs_all_points
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_b2.hex_78.Thm_GlobalTheory_T_hermitianLength_image_eigenBasisVector_le
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.LamCM
open scoped CategoryTheory.Obj ComplexOrder
open GlobalTheory GlobalTheory.CM GlobalTheory.LamF
open GlobalTheory GlobalTheory.LamF
namespace GlobalTheory.LamF
theorem _root_.solution (hU : ThetaUnifAV) (hL : Out.Laws) {E : Type} [Field E] [NumberField E] [IsCMField E]
    [StarRing (𝓞 E)] {K : Type} [Field K] [NumberField K] {S : Set (E →+* ℂ)}
    (A B : Out.PolAV (Sp (𝓞 K))) (oa : A.OAct (𝓞 E)) (x : KeyIn K) (φ : x.P.A.left ⟶ A.A.left)
    (τ : Fin x.P.g ≃ S) (lab : (E →+* ℂ) → (E →+* K)) (hx : IsFibreOf A x (gmap K) φ)
    (hT : IsLieType A oa x φ τ lab) (F' : GenFib B) (h' : HermFam K (Fin F'.P₀.g → K)) (H' : F'.IsHerm h')
    (f : A.A ⟶ B.A) (hf : IsMonHom f) (a : 𝓞 E)
    (hW : ∀ (Tb : Over (Sp (𝓞 K))) (k : ℕ) (x y : Tb ⟶ A.A) (c : Γ(Tb.left, ⊤)ˣ), 0 < k →
      pnsmulPt k x = toUnit Tb ≫ η[A.A] → pnsmulPt k y = toUnit Tb ≫ η[A.A] →
      (Out.WeilIs B.A B.L k (x ≫ f) (y ≫ f) c ↔ Out.WeilIs A.A A.L k (x ≫ oa.act a) y c))
    (La : ℝ) (hb : ∀ τ : E →+* ℂ, ‖τ (a : E)‖ ≤ La ^ 2) (i : Fin x.P.g) (ℓ : MLine K) (hℓ : IsVecLine A x φ i ℓ)
    (U : Fin F'.P₀.g → K) (w' : epsR K ⟶ F'.P₀.A) (hw : IsLieComb U F'.v w')
    (e : w'.left ≫ F'.φ = (x.v i).left ≫ φ ≫ f.left) (s : K →+* ℂ) :
    (h'.form s U U).re ≤ (La * ℓ.n s) ^ 2 := by
  have hp : IsPolFibre (algebraMap (𝓞 K) K) A x.P φ :=
    (isFibreOf_iff_isPolFibre (𝓞 K) K (algebraMap (𝓞 K) K) A x φ).1 hx
  obtain ⟨h, H⟩ := (GlobalTheory.CM.LieMetric.exists_unique_isHerm hU hL K A (GenFib.mk x.P φ hp x.v x.basis)).1
  have hg : IsMonHom (oa.act a) := oa.hom a
  obtain ⟨w, hw1, hw2⟩ := hT a i
  have h1 := GlobalTheory.T.hermitianLength_image_eigenBasisVector_le hU hL K A B (GenFib.mk x.P φ hp x.v x.basis) F' h h' f (oa.act a) H H' hf hg
    (lamEq_of_weilIs_all_points hL K A B f (oa.act a) hf hg hW) i _ w U w' hw1 hw2 hw e s
  have h2 := GlobalTheory.CM.LieMetric.vecLine_norm_sq_eq_form hU hL K A x φ hp h H i ℓ hℓ s
  refine h1.trans ?_
  rw [mul_pow]
  refine le_trans (le_of_eq (congrArg _ h2.symm)) ?_
  exact mul_le_mul_of_nonneg_right (hb (s.comp (lab (τ i)))) (sq_nonneg _)
end GlobalTheory.LamF
