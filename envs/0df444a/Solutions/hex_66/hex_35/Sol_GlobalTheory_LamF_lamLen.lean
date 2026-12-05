-- Prove2me | solution 1 for GlobalTheory.LamF.lamLen
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:45:26.294497+00:00
-- url     : https://prove2.me/submissions/3097df5f-d67b-43a7-8f05-1dd54e251582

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
import Theorems.hex_96.hex_74.Thm_GlobalTheory_LamF_form_letter_le
import Theorems.hex_22.hex_fe.Thm_GlobalTheory_LamF_gram_stdBasis_posDef_and_hq
import Theorems.hex_6b.hex_59.Thm_GlobalTheory_LamF_isFibreOf_iff_isPolFibre
import Theorems.hex_ba.hex_00.Thm_GlobalTheory_T_topLieVector_norm_sq_eq_gramDet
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
theorem solution : ThetaUnifAV → Out.Laws → LamLenSt := by
  intro hU hL E _ _ _ _ H l c _ nΨ n' f o La hG L hLg σ
  obtain ⟨-, -, -, hB, hΨ, hA', -, -, -, tΨ, t', -, -, hI, hP, hb, vΨ, v', -, hgood, -, harch, -⟩ := hG
  have hp : IsPolFibre (algebraMap (𝓞 o.K₁) o.K₁) o.B o.xB.P o.φB :=
    (isFibreOf_iff_isPolFibre (𝓞 o.K₁) o.K₁ (algebraMap (𝓞 o.K₁) o.K₁) o.B o.xB o.φB).1 hB
  obtain ⟨h, Hh⟩ := (GlobalTheory.CM.LieMetric.exists_unique_isHerm hU hL o.K₁ o.B
    (GenFib.mk o.xB.P o.φB hp o.xB.v o.xB.basis)).1
  obtain ⟨g1, g2⟩ := gram_stdBasis_posDef_and_hq o.K₁ o.xB.P.g h σ
  refine ⟨_, g1, ?_, fun k => ?_⟩
  · have := GlobalTheory.T.topLieVector_norm_sq_eq_gramDet hU hL o.K₁ o.B o.xB o.φB hp h Hh o.Tl o.LamL σ (harch σ)
    exact ((congrArg Real.sqrt this).symm.trans (Real.sqrt_sq (hgood.2 σ).le)).symm
  · rw [g2]
    obtain ⟨w, hw1, hw2⟩ := hLg.2.2.1 k
    have h4 := hLg.2.2.2 k
    unfold LamLetters.IsLetter at hw1
    cases hs : L.src k with
    | inl q =>
      rw [hs] at hw1 h4
      simp only at hw1 h4
      rw [h4]
      exact form_letter_le hU hL o.AΨ o.B o.oaΨ o.xΨ o.φΨg (S := psiSet H) o.τΨ _ hΨ tΨ
        (GenFib.mk o.xB.P o.φB hp o.xB.v o.xB.basis) h Hh (o.φΨ q.1) (hI.1 _) (o.hΨ q.1) (hP.2.2.1 q.1) La
        (hb.1 q.1) q.2 _ (vΨ q.2) _ w hw2 hw1 σ
    | inr q =>
      rw [hs] at hw1 h4
      simp only at hw1 h4
      rw [h4]
      exact form_letter_le hU hL o.A' o.B o.oa' o.x' o.φ'g (S := (psiSet H)ᶜ) o.τ' _ hA' t'
        (GenFib.mk o.xB.P o.φB hp o.xB.v o.xB.basis) h Hh (o.φ' q.1) (hI.2.1 _) (o.h' q.1) (hP.2.2.2 q.1) La
        (hb.2 q.1) q.2 _ (v' q.2) _ w hw2 hw1 σ
