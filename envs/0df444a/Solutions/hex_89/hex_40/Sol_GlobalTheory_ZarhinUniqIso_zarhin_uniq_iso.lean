-- Prove2me | solution 1 for GlobalTheory.ZarhinUniqIso.zarhin_uniq_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T04:16:14.805158+00:00
-- url     : https://prove2.me/submissions/35251d5e-36d3-4faa-a33f-d37e41932a89

import Mathlib
import Definitions.hex_d0.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsQProjOverCompImmersion
import Definitions.hex_81.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormMulTransposeMulFormInvMem
import Definitions.hex_a5.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolUnitNeZero
import Definitions.hex_f5.hex_85.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsMonHomFactorOfFlatSurjective
import Definitions.hex_71.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFiniteAndFlatTorsion
import Definitions.hex_4b.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeMulNFiniteFlatSurjective
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PowObjGeometricallyConnected
import Definitions.hex_24.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZarhinTrickActionsIsomorphic
import Theorems.hex_80.hex_69.Thm_GlobalTheory_ZarhinUniqIso_mulA_flat_surjective_qc
import Theorems.hex_e4.hex_31.Thm_GlobalTheory_ZarhinUniqIso_isMonHom_dMap
import Theorems.hex_e3.hex_00.Thm_GlobalTheory_ZarhinUniqIso_dMap_kill
import Theorems.hex_4b.hex_b7.Thm_GlobalTheory_ZarhinUniqIso_lin_of_dMap
import Theorems.hex_da.hex_fa.Thm_GlobalTheory_ZarhinUniqIso_inc_of_dMap
import Theorems.hex_50.hex_e9.Thm_GlobalTheory_ZarhinUniqIso_inv_of_dMap
import Theorems.hex_43.hex_16.Thm_GlobalTheory_AbLaw_MulN_isMonHom_mulA
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_30.hex_34.Thm_GlobalTheory_ZH_AbelianPart_ab
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_exists_monHom_factor_of_flat_surjective
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.SiegelTor GlobalTheory.EndLoc
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.SerreTate
open scoped CategoryTheory.Obj CategoryTheory.MonObj
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.ZarhinUniqIso
open GlobalTheory.ZarhinFam
namespace GlobalTheory.ZarhinUniqIso
theorem _root_.solution : ∀ (h M d : ℕ), 0 < d → ∀ (S : Scheme.{0}) (t : S ⟶ Sp (cycAway M)) (c : SiegPre h M (zetaAway M) t) (z₁ z₂ : SiegPre (8 * h) M (zetaAway M) t) (act₁ : GlobalTheory.ZarhinFam.ord d → (z₁.A ⟶ z₁.A)) (act₂ : GlobalTheory.ZarhinFam.ord d → (z₂.A ⟶ z₂.A)) (inc₁ : c.A ⟶ z₁.A) (pr₁ : z₁.A ⟶ c.A) (inc₂ : c.A ⟶ z₂.A) (pr₂ : z₂.A ⟶ c.A), IsUnit ((d : ℕ) : Γ(S, ⊤)) → IsRAct z₁.A act₁ → IsRAct z₂.A act₂ → IsMonHom inc₁ → IsMonHom pr₁ → inc₁ ≫ pr₁ = 𝟙 c.A → pr₁ ≫ inc₁ = act₁ (GlobalTheory.ZarhinFam.idem d) → IsMonHom inc₂ → IsMonHom pr₂ → inc₂ ≫ pr₂ = 𝟙 c.A → pr₂ ≫ inc₂ = act₂ (GlobalTheory.ZarhinFam.idem d) → (∀ (T : Over S) (x : T ⟶ c.A), x ≫ inc₁ ≫ act₁ (GlobalTheory.ZarhinFam.polUnit d) = 1 ↔ x ≫ inc₂ ≫ act₂ (GlobalTheory.ZarhinFam.polUnit d) = 1) → ∃ e : z₁.A ≅ z₂.A, IsMonHom e.hom ∧ inc₁ ≫ e.hom = inc₂ ∧ ∀ o, act₁ o ≫ e.hom = e.hom ≫ act₂ o := by
  intro h M d hd S t c z₁ z₂ act₁ act₂ inc₁ pr₁ inc₂ pr₂ _hu h₁ h₂ hinc₁ hpr₁ hip₁ hpi₁ hinc₂ hpr₂ hip₂ hpi₂ hker
  have hd1 : 1 ≤ d := hd
  obtain ⟨fZ₁, sZ₁, qZ₁⟩ := mulA_flat_surjective_qc z₁.A z₁.ab d hd1
  obtain ⟨fZ₂, sZ₂, qZ₂⟩ := mulA_flat_surjective_qc z₂.A z₂.ab d hd1
  obtain ⟨fA, sA, qA⟩ := mulA_flat_surjective_qc c.A c.ab d hd1
  have m₁ : IsMonHom ((𝟙 z₁.A) ^ d) := GlobalTheory.AbLaw.MulN.isMonHom_mulA z₁.A d
  have m₂ : IsMonHom ((𝟙 z₂.A) ^ d) := GlobalTheory.AbLaw.MulN.isMonHom_mulA z₂.A d
  have mA : IsMonHom ((𝟙 c.A) ^ d) := GlobalTheory.AbLaw.MulN.isMonHom_mulA c.A d
  obtain ⟨⟨e₁₂, he₁₂, hf₁₂⟩, epi₁⟩ := GlobalTheory.exists_monHom_factor_of_flat_surjective S z₁.A z₁.A z₂.A
    ((𝟙 z₁.A) ^ d) (dMap d act₁ act₂ pr₁ inc₂) m₁ (isMonHom_dMap h₁ h₂ pr₁ inc₂) fZ₁ sZ₁ qZ₁
    (dMap_kill h₁ h₂ pr₁ inc₁ inc₂ hpi₁ (fun T x => (hker T x).1))
  obtain ⟨⟨e₂₁, he₂₁, hf₂₁⟩, epi₂⟩ := GlobalTheory.exists_monHom_factor_of_flat_surjective S z₂.A z₂.A z₁.A
    ((𝟙 z₂.A) ^ d) (dMap d act₂ act₁ pr₂ inc₁) m₂ (isMonHom_dMap h₂ h₁ pr₂ inc₁) fZ₂ sZ₂ qZ₂
    (dMap_kill h₂ h₁ pr₂ inc₂ inc₁ hpi₂ (fun T x => (hker T x).2))
  have epiA := (GlobalTheory.exists_monHom_factor_of_flat_surjective S c.A c.A c.A ((𝟙 c.A) ^ d) ((𝟙 c.A) ^ d) mA mA
    fA sA qA (fun _ _ hx => hx)).2
  have lin₁₂ := lin_of_dMap h₁ h₂ pr₁ inc₂ e₁₂ hf₁₂
  have lin₂₁ := lin_of_dMap h₂ h₁ pr₂ inc₁ e₂₁ hf₂₁
  have inc₁₂ := inc_of_dMap h₁ h₂ pr₁ inc₁ pr₂ inc₂ hip₁ hpi₁ hip₂ hpi₂ e₁₂ hf₁₂
  have inc₂₁ := inc_of_dMap h₂ h₁ pr₂ inc₂ pr₁ inc₁ hip₂ hpi₂ hip₁ hpi₁ e₂₁ hf₂₁
  refine ⟨⟨e₁₂, e₂₁, ?_, ?_⟩, he₁₂, inc₁₂, lin₁₂⟩
  · exact inv_of_dMap h₁ pr₁ inc₁ inc₂ hpi₁ e₁₂ e₂₁ hf₁₂ lin₂₁ inc₂₁
  · exact inv_of_dMap h₂ pr₂ inc₂ inc₁ hpi₂ e₂₁ e₁₂ hf₂₁ lin₁₂ inc₁₂
end GlobalTheory.ZarhinUniqIso
