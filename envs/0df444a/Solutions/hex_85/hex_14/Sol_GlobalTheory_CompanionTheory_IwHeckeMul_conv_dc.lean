-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IwHeckeMul.conv_dc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:47:26.375568+00:00
-- url     : https://prove2.me/submissions/387e1cdd-3c1c-4e6b-b069-9ca1e31b2d51

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_93.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DoubleCosetMultiplication
import Definitions.hex_bb.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactSupportDcos
import Definitions.hex_6d.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeAlgebraStructure
import Definitions.hex_35.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriHeckeSumAdditive
import Theorems.hex_69.hex_3d.Thm_GlobalTheory_CompanionTheory_IwHeckeMul_fibre_coset
import Theorems.hex_b3.hex_d1.Thm_Formalism_DoubleCosetMeasures_P_GeneralLinearIntegersOpenCompact_conj_entry
import Theorems.hex_1c.hex_d0.Thm_Formalism_FourierDecayAlt_P_A6x6_inv_mem
import Theorems.hex_d2.hex_bc.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_inv_mem
import Theorems.hex_2b.hex_65.Thm_Formalism_FourierDecayAlt_P_CapelliWordSumExpansion_conj_entry
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_f3.hex_f9.Thm_Formalism_FourierDecayAlt_P_Ux11_Norming_eq
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_99.hex_cc.Thm_GlobalTheory_BorelUMod_conj_entry
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_16.hex_9a.Thm_GlobalTheory_CompanionTheory_DcosProduct_conj_entry
import Theorems.hex_24.hex_c4.Thm_GlobalTheory_CompanionTheory_DcosProduct_inv_mul_mem_of_dc
import Theorems.hex_50.hex_bf.Thm_GlobalTheory_CompanionTheory_DcosProduct_mem_dc_mul
import Theorems.hex_6f.hex_27.Thm_GlobalTheory_CompanionTheory_DcosProduct_tdiag_add
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_19.hex_32.Thm_PI_PolynomialProperness_GN_inv_mem
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open GlobalTheory.CompanionTheory.DcosProduct (dc mem_dc_mul inv_mul_mem_of_dc tdiag_add conj_entry)
open PositivityTheory.Rg.BcN.F2 (hconv hk IsHk)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwHeckeMul
variable {G : Type} [Group G]
namespace GlobalTheory.CompanionTheory.IwHeckeMul
theorem _root_.solution {I : Subgroup G} {t t' : G}
    (hf : ∀ g ∈ I, ∃ a ∈ I, ∃ b ∈ I, g = a * b ∧ t * a * t⁻¹ ∈ I ∧ t'⁻¹ * b * t' ∈ I)
    (hc : ∀ g ∈ I, (t * t')⁻¹ * g * (t * t') ∈ I → t⁻¹ * g * t ∈ I)
    {e e' e'' : G → ℂ} (he : ∀ y, (y ∈ dc I t → e y = 1) ∧ (y ∉ dc I t → e y = 0))
    (he' : ∀ y, (y ∈ dc I t' → e' y = 1) ∧ (y ∉ dc I t' → e' y = 0))
    (he'' : ∀ y, (y ∈ dc I (t * t') → e'' y = 1) ∧ (y ∉ dc I (t * t') → e'' y = 0)) (m : G) :
    ∑ᶠ q : G ⧸ I, e q.out * e' (q.out⁻¹ * m) = e'' m := by
  by_cases hm : m ∈ dc I (t * t')
  · rw [(he'' m).1 hm]
    obtain ⟨i, hi, i', hi', rfl⟩ := hm
    rw [finsum_eq_single _ (((i * t : G)) : G ⧸ I)]
    · have hz : (i * t)⁻¹ * (((i * t : G)) : G ⧸ I).out ∈ I :=
        QuotientGroup.eq.1 (QuotientGroup.out_eq' _).symm
      obtain ⟨z, hzd⟩ : ∃ z, z = (((i * t : G)) : G ⧸ I).out := ⟨_, rfl⟩
      rw [← hzd] at hz ⊢
      have h1 : z ∈ dc I t := ⟨i, hi, _, hz, by group⟩
      have h2 : z⁻¹ * (i * (t * t') * i') ∈ dc I t' :=
        ⟨((i * t)⁻¹ * z)⁻¹, inv_mem hz, i', hi', by group⟩
      rw [(he _).1 h1, (he' _).1 h2, one_mul]
    · intro q hq
      by_cases h1 : q.out ∈ dc I t
      · by_cases h2 : q.out⁻¹ * (i * (t * t') * i') ∈ dc I t'
        · exfalso
          apply hq
          rw [← QuotientGroup.out_eq' q]
          exact (QuotientGroup.eq.2 (fibre_coset hf hc hi hi' h1 h2)).symm
        · rw [(he' _).2 h2, mul_zero]
      · rw [(he _).2 h1, zero_mul]
  · rw [(he'' m).2 hm]
    refine finsum_eq_zero_of_forall_eq_zero fun q => ?_
    by_cases h1 : q.out ∈ dc I t
    · by_cases h2 : q.out⁻¹ * m ∈ dc I t'
      · exact absurd (mem_dc_mul hf h1 h2) hm
      · rw [(he' _).2 h2, mul_zero]
    · rw [(he _).2 h1, zero_mul]
end GlobalTheory.CompanionTheory.IwHeckeMul
