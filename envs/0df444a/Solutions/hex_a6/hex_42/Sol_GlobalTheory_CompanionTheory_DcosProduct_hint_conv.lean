-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DcosProduct.hint_conv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:56:23.167137+00:00
-- url     : https://prove2.me/submissions/df38f11f-4ee2-4eb2-ae17-76d26b8c93e8

import Mathlib
import Definitions.hex_de.hex_f0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_MatchT
import Definitions.hex_ab.hex_22.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwahoriTraceOfBorelCasselman
import Definitions.hex_29.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriAndMaximalCompactCriteria
import Definitions.hex_a8.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VLtOneOfOrdLEqOne
import Definitions.hex_93.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DoubleCosetMultiplication
import Theorems.hex_50.hex_bf.Thm_GlobalTheory_CompanionTheory_DcosProduct_mem_dc_mul
import Theorems.hex_24.hex_c4.Thm_GlobalTheory_CompanionTheory_DcosProduct_inv_mul_mem_of_dc
import Theorems.hex_b9.hex_e0.Thm_GlobalTheory_CompanionTheory_DcosProduct_hint_coset
import Theorems.hex_ae.hex_6f.Thm_GlobalTheory_CompanionTheory_DcosProduct_hint_zero
import Theorems.hex_1c.hex_d0.Thm_Formalism_FourierDecayAlt_P_A6x6_inv_mem
import Theorems.hex_d2.hex_bc.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_inv_mem
import Theorems.hex_3b.hex_81.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul_mem
import Theorems.hex_40.hex_31.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul_mem
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_19.hex_32.Thm_PI_PolynomialProperness_GN_inv_mem
import Theorems.hex_98.hex_66.Thm_PI_PolynomialProperness_GN_mul_mem
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial
open GlobalTheory.BCT GlobalTheory.UnitaryBC PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.BcB.F.MT Formalism.UG
open PositivityTheory.Rg.BcN.F2 (mconv)
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DcosProduct
variable {G : Type} [Group G]
namespace GlobalTheory.CompanionTheory.DcosProduct
theorem _root_.solution {K I : Subgroup G} (hIK : I ≤ K) {t t' : G}
    (hf : ∀ g ∈ I, ∃ a ∈ I, ∃ b ∈ I, g = a * b ∧ t * a * t⁻¹ ∈ I ∧ t'⁻¹ * b * t' ∈ I)
    (hc : ∀ g ∈ I, (t * t')⁻¹ * g * (t * t') ∈ I → t⁻¹ * g * t ∈ I) (m : G) :
    hint K (fun z => (if z ∈ dc I t then (1 : ℂ) else 0) * (if z⁻¹ * m ∈ dc I t' then 1 else 0)) =
      ((I.relIndex K : ℕ) : ℂ)⁻¹ * (if m ∈ dc I (t * t') then 1 else 0) := by
  by_cases hm : m ∈ dc I (t * t')
  · rw [if_pos hm, mul_one]
    obtain ⟨i, hi, i', hi', rfl⟩ := hm
    refine hint_coset hIK (i * t) fun z => ?_
    by_cases hz : (i * t)⁻¹ * z ∈ I
    · have h1 : z ∈ dc I t := ⟨i, hi, _, hz, by group⟩
      have h2 : z⁻¹ * (i * (t * t') * i') ∈ dc I t' :=
        ⟨((i * t)⁻¹ * z)⁻¹, inv_mem hz, i', hi', by group⟩
      rw [if_pos h1, if_pos h2, if_pos hz, one_mul]
    · rw [if_neg hz]
      by_cases h1 : z ∈ dc I t
      · by_cases h2 : z⁻¹ * (i * (t * t') * i') ∈ dc I t'
        · exfalso
          apply hz
          have h1' : i⁻¹ * z ∈ dc I t := by
            obtain ⟨x, hx, y, hy, rfl⟩ := h1
            exact ⟨i⁻¹ * x, mul_mem (inv_mem hi) hx, y, hy, by group⟩
          have h2' : (i⁻¹ * z)⁻¹ * (t * t') ∈ dc I t' := by
            obtain ⟨x, hx, y, hy, e⟩ := h2
            refine ⟨x, hx, y * i'⁻¹, mul_mem hy (inv_mem hi'), ?_⟩
            have : (i⁻¹ * z)⁻¹ * (t * t') = z⁻¹ * (i * (t * t') * i') * i'⁻¹ := by group
            rw [this, e]; group
          have := inv_mul_mem_of_dc hf hc h1' h2'
          have e : (i * t)⁻¹ * z = t⁻¹ * (i⁻¹ * z) := by group
          rwa [e]
        · rw [if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]
  · rw [if_neg hm, mul_zero]
    refine hint_zero K fun z => ?_
    by_cases h1 : z ∈ dc I t
    · by_cases h2 : z⁻¹ * m ∈ dc I t'
      · exact absurd (mem_dc_mul hf h1 h2) hm
      · rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]
end GlobalTheory.CompanionTheory.DcosProduct
