-- Prove2me | solution 2 for GlobalTheory.TypeStep.fvec_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:07:19.648637+00:00
-- url     : https://prove2.me/submissions/4a4f0b47-1477-4624-91cd-ec13b2843a92

import Mathlib
import Definitions.hex_f6.hex_19.Def_Formalism_LocalToGlobal_Divisibility_QLocTied
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HostPins
import Definitions.hex_27.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsUnrM
import Definitions.hex_60.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsNrm
import Definitions.hex_b9.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAddHaarCompletionIntegralMatricesVolOne
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_39.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenIsCompactParahoricGLCompletionStatement
import Definitions.hex_c9.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockUpperTriangularGLMulDetInvStatement
import Definitions.hex_72.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ParahoricTypeRCMulInvMemStatement
import Definitions.hex_a2.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ParahoricCharacterMulOfTameStatement
import Definitions.hex_45.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTypeDimensionAndLocalIntegralsDegreeOne
import Theorems.hex_af.hex_b1.Thm_GlobalTheory_TypeStep_bDA_mul
import Theorems.hex_43.hex_05.Thm_GlobalTheory_TypeStep_levA_val
import Theorems.hex_ca.hex_ec.Thm_GlobalTheory_TypeStep_levD_val
import Theorems.hex_b4.hex_5b.Thm_GlobalTheory_TypeStep_lev_mul
import Theorems.hex_41.hex_83.Thm_GlobalTheory_TypeStep_chiP_mul
import Theorems.hex_e6.hex_76.Thm_GlobalTheory_TypeStep_fvec_eq
import Theorems.hex_3d.hex_91.Thm_GlobalTheory_TypeStep_fvec_out
import Theorems.hex_38.hex_cb.Thm_GlobalTheory_TypeStep_mul_mem_PJ_iff
import Theorems.hex_d0.hex_7a.Thm_P2M_GlobalTheory_TypeStep_mul_mem_PJ_iff__c59f2c61e96c
import Theorems.hex_a4.hex_00.Thm_GlobalTheory_TypeStep_unitCharExtendedByZero_det_eq_char_det
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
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
open MeasureTheory Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DoubleCosetMeasures Formalism.L2.Host Formalism.L2.DIV Formalism.L2.DIV.QLoc GlobalTheory.Mem.HD
noncomputable section
open GlobalTheory GlobalTheory.TypeStep
variable {F : Type} [Field F] {O : Subring F} {ϖ : F} {nrm : AbsoluteValue F ℝ} {δ : Fˣ →* ℂˣ} {r c : ℕ}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {ρ : GL (Fin r) F × GL (Fin c) F →* (V ≃ₗᵢ[ℂ] V)} {v₀ : V}
  (hgrp : ∀ k k' : GL (Fin (r + c)) F, k ∈ parJ O ϖ r c → k' ∈ parJ O ϖ r c →
      k * k' ∈ parJ O ϖ r c ∧ k⁻¹ ∈ parJ O ϖ r c)
  (hlam : ∀ k k' : GL (Fin (r + c)) F, k ∈ parJ O ϖ r c → k' ∈ parJ O ϖ r c →
      lamJ δ (k * k') = lamJ δ k * lamJ δ k')
  (hfix : ∀ q : GL (Fin (r + c)) F, q ∈ parJ O ϖ r c → bDA (q : Matrix (Fin (r + c)) (Fin (r + c)) F) = 0 →
      ρ (levA q, levD q) v₀ = v₀ ∧ chiP nrm δ q = lamJ δ q)
include hgrp hlam hfix
namespace GlobalTheory.TypeStep
theorem _root_.solution : fvec O ϖ nrm δ ρ v₀ ∈ typeSp O ϖ nrm δ r c ρ := by
  refine ⟨fun p m₁ m₂ hp h1 h2 g => ?_, fun k hk g => ?_⟩
  · have e1 : m₁ = levA p := Units.ext ((levA_val hp).trans h1).symm
    have e2 : m₂ = levD p := Units.ext ((levD_val hp).trans h2).symm
    have hs : (((nrm (m₁ : Matrix (Fin r) (Fin r) F).det ^ ((c : ℝ) / 2) *
          nrm (m₂ : Matrix (Fin c) (Fin c) F).det ^ (-(r : ℝ) / 2) : ℝ) : ℂ) *
        ((δ (Matrix.GeneralLinearGroup.det m₂) : ℂˣ) : ℂ)) = chiP nrm δ p := by
      rw [chiP, ← unitCharExtendedByZero_det_eq_char_det, h1, h2]
    rw [hs, e1, e2]
    by_cases hg : g ∈ PJset O ϖ r c
    · obtain ⟨p₀, hp₀, k₀, hk₀, rfl⟩ := hg
      rw [← mul_assoc, fvec_eq hgrp hlam hfix (bDA_mul hp hp₀) hk₀, fvec_eq hgrp hlam hfix hp₀ hk₀,
        chiP_mul nrm δ hp hp₀, lev_mul hp hp₀, map_mul, map_smul, smul_smul]
      rw [mul_assoc]
      rfl
    · rw [fvec_out hgrp hg, fvec_out hgrp (fun h => hg ((mul_mem_PJ_iff hgrp hp).1 h)), map_zero, smul_zero]
  · by_cases hg : g ∈ PJset O ϖ r c
    · obtain ⟨p₀, hp₀, k₀, hk₀, rfl⟩ := hg
      rw [mul_assoc, fvec_eq hgrp hlam hfix hp₀ (hgrp _ _ hk₀ hk).1, fvec_eq hgrp hlam hfix hp₀ hk₀, smul_smul,
        hlam _ _ hk₀ hk]
      congr 1
      ring
    · rw [fvec_out hgrp hg, fvec_out hgrp (fun h => hg ((mul_mem_PJ_iff' hgrp hk).1 h)), smul_zero]
end GlobalTheory.TypeStep
