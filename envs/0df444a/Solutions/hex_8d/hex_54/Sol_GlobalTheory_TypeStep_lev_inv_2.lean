-- Prove2me | solution 2 for GlobalTheory.TypeStep.lev_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:00:17.179102+00:00
-- url     : https://prove2.me/submissions/330de8f7-5260-43e6-9c9a-ab4f99b3a2d5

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
import Theorems.hex_3c.hex_42.Thm_GlobalTheory_TypeStep_bDA_inv
import Theorems.hex_43.hex_22.Thm_GlobalTheory_TypeStep_bDA_one
import Theorems.hex_43.hex_05.Thm_GlobalTheory_TypeStep_levA_val
import Theorems.hex_ca.hex_ec.Thm_GlobalTheory_TypeStep_levD_val
import Theorems.hex_b4.hex_5b.Thm_GlobalTheory_TypeStep_lev_mul
import Theorems.hex_3e.hex_f5.Thm_GlobalTheory_TypeStep_bAA_one
import Theorems.hex_bd.hex_e6.Thm_GlobalTheory_TypeStep_bDD_one
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
namespace GlobalTheory.TypeStep
theorem _root_.solution {F : Type} [Field F] {r c : ℕ} {q : GL (Fin (r + c)) F}
    (hq : bDA (q : Matrix (Fin (r + c)) (Fin (r + c)) F) = 0) :
    (levA q)⁻¹ = levA q⁻¹ ∧ (levD q)⁻¹ = levD q⁻¹ := by
  have h := lev_mul hq (bDA_inv hq)
  have hA : levA (q * q⁻¹) = 1 := Units.ext (by rw [mul_inv_cancel, levA_val bDA_one, bAA_one]; rfl)
  have hD : levD (q * q⁻¹) = 1 := Units.ext (by rw [mul_inv_cancel, levD_val bDA_one, bDD_one]; rfl)
  rw [hA, hD] at h
  exact ⟨(eq_inv_of_mul_eq_one_right (congrArg Prod.fst h).symm).symm,
    (eq_inv_of_mul_eq_one_right (congrArg Prod.snd h).symm).symm⟩
end GlobalTheory.TypeStep
