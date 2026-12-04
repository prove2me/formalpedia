-- Prove2me | solution 1 for GlobalTheory.Mem.BaseEx.emb_cm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:22:06.705822+00:00
-- url     : https://prove2.me/submissions/cbf0a4f1-7c14-472f-9e2e-5424fe1f09c7

import Mathlib
import Definitions.hex_9e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RootOfUnityEightQMemCoeffGaloisSubfield
import Definitions.hex_12.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGaloisSubfieldConjStable
import Definitions.hex_7c.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFinsetTypeNormPrincipal
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_4d.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsBaseTwoWords
import Definitions.hex_27.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsTotallyComplexOfI
import Theorems.hex_38.hex_1c.Thm_GlobalTheory_Mem_BaseEx_conjugate_emb
import Theorems.hex_6b.hex_a1.Thm_GlobalTheory_Mem_BaseEx_ex_emb_iff
import Theorems.hex_e8.hex_8a.Thm_Formalism_BasicNotions_factEmb
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_7c.hex_da.Thm_Formalism_L2_Geo_mem_Psi_iff_mul_cc_notMem
import Theorems.hex_0a.hex_40.Thm_GlobalTheory_Mem_BaseField_conjugate_emb
import Theorems.hex_20.hex_37.Thm_GlobalTheory_Mem_BaseField_ex_emb_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain GlobalTheory.Mem
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.BaseEx
variable {R : Ranks} (H : Host R)
namespace GlobalTheory.Mem.BaseEx
theorem _root_.solution (σ : H.E →+* ℂ) :
    (∃ t : Tau R, H.emb t = σ) ↔ ¬ ∃ t : Tau R, H.emb t = ComplexEmbedding.conjugate σ := by
  obtain ⟨g, rfl⟩ := (factEmb R H).1.2 σ
  rw [conjugate_emb, ex_emb_iff, ex_emb_iff]
  exact Formalism.L2.Geo.mem_Psi_iff_mul_cc_notMem g
end GlobalTheory.Mem.BaseEx
