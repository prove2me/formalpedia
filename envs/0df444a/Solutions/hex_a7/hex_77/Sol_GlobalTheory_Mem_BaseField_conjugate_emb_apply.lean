-- Prove2me | solution 1 for GlobalTheory.Mem.BaseField.conjugate_emb_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:50:18.952383+00:00
-- url     : https://prove2.me/submissions/23ca246a-bed6-495f-9f44-2a26e18030c8

import Mathlib
import Definitions.hex_9e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RootOfUnityEightQMemCoeffGaloisSubfield
import Definitions.hex_12.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGaloisSubfieldConjStable
import Definitions.hex_7c.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFinsetTypeNormPrincipal
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_b1.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AuxiliaryFrameNormalizedSpaces
import Definitions.hex_74.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FoundationsPrimeFact
import Definitions.hex_4d.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsBaseTwoWords
import Theorems.hex_0a.hex_40.Thm_GlobalTheory_Mem_BaseField_conjugate_emb
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_e1.hex_9f.Thm_Formalism_L2_Geo_emb_mul_cc_comp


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
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.BaseField
variable {R : Ranks} (H : Host R)
namespace GlobalTheory.Mem.BaseField
theorem _root_.solution (g : R.GG) (x : H.E) :
    ComplexEmbedding.conjugate (H.emb g) x = H.emb g (H.conj x) := by
  rw [conjugate_emb, Formalism.L2.Geo.emb_mul_cc_comp]; rfl
end GlobalTheory.Mem.BaseField
