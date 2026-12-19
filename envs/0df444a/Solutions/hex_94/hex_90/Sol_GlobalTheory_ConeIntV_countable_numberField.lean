-- Prove2me | solution 1 for GlobalTheory.ConeIntV.countable_numberField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T23:11:19.373665+00:00
-- url     : https://prove2.me/submissions/fafee79d-38f0-4491-9ca5-be2c73e59b78

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c4.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondConfigurationTripleCompatibleStatement
import Definitions.hex_54.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondConfigurationUnramifiedIdentityStatement
import Definitions.hex_81.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondConfigurationArchimedeanIdentityStatement
import Definitions.hex_55.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBTripleIntegral
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ConeIntV
namespace GlobalTheory.ConeIntV
theorem _root_.solution (E : Type) [Field E] [NumberField E] : Countable E :=
  (Module.finBasis ℚ E).equivFun.injective.countable
end GlobalTheory.ConeIntV
