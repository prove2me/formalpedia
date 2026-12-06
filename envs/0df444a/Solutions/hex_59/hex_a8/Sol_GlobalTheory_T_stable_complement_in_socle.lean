-- Prove2me | solution 1 for GlobalTheory.T.stable_complement_in_socle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:23:09.157945+00:00
-- url     : https://prove2.me/submissions/7da8b86a-e925-46fa-80d9-cb3cf4d0d247

import Mathlib
import Definitions.hex_03.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StableComplementInSocle
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_c8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeSocleOverOfSimple
import Definitions.hex_32.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StableComplementInSocleStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_65.hex_dd.Thm_GlobalTheory_ThKLocSS_exists_opStable_compl_of_socleOver_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (T : Set (Module.End ℂ V)) (N D P : Submodule ℂ V), N ≤ D → GlobalTheory.ThKLocSS.OpStable T N → GlobalTheory.ThKLocSS.socleOver T N D = D → N ≤ P → P ≤ D → GlobalTheory.ThKLocSS.OpStable T P → ∃ C : Submodule ℂ V, C ≤ D ∧ GlobalTheory.ThKLocSS.OpStable T C ∧ P ⊔ C = D ∧ P ⊓ C = N := by
  first | exact @GlobalTheory.ThKLocSS.exists_opStable_compl_of_socleOver_eq | exact GlobalTheory.ThKLocSS.exists_opStable_compl_of_socleOver_eq | (intros; apply GlobalTheory.ThKLocSS.exists_opStable_compl_of_socleOver_eq <;> assumption)
end _root_.GlobalTheory.T
