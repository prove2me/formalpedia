-- Prove2me | solution 2 for GlobalTheory.T.adelicSchwartzSpace_translate_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T20:44:09.358286+00:00
-- url     : https://prove2.me/submissions/953fb7b0-413a-40e0-9305-ec8e00f865e2

import Mathlib
import Definitions.hex_19.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzSpaceTranslateMem
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_30.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzSpaceTranslateMemStatement
import Theorems.hex_6a.hex_31.Thm_GlobalTheory_DoubleCosetIndicatorSum_main
import Theorems.hex_cf.hex_f9.Thm_GlobalTheory_LocalNormBound_main
import Theorems.hex_5f.hex_fd.Thm_GlobalTheory_MiscellaneousLemmas_main
import Theorems.hex_57.hex_17.Thm_GlobalTheory_NatMulMemUnitaryExistence_main
import Theorems.hex_c4.hex_19.Thm_GlobalTheory_SchwartzTranslate_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Matrix TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (κ : Type) [Fintype κ] (a : κ → AF F), ∀ φ ∈ schA F κ, (fun x => φ (x + a)) ∈ schA F κ := by
  first | exact @GlobalTheory.SchwartzTranslate.main | exact GlobalTheory.SchwartzTranslate.main | (intros; apply GlobalTheory.SchwartzTranslate.main <;> assumption)
end _root_.GlobalTheory.T
