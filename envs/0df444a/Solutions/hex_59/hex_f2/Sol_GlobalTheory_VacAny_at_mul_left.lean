-- Prove2me | solution 1 for GlobalTheory.VacAny.at_mul_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T09:06:45.313744+00:00
-- url     : https://prove2.me/submissions/074e8fc4-24fa-4f43-8b8f-3061095e70b1

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_0e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinPartIdemMulMemIff
import Definitions.hex_53.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtPlace
import Theorems.hex_95.hex_0a.Thm_GlobalTheory_VacAny_at_mul_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory GlobalTheory.VacAny
variable {F : Type} [Field F] [NumberField F]
variable {v : HeightOneSpectrum (𝓞 F)}
local notation "ev" => GlobalTheory.AdelicU.evFin F v
namespace GlobalTheory.VacAny
theorem _root_.solution (x : AF F) {y : AF F} (hy : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.At ev y) :
    GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.At ev (x * y) := by
  rw [mul_comm]; exact at_mul_right hy x
end GlobalTheory.VacAny
