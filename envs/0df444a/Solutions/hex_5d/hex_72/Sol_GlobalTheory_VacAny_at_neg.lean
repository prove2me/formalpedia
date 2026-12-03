-- Prove2me | solution 1 for GlobalTheory.VacAny.at_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:01:27.902799+00:00
-- url     : https://prove2.me/submissions/ede21fc2-d6e4-4ec0-93c5-232748e754b9

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_0e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinPartIdemMulMemIff
import Definitions.hex_53.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtPlace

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
theorem _root_.solution {x : AF F} (hx : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.At ev x) : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.At ev (-x) := fun u hu => by
  rw [smul_neg, hx u hu, neg_zero]
end GlobalTheory.VacAny
