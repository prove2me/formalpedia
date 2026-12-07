-- Prove2me | solution 1 for GlobalTheory.T.soDecay_of_prints_of_soDecayUnif
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:24:19.6021+00:00
-- url     : https://prove2.me/submissions/206c8881-cb66-4b47-b70a-4dcf6a18b8dc

import Mathlib
import Definitions.hex_9c.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SoDecayOfUnif
import Definitions.hex_17.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorusUOne
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_dd.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SoDecayOfUnifStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_c8.hex_fa.Thm_GlobalTheory_ThKSoSpan_soDecay_of_unif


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThKSoDecay
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.FunPr.Hypotheses₂ → GlobalTheory.ThKSoDecay.SoDecayUnif → GlobalTheory.ThK.SoDecay := by
  first | exact @GlobalTheory.ThKSoSpan.soDecay_of_unif | exact GlobalTheory.ThKSoSpan.soDecay_of_unif | (intros; apply GlobalTheory.ThKSoSpan.soDecay_of_unif <;> assumption)
end _root_.GlobalTheory.T
