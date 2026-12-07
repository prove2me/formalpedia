-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SphTheta.SplitRW.intInd_eq_indicator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:10:43.287337+00:00
-- url     : https://prove2.me/submissions/e41e4e49-d00b-44a7-93e4-fc20c7c0fe58

import Mathlib
import Definitions.hex_df.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntInd
import Definitions.hex_47.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultHaarConstToRealNeZero
import Definitions.hex_80.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableIntIndMul
import Theorems.hex_28.hex_a6.Thm_GlobalTheory_CompanionTheory_SphTheta_SplitRW_intInd_of_mem
import Theorems.hex_f9.hex_c2.Thm_GlobalTheory_CompanionTheory_SphTheta_SplitRW_intInd_of_notMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 GlobalTheory.CompanionTheory.SphTheta
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SphTheta GlobalTheory.CompanionTheory.SphTheta.SplitRW
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.SphTheta.SplitRW
theorem _root_.solution (x : F) :
    intInd x = (valBall F 0 : Set F).indicator (fun _ => (1 : ℂ)) x := by
  by_cases hx : x ∈ 𝒪[F]
  · rw [intInd_of_mem hx, Set.indicator_of_mem (show x ∈ (valBall F 0 : Set F) from mem_valBall_zero_iff.2 hx)]
  · rw [intInd_of_notMem hx, Set.indicator_of_notMem (show x ∉ (valBall F 0 : Set F) from fun h => hx (mem_valBall_zero_iff.1 h))]
end GlobalTheory.CompanionTheory.SphTheta.SplitRW
