-- Prove2me | solution 1 for GlobalTheory.RankCoinv.OffDiagAssemble.boxFn_mem_fullRk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:19:41.877216+00:00
-- url     : https://prove2.me/submissions/4f2cae3e-83fb-4a95-ad5a-05d81c9572ee

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_d5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubMemTwistSpan
import Definitions.hex_a9.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatBoxDecomposition
import Definitions.hex_84.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankBoxSeparation
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_ea.hex_31.Thm_GlobalTheory_RankCoinv_boxFn_mem_SB
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.RankCoinv GlobalTheory.RankCoinv.OffDiagAssemble
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.RankCoinv.OffDiagAssemble
theorem _root_.solution {n d : ℕ} (ϖ : kˣ) {Ψ : Matrix (Fin n) (Fin d) k → ℂ}
    (hΨ : Ψ ∈ GlobalTheory.FullRankCoinv.fullRk k n d) {c : Matrix (Fin n) (Fin d) k} {m : ℕ} (hc : Ψ c ≠ 0)
    (hval : ∀ X ∈ GlobalTheory.RankCoinv.box ϖ c (fun _ => m), Ψ X = Ψ c) :
    GlobalTheory.RankCoinv.boxFn ϖ c (fun _ => m) ∈ GlobalTheory.FullRankCoinv.fullRk k n d := by
  refine ⟨GlobalTheory.RankCoinv.boxFn_mem_SB ϖ c _, fun Y hY => ?_⟩
  unfold GlobalTheory.RankCoinv.boxFn
  refine Set.indicator_of_notMem (fun hmem => hc ?_) _
  rw [← hval Y hmem]
  exact hΨ.2 Y hY
end GlobalTheory.RankCoinv.OffDiagAssemble
