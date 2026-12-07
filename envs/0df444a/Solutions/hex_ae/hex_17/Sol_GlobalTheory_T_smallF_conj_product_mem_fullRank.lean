-- Prove2me | solution 1 for GlobalTheory.T.smallF_conj_product_mem_fullRank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:49:54.868998+00:00
-- url     : https://prove2.me/submissions/d7e8cf08-df4c-474c-a51c-bcc7914cd3d3

import Mathlib
import Definitions.hex_4d.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallFConjProductMemFullRank
import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_fc.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallFConjProductMemFullRankStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_4a.hex_a8.Thm_GlobalTheory_FullRankCoinv_smallF_mul_conj_mem_fullRk
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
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
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [MeasurableSpace k] [BorelSpace k]
    (n d : ℕ) (ν : kˣ →* ℂˣ), n ≤ d → GlobalTheory.SmGL.IsSmoothChar ν →
    ∀ Ψ₁ ∈ GlobalTheory.FullRankCoinv.fullRk k n d, ∀ Ψ₂ ∈ GlobalTheory.FullRankCoinv.fullRk k n d,
      (fun Y => GlobalTheory.SplitFlip.smallF (GlobalTheory.SplitFlip.haarVol (GlobalTheory.SplitWeil.KO k (Fin n))) ν Ψ₁ Y * (starRingEnd ℂ) (Ψ₂ Y))
        ∈ GlobalTheory.FullRankCoinv.fullRk k n d := by
  first | exact @GlobalTheory.FullRankCoinv.smallF_mul_conj_mem_fullRk | exact GlobalTheory.FullRankCoinv.smallF_mul_conj_mem_fullRk | (intros; apply GlobalTheory.FullRankCoinv.smallF_mul_conj_mem_fullRk <;> assumption)
end _root_.GlobalTheory.T
