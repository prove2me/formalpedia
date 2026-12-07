-- Prove2me | solution 1 for GlobalTheory.FullRankCoinv.JacReduce.rtr_diffSp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:50:11.46923+00:00
-- url     : https://prove2.me/submissions/8c32a9e0-fe4a-42e9-95b6-ab325d9ee1b3

import Mathlib
import Definitions.hex_96.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAbsEEqZero
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_30.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagFirstApply
import Definitions.hex_ec.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankCoinvariantInducedIso
import Definitions.hex_e8.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentInvariantFunctionalTwoDim
import Theorems.hex_02.hex_1b.Thm_GlobalTheory_FullRankCoinv_JacReduce_sb_rtr
import Theorems.hex_7c.hex_4e.Thm_GlobalTheory_FullRankCoinv_JacReduce_rtr_lact
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.FullRankCoinv GlobalTheory.FullRankCoinv.JacReduce
open GlobalTheory.FullRankCoinv
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.FullRankCoinv.JacReduce
theorem _root_.solution {n d : ℕ} (ν : kˣ →* ℂˣ) (M : GL (Fin d) k) {Ψ : Matrix (Fin n) (Fin d) k → ℂ}
    (hΨ : Ψ ∈ diffSp n d ν) : rtr M Ψ ∈ diffSp n d ν := by
  have : diffSp n d ν ≤ (diffSp n d ν).comap (rtr M) := by
    refine Submodule.span_le.2 ?_
    rintro z ⟨g, Ψ', hΨ', rfl⟩
    refine Submodule.subset_span ⟨g, rtr M Ψ', sb_rtr M hΨ', ?_⟩
    rw [map_sub, rtr_lact]
  exact this hΨ
end GlobalTheory.FullRankCoinv.JacReduce
