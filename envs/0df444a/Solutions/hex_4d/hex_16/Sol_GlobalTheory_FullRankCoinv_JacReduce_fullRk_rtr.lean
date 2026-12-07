-- Prove2me | solution 1 for GlobalTheory.FullRankCoinv.JacReduce.fullRk_rtr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T09:51:35.565428+00:00
-- url     : https://prove2.me/submissions/34661758-0368-4ed6-847c-9b84d927c7be

import Mathlib
import Definitions.hex_96.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAbsEEqZero
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_30.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagFirstApply
import Definitions.hex_ec.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankCoinvariantInducedIso
import Definitions.hex_e8.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentInvariantFunctionalTwoDim
import Theorems.hex_02.hex_1b.Thm_GlobalTheory_FullRankCoinv_JacReduce_sb_rtr
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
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
theorem _root_.solution {n d : ℕ} (M : GL (Fin d) k) {Ψ : Matrix (Fin n) (Fin d) k → ℂ}
    (hΨ : Ψ ∈ fullRk k n d) : rtr M Ψ ∈ fullRk k n d := by
  refine ⟨sb_rtr M hΨ.1, fun Y hY => hΨ.2 (Y * M.1) ?_⟩
  have hM : IsUnit (M.1).det := (Matrix.isUnit_iff_isUnit_det _).1 M.isUnit
  rwa [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hM]
end GlobalTheory.FullRankCoinv.JacReduce
