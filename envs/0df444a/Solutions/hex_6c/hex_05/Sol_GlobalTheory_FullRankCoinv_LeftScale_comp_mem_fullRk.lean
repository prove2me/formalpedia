-- Prove2me | solution 1 for GlobalTheory.FullRankCoinv.LeftScale.comp_mem_fullRk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:24:33.177833+00:00
-- url     : https://prove2.me/submissions/ba40070b-51ad-429a-8563-7a665ec657d0

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_82.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantAddChar
import Definitions.hex_54.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOfMemSB
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_d6.hex_0f.Thm_GlobalTheory_SplitFlip_comp_mul_mem_SB
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory GlobalTheory.SplitFlip GlobalTheory.SplitWeil
open scoped Matrix
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
open GlobalTheory GlobalTheory.FullRankCoinv GlobalTheory.FullRankCoinv.LeftScale
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.FullRankCoinv.LeftScale
theorem _root_.solution {n d : ℕ} (A : GL (Fin n) k) (h : GL (Fin d) k) {φ : Matrix (Fin n) (Fin d) k → ℂ}
    (hφ : φ ∈ fullRk k n d) : (fun Y : Matrix (Fin n) (Fin d) k => φ (A.val * Y * h.val)) ∈ fullRk k n d := by
  refine ⟨comp_mul_mem_SB A h hφ.1, fun Y hY => hφ.2 _ ?_⟩
  have hA : IsUnit A.val.det := (Matrix.isUnit_iff_isUnit_det _).1 A.isUnit
  have hh : IsUnit h.val.det := (Matrix.isUnit_iff_isUnit_det _).1 h.isUnit
  rwa [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hh, Matrix.rank_mul_eq_right_of_isUnit_det _ _ hA]
end GlobalTheory.FullRankCoinv.LeftScale
