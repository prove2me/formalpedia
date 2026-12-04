-- Prove2me | solution 1 for GlobalTheory.KSplit.mapB_omB_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:03:03.085822+00:00
-- url     : https://prove2.me/submissions/6c57d9be-bde8-4520-b6f5-a2fcfe33824a

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Theorems.hex_4d.hex_b9.Thm_GlobalTheory_SplitFlip_omB_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ValuativeRel Matrix Filter Topology
open GlobalTheory.SplitWeil GlobalTheory.SplitWeil.Model GlobalTheory.SplitFlip
open GlobalTheory GlobalTheory.KSplit
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {a a' : ℕ} {z : ℂ} {ν α β : kˣ →* ℂˣ}
namespace GlobalTheory.KSplit
theorem _root_.solution (l : (Matrix (Fin a') (Fin a') k → ℂ) → ℂ) (Ψ : Matrix (Fin a') (Fin (a + a')) k → ℂ)
    (x h : GL (Fin (a + a')) k) : mapB a l ν α (omB ν α 1 x Ψ) h = mapB a l ν α Ψ (h * x) := by
  unfold mapB
  rw [← omB_mul, one_mul]
end GlobalTheory.KSplit
