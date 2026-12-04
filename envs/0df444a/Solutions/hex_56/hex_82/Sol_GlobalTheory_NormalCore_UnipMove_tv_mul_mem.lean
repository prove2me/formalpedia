-- Prove2me | solution 1 for GlobalTheory.NormalCore.UnipMove.tv_mul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T20:24:55.774199+00:00
-- url     : https://prove2.me/submissions/a005e281-aea2-44fc-a404-ef8d764b0731

import Mathlib
import Definitions.hex_76.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBoxRadiiAtEntry
import Definitions.hex_93.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralRowSectionExists
import Theorems.hex_69.hex_bb.Thm_GlobalTheory_NormalCore_UnipMove_val_mul_le
import Theorems.hex_89.hex_e5.Thm_GlobalTheory_NormalCore_UnipMove_ebox_zero_add_small
import Theorems.hex_54.hex_51.Thm_GlobalTheory_NormalCore_UnipMove_ebox_zero_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SplitFlip GlobalTheory.FullRankCoinv GlobalTheory.RankCoinv GlobalTheory.NormalCore
noncomputable section
open GlobalTheory GlobalTheory.NormalCore GlobalTheory.NormalCore.UnipMove
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.NormalCore.UnipMove
theorem _root_.solution {m l : ℕ} {ϖ : kˣ} (hϖ : IsUnif ϖ) {N : ℕ} (hN : 1 ≤ N) {r : Fin m → Fin l → ℕ}
    (hr : ∀ i j, N ≤ r i j ∧ r i j ≤ N + 1) {t : Fin m → k}
    (ht : ∀ i, valuation k (t i) ≤ valuation k ((ϖ ^ N : kˣ) : k)) (i₀ : Fin m) {X : Matrix (Fin m) (Fin l) k}
    (hX : X ∈ ebox ϖ 0 r) : (1 + vecMulVec t (Pi.single i₀ 1)) * X ∈ ebox ϖ 0 r := by
  rw [Matrix.add_mul, Matrix.one_mul, vecMulVec_mul, single_one_vecMul]
  exact ebox_zero_add_small hϖ hr hX fun i j => by
    rw [vecMulVec_apply]; exact val_mul_le hϖ hN (ht i) (ebox_zero_le hϖ hr hX i₀ j)
end GlobalTheory.NormalCore.UnipMove
