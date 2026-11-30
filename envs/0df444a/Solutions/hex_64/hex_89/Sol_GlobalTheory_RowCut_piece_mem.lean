-- Prove2me | solution 1 for GlobalTheory.RowCut.piece_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:54:08.606911+00:00
-- url     : https://prove2.me/submissions/c191dde5-4aa5-434b-8389-1e2f86ac4ab4

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_4e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishAt
import Definitions.hex_c6.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilInvariantFunctionalInduction
import Theorems.hex_74.hex_2f.Thm_GlobalTheory_RowCut_mem_SB_iff
import Theorems.hex_98.hex_b2.Thm_GlobalTheory_RowCut_sel_eventually

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Topology Matrix
noncomputable section
open GlobalTheory GlobalTheory.RowCut
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n m : ℕ}
variable {Y : Type} [TopologicalSpace Y]
namespace GlobalTheory.RowCut
theorem _root_.solution {Φ : Y × Matrix (Fin (n + 1)) (Fin (m + 1)) k → ℂ} (hΦ : Φ ∈ GlobalTheory.SplitWeil.SB _)
    (hrow : ∀ y X, X 0 = 0 → Φ (y, X) = 0) (i : Fin (m + 1)) :
    piece Φ i ∈ GlobalTheory.SplitWeil.SB _ := by
  rw [mem_SB_iff] at hΦ ⊢
  refine ⟨?_, hΦ.2.mono fun p hp h => hp (by simp [piece, h])⟩
  rw [IsLocallyConstant.iff_eventually_eq]
  intro p
  have hev := (IsLocallyConstant.iff_eventually_eq _).1 hΦ.1 p
  by_cases hp : Φ p = 0
  · filter_upwards [hev] with q hq
    simp [piece, hq, hp]
  · have hX : p.2 0 ≠ 0 := fun h => hp (by simpa using hrow p.1 p.2 h)
    filter_upwards [hev, (continuous_snd.tendsto p).eventually (sel_eventually hX)] with q hq hs
    simp only [piece, hq, hs]
end GlobalTheory.RowCut
