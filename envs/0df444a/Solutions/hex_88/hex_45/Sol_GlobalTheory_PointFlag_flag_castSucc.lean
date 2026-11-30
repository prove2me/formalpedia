-- Prove2me | solution 1 for GlobalTheory.PointFlag.flag_castSucc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:45:47.15226+00:00
-- url     : https://prove2.me/submissions/82805d59-c693-4222-b5ce-e0a0e8981e75

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_e4.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalLatticeFiltrationSizePropertiesStatement
import Definitions.hex_38.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NearTrivialPointwise
import Definitions.hex_84.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalFlagExistsUniqueSemistable
import Theorems.hex_f3.hex_45.Thm_GlobalTheory_PointFlag_stepLe_le_stepLt
import Theorems.hex_21.hex_38.Thm_GlobalTheory_PointFlag_exists_jump_lt
import Theorems.hex_9a.hex_dd.Thm_GlobalTheory_PointFlag_flag_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
noncomputable section
open GlobalTheory GlobalTheory.PointFlag
variable (I : AutInst) (x : I.GA)
variable {I x} {a : ℕ} {S : Fin (a + 1) → Submodule (𝓞 I.E) (Fin I.n → I.E)} {τ : Fin a → ℝ}
namespace GlobalTheory.PointFlag
theorem _root_.solution (h : HasFlag I x S τ) (i : Fin a) : S i.castSucc = stepLt I x (τ i) := by
  have hi := h.2.2.2.2.1
  apply le_antisymm
  · have : ∀ m : Fin (a + 1), m ≤ i.castSucc → S m ≤ stepLt I x (τ i) := by
      intro m hm
      induction m using Fin.cases with
      | zero => rw [h.1]; exact bot_le
      | succ k =>
        rw [(hi k).2.2.1]
        exact stepLe_le_stepLt I x (h.2.2.2.1 (Fin.succ_le_castSucc_iff.1 hm))
    exact this _ le_rfl
  · by_cases h0 : stepLt I x (τ i) = ⊥
    · rw [h0]; exact bot_le
    · obtain ⟨s, hs, hj, e⟩ := exists_jump_lt I x (hi i).1 h0
      obtain ⟨k, rfl⟩ : s ∈ Set.range τ := by
        rw [flag_range h]; exact ⟨hj, hs.trans (hi i).2.1⟩
      rw [← e, ← (hi k).2.2.1]
      exact h.2.1.monotone (Fin.succ_le_castSucc_iff.2 (h.2.2.2.1.lt_iff_lt.1 hs))
end GlobalTheory.PointFlag
