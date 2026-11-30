-- Prove2me | solution 1 for GlobalTheory.PointFlag.flag_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:23:29.286851+00:00
-- url     : https://prove2.me/submissions/d8b46608-bbb3-4767-a715-98e139989432

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_e4.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalLatticeFiltrationSizePropertiesStatement
import Definitions.hex_38.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NearTrivialPointwise
import Definitions.hex_84.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalFlagExistsUniqueSemistable
import Theorems.hex_4f.hex_12.Thm_GlobalTheory_PointFlag_IsJump_large
import Theorems.hex_c3.hex_75.Thm_GlobalTheory_PointFlag_flag_jump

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
theorem _root_.solution (h : HasFlag I x S τ) : Set.range τ = {t | IsJump I x t ∧ t < 1 / 2} := by
  ext s
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨flag_jump h i, (h.2.2.2.2.1 i).2.1⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨m, hm⟩ := h.2.2.2.2.2 s h2
    induction m using Fin.cases with
    | zero => exact absurd (hm.symm.trans h.1) (ne_bot_of_gt h1.2)
    | succ k =>
      refine ⟨k, ?_⟩
      rw [← (flag_jump h k).large I x, ← (h.2.2.2.2.1 k).2.2.1, hm, h1.large I x]
end GlobalTheory.PointFlag
