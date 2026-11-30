-- Prove2me | solution 1 for GlobalTheory.AlmostEt.approxRoot_exists_root_of_p
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:28:16.073355+00:00
-- url     : https://prove2.me/submissions/459f6a39-3213-40b6-9b2b-2ef56141695b

import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_fb.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPthPowerScaleThinShell
import Theorems.hex_e6.hex_c5.Thm_GlobalTheory_AlmostEt_approxRoot_exists_val_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt
open scoped NNReal
open GlobalTheory GlobalTheory.AlmostEt
variable {L : Type} [Field L]
namespace GlobalTheory.AlmostEt
theorem _root_.solution {p : ℕ} (hp : p.Prime) {v : Valuation L ℝ≥0} {F : Subfield L}
    (hA : ApproxRoot p v F) (hp0 : 0 < v (p : L)) :
    ∀ k : ℕ, ∃ π ∈ F, v π ^ (p ^ k) = v (p : L) := by
  intro k
  induction k with
  | zero => exact ⟨(p : L), natCast_mem F p, by simp⟩
  | succ k ih =>
    obtain ⟨π, hπ, hv⟩ := ih
    have hπ0 : π ≠ 0 := by
      rintro rfl
      rw [map_zero, zero_pow (pow_ne_zero _ hp.ne_zero)] at hv
      exact hp0.ne hv
    obtain ⟨w, hw, hw'⟩ := approxRoot_exists_val_pow hA hπ hπ0
    refine ⟨w, hw, ?_⟩
    rw [pow_succ', pow_mul, hw', hv]
end GlobalTheory.AlmostEt
