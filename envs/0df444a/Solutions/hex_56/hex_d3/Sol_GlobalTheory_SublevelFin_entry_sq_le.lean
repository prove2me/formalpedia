-- Prove2me | solution 1 for GlobalTheory.SublevelFin.entry_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:30:12.018878+00:00
-- url     : https://prove2.me/submissions/633cc6da-2673-4d1e-8447-5096b712943e

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_8a.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_OneLeMinorOfIsOrth
import Definitions.hex_91.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_IsUpqSubmatrix
import Definitions.hex_4b.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MuFLtTopOfIsCompact
import Definitions.hex_23.hex_06.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MuFSublevelLtTop
import Theorems.hex_b7.hex_b1.Thm_GlobalTheory_FrameSumBound_isUpq_frame
import Theorems.hex_0c.hex_31.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_sumBd_entry_bound
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.SublevelFin
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.SublevelFin
theorem _root_.solution {r : ℕ} (X : Data E r) {x0 x : Frame X.Ψ r} (h0 : IsOrth X x0)
    (hx : IsOrth X x) (τ : X.Ψ) (i j : Fin r) :
    ‖((mat x0 τ)⁻¹ * mat x τ) i j‖ ^ 2 ≤ ((r : ℝ) + 1) *
      ‖lminor ((mat x0 τ)⁻¹ * mat x τ) ⟨X.p0, Nat.lt_succ_of_le X.p0_le⟩‖ ^ 2 := by
  have h := sumBd_entry_bound (FrameSumBound.isUpq_frame X h0 hx τ)
    ((FrameSumBound.swapIdx X.p0_le).symm i) ((FrameSumBound.swapIdx X.p0_le).symm j)
  have hm : ∀ M : Matrix (Fin r) (Fin r) ℂ,
      lminor M (⟨X.p0, Nat.lt_succ_of_le X.p0_le⟩ : Fin (r + 1)) =
        (M.submatrix (FrameSumBound.swapIdx X.p0_le)
          (FrameSumBound.swapIdx X.p0_le)).toBlocks₂₂.det := fun M => by
    unfold lminor
    congr 1
  rw [Matrix.submatrix_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    Nat.sub_add_cancel X.p0_le, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, ← hm] at h
  exact h
end GlobalTheory.SublevelFin
