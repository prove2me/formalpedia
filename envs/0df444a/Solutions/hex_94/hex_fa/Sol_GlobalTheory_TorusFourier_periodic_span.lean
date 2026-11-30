-- Prove2me | solution 1 for GlobalTheory.TorusFourier.periodic_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:35:00.812477+00:00
-- url     : https://prove2.me/submissions/9142d376-f428-4442-877d-a50fd298573c

import Mathlib
import Definitions.hex_88.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TofTorMkCIsQuotientMap
import Definitions.hex_8a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CountableOfIsAddFundamentalDomain

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open MeasureTheory Complex Module
open scoped Pointwise
noncomputable section
open GlobalTheory.TorusFourier
variable {W W₁ : Type*} [AddCommGroup W] [Module ℝ W] [AddCommGroup W₁] [Module ℝ W₁]
namespace GlobalTheory.TorusFourier
theorem _root_.solution {ι : Type*} (ω : ι → W) {f : W → ℂ} (hf : ∀ i x, f (x + ω i) = f x) :
    ∀ l ∈ Submodule.span ℤ (Set.range ω), ∀ x, f (x + l) = f x := by
  intro l hl
  induction hl using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hf i
  | zero => simp
  | add x y _ _ hx hy => intro z; rw [← add_assoc, hy, hx]
  | smul c x _ hx => exact Function.Periodic.zsmul (f := f) (c := x) hx c
end GlobalTheory.TorusFourier
