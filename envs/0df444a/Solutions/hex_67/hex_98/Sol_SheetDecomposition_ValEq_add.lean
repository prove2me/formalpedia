-- Prove2me | solution 1 for SheetDecomposition.ValEq.add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:51:30.81664+00:00
-- url     : https://prove2.me/submissions/7ee24b8b-55ea-4dce-9b53-d3bf85e98be4

import Definitions.hex_d3.hex_02.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushDefs
import Definitions.hex_e4.hex_36.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushVal
import Theorems.hex_89.hex_b2.Thm_SheetDecomposition_vdeg_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AI.I4
variable {k : Type} [Field k] {Ω : Type} [Field Ω] [Algebra k Ω] {K : Type} [Fintype K] {ι : K → Type} [∀ b, Fintype (ι b)]
  {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ b, Fintype (ι' b)] {K'' : Type} [Fintype K''] {ι'' : K'' → Type}
  [∀ b, Fintype (ι'' b)]
open SheetDecomposition.ValEq
variable {y : (Σ b, ι b) → Ω} {y' : (Σ b, ι' b) → Ω} {y'' : (Σ b, ι'' b) → Ω}
namespace SheetDecomposition.ValEq
theorem _root_.solution (hy : ∀ b, ∃ i, y ⟨b, i⟩ ≠ 0) (hy' : ∀ b, ∃ i, y' ⟨b, i⟩ ≠ 0) {a b : K → ℤ} {a' b' : K' → ℤ}
    (h : ValEq k y a y' a') (h' : ValEq k y b y' b') : ValEq k y (a + b) y' (a' + b') := by
  obtain ⟨ρ, h0, h⟩ := h
  obtain ⟨ρ', h0', h'⟩ := h'
  refine ⟨ρ * ρ', mul_ne_zero h0 h0', fun O hO => ?_⟩
  rw [vdeg_add O hy, vdeg_add O hy', h O hO, h' O hO, map_mul, mul_mul_mul_comm]
end SheetDecomposition.ValEq
