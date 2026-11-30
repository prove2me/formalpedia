-- Prove2me | solution 1 for DirichletBridge.inclusion_compact_of_bounded
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:41:44.412326+00:00
-- url     : https://prove2.me/submissions/81096054-d35c-4e17-b7ac-f09690d12801

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_73.hex_92.Thm_DirichletBridge_inclusion_compact_of_subset_ball

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open DirichletBridge
open MeasureTheory Set Metric Topology
open scoped InnerProductSpace
namespace DirichletBridge
theorem _root_.solution (Ω : Set ℂ) (hOpen : IsOpen Ω)
    (hBound : Bornology.IsBounded Ω) : IsCompactOperator (inclusion Ω) := by
  obtain ⟨R, hR, hΩ⟩ := hBound.subset_ball_lt 0 (0 : ℂ)
  exact inclusion_compact_of_subset_ball Ω hOpen R hR hΩ
end DirichletBridge
