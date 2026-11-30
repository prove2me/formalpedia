-- Prove2me | solution 1 for DirichletBridge.inclusion_compact_of_subset_ball
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:40:22.730591+00:00
-- url     : https://prove2.me/submissions/2a770248-945f-4320-a1c9-f228c58282be

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_38.hex_8c.Thm_DirichletBridge_isCompactOperator_of_norm_control
public import Theorems.hex_7b.hex_86.Thm_DirichletBridge_inclusion_unitDisk_compact
public import Theorems.hex_6c.hex_3c.Thm_DirichletBridge_norm_inclusion_dilationH01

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
    (R : ℝ) (hR : 0 < R) (hΩ : Ω ⊆ ball (0 : ℂ) R) :
    IsCompactOperator (inclusion Ω) := by
  let T := dilationH01 Ω R hR hΩ
  let J₂ := (inclusion unitDisk).comp T
  have hJ₂ : IsCompactOperator J₂ := inclusion_unitDisk_compact.comp_clm T
  apply isCompactOperator_of_norm_control (inclusion Ω) J₂ hJ₂ R hR.le
  intro u
  exact (norm_inclusion_dilationH01 Ω hOpen R hR hΩ u).le
end DirichletBridge
