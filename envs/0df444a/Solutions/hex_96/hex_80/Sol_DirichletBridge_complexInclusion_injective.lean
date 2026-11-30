-- Prove2me | solution 1 for DirichletBridge.complexInclusion_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:43:14.180913+00:00
-- url     : https://prove2.me/submissions/ede7429e-183e-445b-9527-c68fbf911f62

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_e5.hex_d1.Thm_DirichletBridge_inclusion_injective
public import Theorems.hex_13.hex_f1.Thm_DirichletBridge_assembleComplexH01_parts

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
noncomputable section
noncomputable section
noncomputable section
noncomputable section
set_option synthInstance.maxHeartbeats 200000
open DirichletBridge
open MeasureTheory Set Metric Topology
open scoped InnerProductSpace
namespace DirichletBridge
theorem _root_.solution (Ω : Set ℂ) (hΩ : MeasurableSet Ω) :
    Function.Injective (complexInclusion Ω) := by
  intro x y h
  rw [← assembleComplexH01_parts Ω hΩ x, ← assembleComplexH01_parts Ω hΩ y]
  congr 1
  · apply inclusion_injective Ω hΩ
    have hr := congrArg (reL2 Ω) h
    rw [← assembleComplexH01_parts Ω hΩ x, ← assembleComplexH01_parts Ω hΩ y] at hr
    simpa only [complexInclusion_assemble, map_add, reL2_ofRealL2,
      reL2_I_smul, imL2_ofRealL2, neg_zero, add_zero] using hr
  · apply inclusion_injective Ω hΩ
    have hi := congrArg (imL2 Ω) h
    rw [← assembleComplexH01_parts Ω hΩ x, ← assembleComplexH01_parts Ω hΩ y] at hi
    simpa only [complexInclusion_assemble, map_add, imL2_ofRealL2,
      imL2_I_smul, reL2_ofRealL2, zero_add] using hi
end DirichletBridge
