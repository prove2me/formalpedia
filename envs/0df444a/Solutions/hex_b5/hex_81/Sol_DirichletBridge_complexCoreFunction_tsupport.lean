-- Prove2me | solution 1 for DirichletBridge.complexCoreFunction_tsupport
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:50:23.686141+00:00
-- url     : https://prove2.me/submissions/cb40c7c3-34de-4832-9e89-3e7f90bf06b5

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral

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
noncomputable section
open DirichletBridge
open MeasureTheory Set Topology
open scoped InnerProductSpace
namespace DirichletBridge
theorem _root_.solution (Ω : Set ℂ) (p : ComplexSmoothCorePair Ω) :
    tsupport (complexCoreFunction Ω p) ⊆ Ω := by
  have hu : tsupport (fun z => ((p.1 : ℂ → ℝ) z : ℂ)) ⊆ tsupport (p.1 : ℂ → ℝ) :=
    tsupport_comp_subset Complex.ofReal_zero (p.1 : ℂ → ℝ)
  have hv : tsupport (fun z => Complex.I * ((p.2 : ℂ → ℝ) z : ℂ)) ⊆
      tsupport (p.2 : ℂ → ℝ) :=
    tsupport_comp_subset (g := fun x : ℝ => Complex.I * (x : ℂ)) (by simp) (p.2 : ℂ → ℝ)
  exact (tsupport_add _ _).trans
    (union_subset (hu.trans p.1.property.2.2) (hv.trans p.2.property.2.2))
end DirichletBridge
