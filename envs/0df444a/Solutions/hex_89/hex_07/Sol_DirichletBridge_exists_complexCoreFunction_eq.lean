-- Prove2me | solution 1 for DirichletBridge.exists_complexCoreFunction_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:50:45.130233+00:00
-- url     : https://prove2.me/submissions/a19a078b-76f7-4be9-9513-13238690a6df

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
theorem _root_.solution (Ω : Set ℂ) {f : ℂ → ℂ}
    (hSmooth : ContDiff ℝ (⊤ : ℕ∞) f) (hCompact : HasCompactSupport f)
    (hSupport : tsupport f ⊆ Ω) :
    ∃ p : ComplexSmoothCorePair Ω, complexCoreFunction Ω p = f := by
  have hu : (fun z => (f z).re) ∈ testFunctions Ω := by
    refine ⟨Complex.reCLM.contDiff.comp hSmooth,
      hCompact.comp_left (g := Complex.re) (by simp), ?_⟩
    exact (tsupport_comp_subset (g := Complex.re) (by simp) f).trans hSupport
  have hv : (fun z => (f z).im) ∈ testFunctions Ω := by
    refine ⟨Complex.imCLM.contDiff.comp hSmooth,
      hCompact.comp_left (g := Complex.im) (by simp), ?_⟩
    exact (tsupport_comp_subset (g := Complex.im) (by simp) f).trans hSupport
  refine ⟨(⟨_, hu⟩, ⟨_, hv⟩), ?_⟩
  funext z
  simpa only [complexCoreFunction, mul_comm] using Complex.re_add_im (f z)
end DirichletBridge
