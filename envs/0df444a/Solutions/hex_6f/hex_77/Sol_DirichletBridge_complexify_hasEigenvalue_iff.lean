-- Prove2me | solution 1 for DirichletBridge.complexify_hasEigenvalue_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:37:23.42168+00:00
-- url     : https://prove2.me/submissions/8c168a6a-4124-4dbb-908e-425ffdf1827b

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
open DirichletBridge
open MeasureTheory Set Metric Topology
open scoped InnerProductSpace
namespace DirichletBridge
theorem _root_.solution (Ω : Set ℂ)
    (T : DomainL2 Ω →L[ℝ] DomainL2 Ω) (μ : ℝ) :
    Module.End.HasEigenvalue (complexify Ω T).toLinearMap (μ : ℂ) ↔
      Module.End.HasEigenvalue T.toLinearMap μ := by
  constructor
  · intro hμ
    obtain ⟨f, hf⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hμ
    obtain ⟨hfe, hfne⟩ := Module.End.hasEigenvector_iff.mp hf
    have hRI := (mem_complexified_eigenspace_iff Ω T μ f).mp hfe
    by_cases hre : reL2 Ω f = 0
    · have him : imL2 Ω f ≠ 0 := by
        intro him
        apply hfne
        apply reL2_imL2_ext Ω
        · simpa using hre
        · simpa using him
      exact Module.End.hasEigenvalue_of_hasEigenvector ⟨hRI.2, him⟩
    · exact Module.End.hasEigenvalue_of_hasEigenvector ⟨hRI.1, hre⟩
  · intro hμ
    obtain ⟨f, hf⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hμ
    obtain ⟨hfe, hfne⟩ := Module.End.hasEigenvector_iff.mp hf
    apply Module.End.hasEigenvalue_of_hasEigenvector
    refine ⟨?_, ?_⟩
    · apply (mem_complexified_eigenspace_iff Ω T μ (ofRealL2 Ω f)).mpr
      constructor
      · simpa using hfe
      · simp
    · intro hzero
      exact hfne (by simpa using congrArg (reL2 Ω) hzero)
end DirichletBridge
