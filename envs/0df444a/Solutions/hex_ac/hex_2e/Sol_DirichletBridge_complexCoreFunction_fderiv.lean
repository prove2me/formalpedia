-- Prove2me | solution 1 for DirichletBridge.complexCoreFunction_fderiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:42:14.399417+00:00
-- url     : https://prove2.me/submissions/35325c51-c80d-442e-8a9f-de08a4f23aab

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_a4.hex_db.Thm_DiskNice_add
public import Theorems.hex_36.hex_1a.Thm_IsHelmholtzOn_hasFDerivAt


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
theorem _root_.solution (Ω : Set ℂ) (p : ComplexSmoothCorePair Ω) (z d : ℂ) :
    fderiv ℝ (complexCoreFunction Ω p) z d =
      (fderiv ℝ (p.1 : ℂ → ℝ) z d : ℂ) +
        Complex.I * (fderiv ℝ (p.2 : ℂ → ℝ) z d : ℂ) := by
  have hu := Complex.ofRealCLM.hasFDerivAt.comp z
    ((p.1.property.1.differentiable (by simp) z).hasFDerivAt)
  have hv := Complex.ofRealCLM.hasFDerivAt.comp z
    ((p.2.property.1.differentiable (by simp) z).hasFDerivAt)
  have h := (hu.add (hv.const_mul Complex.I)).fderiv
  have hd := congrArg (fun L : ℂ →L[ℝ] ℂ => L d) h
  unfold complexCoreFunction
  have hfun :
      (fun y : ℂ => ((p.1 : ℂ → ℝ) y : ℂ) + Complex.I * ((p.2 : ℂ → ℝ) y : ℂ)) =
        (⇑Complex.ofRealCLM ∘ (p.1 : ℂ → ℝ) +
          fun y => Complex.I * (⇑Complex.ofRealCLM ∘ (p.2 : ℂ → ℝ)) y) := by
    funext y
    rfl
  rw [hfun]
  simpa only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul] using hd
end DirichletBridge
