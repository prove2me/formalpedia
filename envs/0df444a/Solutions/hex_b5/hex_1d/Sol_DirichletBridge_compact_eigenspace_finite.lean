-- Prove2me | solution 1 for DirichletBridge.compact_eigenspace_finite
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:38:09.140974+00:00
-- url     : https://prove2.me/submissions/0ba0d90f-69e6-459e-afa8-b6b19057354a

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_f6.hex_f8.Thm_DiskNice_smul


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
theorem _root_.solution {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (T : H →L[ℝ] H) (hT : IsCompactOperator T)
    (μ : ℝ) (hμ : μ ≠ 0) : Module.Finite ℝ (Module.End.eigenspace T.toLinearMap μ) := by
  let E := Module.End.eigenspace T.toLinearMap μ
  have hclosed : IsClosed (E : Set H) := by
    have hE : (E : Set H) = {x : H | T x = μ • x} := by
      ext x
      exact Module.End.mem_eigenspace_iff
    rw [hE]
    exact isClosed_eq T.continuous (continuous_const.smul continuous_id)
  have hInvariant : ∀ x ∈ E, T.toLinearMap x ∈ E := by
    intro x hx
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    rw [hx, map_smul, hx]
  have hR : IsCompactOperator (T.toLinearMap.restrict hInvariant) :=
    hT.restrict hInvariant hclosed
  have hid : IsCompactOperator (LinearMap.id : E →ₗ[ℝ] E) := by
    have h := hR.smul μ⁻¹
    refine (fun {f₁ f₂ : E → E} (ef : f₁ = f₂) (hf : IsCompactOperator f₂) =>
      (by subst ef; exact hf : IsCompactOperator f₁)) ?_ h
    funext x
    apply Subtype.ext
    change (x : H) = μ⁻¹ • T (x : H)
    have hx : T (x : H) = μ • (x : H) := Module.End.mem_eigenspace_iff.mp x.property
    rw [hx, smul_smul, inv_mul_cancel₀ hμ, one_smul]
  have hball := hid.isCompact_closure_image_closedBall 1
  simp only [LinearMap.id_coe, image_id, isClosed_closedBall.closure_eq] at hball
  exact FiniteDimensional.of_isCompact_closedBall ℝ zero_lt_one hball
end DirichletBridge
