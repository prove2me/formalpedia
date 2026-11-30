-- Prove2me | solution 1 for exists_annulus_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:22:19.271599+00:00
-- url     : https://prove2.me/submissions/bfba7d12-3a17-4633-8485-b40f2e32e819

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_ae.hex_ef.Thm_DiskNice_continuousOn
public import Theorems.hex_1b.hex_78.Thm_IsHelmholtzOn_continuousOn


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution (F : ℂ → ℂ) {U : Set ℂ} (hU : IsOpen U)
    (hDU : closedBall (0 : ℂ) 1 ⊆ U) (hF : DifferentiableOn ℂ F U) {rs : ℝ}
    (hrs : rs ∈ Ioc (0 : ℝ) 1) {V : Set ℂ} (hV : IsOpen V) (hsub : F '' sphere 0 rs ⊆ V) :
    ∃ a ∈ Ioo 0 rs, ∀ ρ ∈ Icc a rs, ∀ θ : ℝ, F (ρ * exp (θ * I)) ∈ V := by
  have hW : IsOpen (U ∩ F ⁻¹' V) := hF.continuousOn.isOpen_inter_preimage hU hV
  have hK : sphere (0 : ℂ) rs ⊆ U ∩ F ⁻¹' V := fun z hz =>
    ⟨hDU ((sphere_subset_closedBall.trans (closedBall_subset_closedBall hrs.2)) hz),
      hsub ⟨z, hz, rfl⟩⟩
  obtain ⟨δ, hδ, hδsub⟩ := (isCompact_sphere (0 : ℂ) rs).exists_thickening_subset_open hW hK
  refine ⟨max (rs / 2) (rs - δ / 2), ⟨lt_max_of_lt_left (by linarith [hrs.1]),
    max_lt (by linarith [hrs.1]) (by linarith)⟩, fun ρ hρ θ => ?_⟩
  have hmem : (ρ : ℂ) * exp (θ * I) ∈ thickening δ (sphere (0 : ℂ) rs) := by
    rw [mem_thickening_iff]
    refine ⟨rs * exp (θ * I), by simp [Complex.norm_exp_ofReal_mul_I, abs_of_pos hrs.1], ?_⟩
    rw [dist_eq_norm, ← sub_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [hρ.1, hρ.2, le_max_right (rs / 2) (rs - δ / 2)]
  exact (hδsub hmem).2
