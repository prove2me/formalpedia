-- Prove2me | solution 1 for SeveralComplexVariables.analyticOnNhd_iff_differentiableAt_real_cauchyRiemann
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:06:22.395162+00:00
-- url     : https://prove2.me/submissions/f77383dc-c700-4b3d-a5b5-0158e718d368

module
public import Mathlib.Analysis.Complex.Conformal
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Definitions.hex_56.hex_12.Def_SeveralComplexVariables_CauchyRiemann
public import Theorems.hex_51.hex_de.Thm_SeveralComplexVariables_hasFDerivAt_update_real
public import Theorems.hex_d1.hex_45.Thm_SeveralComplexVariables_analyticOnNhd_pi_of_analyticOnNhd_update
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
attribute [local simp] SeveralComplexVariables.closedPolydiscWithRadii_const
attribute [local simp] SeveralComplexVariables.mem_closedPolydiscWithRadii
attribute [local simp] SeveralComplexVariables.mem_polydiscWithRadii



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Filter Function Set
open scoped Classical Topology
open SeveralComplexVariables
variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℂ F]
variable [CompleteSpace F]
namespace SeveralComplexVariables
theorem _root_.solution
    {U : Set (ι → ℂ)} (hU : IsOpen U) {f : (ι → ℂ) → F} :
    AnalyticOnNhd ℂ f U ↔
      (∀ z ∈ U, DifferentiableAt ℝ f z) ∧
        ∀ z ∈ U, ∀ i, fderiv ℝ f z (Pi.single i I) = I • fderiv ℝ f z (Pi.single i 1) := by
  constructor
  · intro hf
    refine ⟨fun z hz => (hf z hz).differentiableAt.restrictScalars ℝ, ?_⟩
    intro z hz i
    rw [(hf z hz).differentiableAt.fderiv_restrictScalars ℝ]
    change fderiv ℂ f z (Pi.single i I) = I • fderiv ℂ f z (Pi.single i 1)
    rw [show Pi.single i I = I • (Pi.single i (1 : ℂ)) by
      ext j; by_cases hji : j = i <;> simp [hji]]
    exact map_smul _ _ _
  · rintro ⟨hreal, hCR⟩
    apply analyticOnNhd_pi_of_analyticOnNhd_update hU
      (fun z hz => (hreal z hz).continuousAt.continuousWithinAt)
    intro z hz i
    rw [analyticAt_iff_eventually_differentiableAt]
    have hmem : ∀ᶠ w in 𝓝 (z i), update z i w ∈ U := by
      exact ((hasDerivAt_update z i (z i)).continuousAt.preimage_mem_nhds
        (by simpa using hU.mem_nhds hz))
    filter_upwards [hmem] with w hw
    have H := hasFDerivAt_update_real z i w (hreal _ hw)
    apply differentiableAt_complex_iff_differentiableAt_real.mpr
    refine ⟨H.differentiableAt, ?_⟩
    rw [H.fderiv]
    simpa using hCR (update z i w) hw i
end SeveralComplexVariables
