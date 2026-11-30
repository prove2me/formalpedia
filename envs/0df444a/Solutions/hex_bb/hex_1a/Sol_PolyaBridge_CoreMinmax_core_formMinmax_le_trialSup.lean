-- Prove2me | solution 1 for PolyaBridge.CoreMinmax.core_formMinmax_le_trialSup
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:36:03.031146+00:00
-- url     : https://prove2.me/submissions/62a1cc7e-4086-44df-8063-7105f1f81f6d

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_9e.hex_55.Thm_PolyaBridge_CoreMinmax_core_formMinmax_le_of_trial_energy_bound
public import Theorems.hex_ec.hex_af.Thm_PolyaBridge_CoreMinmax_form_energy_bound_of_rayleigh_le

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
open PolyaBridge PolyaBridge.CoreMinmax
open Set Filter Topology
open scoped InnerProductSpace
variable {V H : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
namespace PolyaBridge.CoreMinmax
theorem _root_.solution (B : V →L[ℝ] V →L[ℝ] ℝ)
    (J : V →L[ℝ] H) (hJ : Function.Injective J)
    (S : Submodule ℝ V) (hS : Dense (S : Set V))
    {j : ℕ} (hj : 0 < j) (W : Submodule ℝ V) (hWdim : Module.finrank ℝ W = j) :
    formMinmaxOn B J S j ≤ formTrialSup B J W := by
  classical
  by_cases hTop : formTrialSup B J W = ⊤
  · rw [hTop]
    exact le_top
  letI : Module.Finite ℝ W := Module.finite_of_finrank_pos (by
    rw [hWdim]
    exact hj)
  let b := Module.finBasisOfFinrankEq ℝ W hWdim
  let u : Fin j → V := fun i => (b i : V)
  have hu : LinearIndependent ℝ u := by
    exact b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  have hMem : ∀ c : Fin j → ℝ, synthesis u c ∈ W := by
    intro c
    rw [synthesis_apply]
    exact W.sum_mem fun i _ => W.smul_mem (c i) (b i).property
  have hRayleigh : ∀ c : Fin j → ℝ,
      formRayleigh B J (synthesis u c) ≤ formTrialSup B J W := by
    intro c
    by_cases hc0 : synthesis u c = 0
    · simp [hc0, formRayleigh]
    · exact le_iSup_of_le (synthesis u c)
        (le_iSup_of_le (hMem c) (le_iSup_of_le hc0 le_rfl))
  have hA : ∀ c : Fin j → ℝ,
      B (synthesis u c) (synthesis u c) ≤
        (formTrialSup B J W).toReal * ‖J (synthesis u c)‖ ^ 2 := by
    intro c
    apply form_energy_bound_of_rayleigh_le B J hJ ENNReal.toReal_nonneg
    simpa only [ENNReal.ofReal_toReal hTop] using hRayleigh c
  apply le_of_forall_gt_imp_ge_of_dense
  intro C hC
  by_cases hCTop : C = ⊤
  · rw [hCTop]
    exact le_top
  have hAC : (formTrialSup B J W).toReal < C.toReal :=
    (ENNReal.toReal_lt_toReal hTop hCTop).mpr hC
  have hBound := core_formMinmax_le_of_trial_energy_bound B J hJ S hS u hu
    hAC ENNReal.toReal_nonneg hA
  simpa only [ENNReal.ofReal_toReal hCTop] using hBound
end PolyaBridge.CoreMinmax
