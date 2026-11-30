-- Prove2me | solution 1 for DirichletBridge.domainL2_infinite
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:35:57.789604+00:00
-- url     : https://prove2.me/submissions/a6a6ae93-b076-4723-a35e-5dc251e72939

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_e5.hex_d1.Thm_DirichletBridge_inclusion_injective
public import Theorems.hex_10.hex_1b.Thm_DirichletBridge_coreToH01_injective
public import Theorems.hex_e4.hex_1d.Thm_DirichletBridge_exists_smooth_trial_space

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
noncomputable section
noncomputable section
open DirichletBridge
open scoped InnerProductSpace
namespace DirichletBridge
theorem _root_.solution (Ω : Set ℂ) (hopen : IsOpen Ω) (hne : Ω.Nonempty) :
    ¬ Module.Finite ℝ (DomainL2 Ω) := by
  intro hfinite
  letI : Module.Finite ℝ (DomainL2 Ω) := hfinite
  let P : SmoothCore Ω →ₗ[ℝ] DomainL2 Ω := (inclusion Ω).toLinearMap.comp (coreToH01 Ω)
  have hP : Function.Injective P :=
    (inclusion_injective Ω hopen.measurableSet).comp (coreToH01_injective Ω)
  letI : Module.Finite ℝ (SmoothCore Ω) := FiniteDimensional.of_injective P hP
  obtain ⟨W, hW, hdim⟩ := exists_smooth_trial_space Ω hopen hne
    (Module.finrank ℝ (SmoothCore Ω) + 1)
  have hle : Module.finrank ℝ W ≤ Module.finrank ℝ (SmoothCore Ω) :=
    LinearMap.finrank_le_finrank_of_injective (Submodule.inclusion_injective hW)
  rw [hdim] at hle
  exact Nat.not_succ_le_self _ hle
end DirichletBridge
