-- Prove2me | solution 1 for PolyaBridge.CoreMinmax.core_formMinmax_le_of_trial_energy_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:34:32.007253+00:00
-- url     : https://prove2.me/submissions/51988565-dcb4-4b3e-981a-2346186aac62

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_7c.hex_02.Thm_PolyaBridge_CoreMinmax_exists_core_trial_form_rayleigh_bound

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
    {n : ℕ} (u : Fin n → V) (hu : LinearIndependent ℝ u)
    {A C : ℝ} (hAC : A < C) (hC : 0 ≤ C)
    (hA : ∀ c : Fin n → ℝ,
      B (synthesis u c) (synthesis u c) ≤ A * ‖J (synthesis u c)‖ ^ 2) :
    formMinmaxOn B J S n ≤ ENNReal.ofReal C := by
  obtain ⟨W, hWS, hWdim, hWBound⟩ :=
    exists_core_trial_form_rayleigh_bound B J hJ S hS u hu hAC hC hA
  calc
    formMinmaxOn B J S n ≤
        ⨆ (x : V) (_ : x ∈ W) (_ : x ≠ 0), formRayleigh B J x :=
      iInf_le_of_le W (iInf_le_of_le hWS (iInf_le_of_le hWdim le_rfl))
    _ ≤ ENNReal.ofReal C :=
      iSup_le fun x => iSup_le fun hx => iSup_le fun _ => hWBound x hx
end PolyaBridge.CoreMinmax
