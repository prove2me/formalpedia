-- Prove2me | solution 1 for PolyaBridge.CoreMinmax.exists_core_trial_form_rayleigh_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:32:17.918712+00:00
-- url     : https://prove2.me/submissions/06dc99c1-ce79-44b5-9853-50196c533b1d

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_23.hex_39.Thm_PolyaBridge_CoreMinmax_dense_core_families
public import Theorems.hex_1d.hex_44.Thm_PolyaBridge_CoreMinmax_eventually_trial_form_bound
public import Theorems.hex_8d.hex_27.Thm_PolyaBridge_CoreMinmax_formRayleigh_le_of_energy_bound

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
    ∃ W : Submodule ℝ V, W ≤ S ∧ Module.finrank ℝ W = n ∧
      ∀ x ∈ W, formRayleigh B J x ≤ ENNReal.ofReal C := by
  have hBound := eventually_trial_form_bound B J hJ u hu hAC hA
  obtain ⟨v, hvS, hv⟩ := (dense_core_families S hS n).inter_nhds_nonempty
    (hu.eventually.and hBound)
  refine ⟨Submodule.span ℝ (Set.range v), ?_, ?_, ?_⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hvS i (Set.mem_univ i)
  · rw [finrank_span_eq_card hv.1, Fintype.card_fin]
  · intro x hx
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx
    apply formRayleigh_le_of_energy_bound B J hC
    have hxc : synthesis v c = x := by simpa only [synthesis_apply] using hc
    simpa only [hxc] using hv.2 c
end PolyaBridge.CoreMinmax
