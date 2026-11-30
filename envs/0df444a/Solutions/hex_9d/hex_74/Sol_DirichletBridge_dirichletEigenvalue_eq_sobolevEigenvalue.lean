-- Prove2me | solution 1 for DirichletBridge.dirichletEigenvalue_eq_sobolevEigenvalue
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:37:52.767713+00:00
-- url     : https://prove2.me/submissions/f95c18ce-876f-403d-80d7-91b34aace937

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_9c.hex_83.Thm_DirichletBridge_value_injective
public import Theorems.hex_99.hex_db.Thm_PolyaBridge_CoreMinmax_formMinmaxOn_eq_top_of_dense
public import Theorems.hex_dd.hex_7a.Thm_DirichletBridge_MinmaxTransport_eq_range_of_injective
public import Theorems.hex_10.hex_1b.Thm_DirichletBridge_coreToH01_injective
public import Theorems.hex_e9.hex_f1.Thm_DirichletBridge_formRayleigh_coreToH01

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
noncomputable section
open DirichletBridge
open MeasureTheory Set
open scoped InnerProductSpace
namespace DirichletBridge
theorem _root_.solution (Ω : Set ℂ) {j : ℕ} (hj : 1 ≤ j) :
    dirichletEigenvalue Ω j = sobolevEigenvalue Ω j := by
  have hSubtype := MinmaxTransport.eq_range_of_injective (testFunctions Ω).subtype
    Subtype.val_injective (fun u : SmoothCore Ω => rayleigh (u : ℂ → ℝ))
    rayleigh (fun _ => rfl) j
  have hCore := MinmaxTransport.eq_range_of_injective (coreToH01 Ω)
    (coreToH01_injective Ω) (fun u : SmoothCore Ω => rayleigh (u : ℂ → ℝ))
    (PolyaBridge.CoreMinmax.formRayleigh (energyForm Ω) (value Ω))
    (formRayleigh_coreToH01 Ω) j
  have hRange : ((coreToH01 Ω).range : Set (H01 Ω)) = Set.range (coreToH01 Ω) := rfl
  have hDense : Dense ((coreToH01 Ω).range : Set (H01 Ω)) := by
    rw [hRange]
    exact coreToH01_dense Ω
  have hDenseEq := PolyaBridge.CoreMinmax.formMinmaxOn_eq_top_of_dense
    (energyForm Ω) (value Ω) (value_injective Ω) (coreToH01 Ω).range hDense
    (Nat.lt_of_lt_of_le Nat.zero_lt_one hj)
  have hSource : MinmaxTransport.minmax (testFunctions Ω).subtype.range rayleigh j =
      dirichletEigenvalue Ω j := by
    rw [Submodule.range_subtype]
    rfl
  rw [hSource] at hSubtype
  change dirichletEigenvalue Ω j =
    MinmaxTransport.minmax ⊤
      (PolyaBridge.CoreMinmax.formRayleigh (energyForm Ω) (value Ω)) j
  rw [hSubtype, ← hCore]
  exact hDenseEq
end DirichletBridge
