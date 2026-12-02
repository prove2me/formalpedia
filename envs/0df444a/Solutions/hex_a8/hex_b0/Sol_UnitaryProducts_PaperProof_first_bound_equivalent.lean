-- Prove2me | solution 1 for UnitaryProducts.PaperProof.first_bound_equivalent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:48:09.668807+00:00
-- url     : https://prove2.me/submissions/9de275c8-bf6d-4564-ba6e-ed488fc2f1af

module
public import Definitions.hex_6a.hex_01.Def_UnitaryProducts_PaperProof_WalkCoefficients
public import Definitions.hex_b9.hex_35.Def_UnitaryProducts_PaperProof_ProductCoefficients
public import Theorems.hex_21.hex_4d.Thm_UnitaryProducts_PaperProof_scalar_edge_limits
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open Real Filter
open scoped Topology
open UnitaryProducts.Corrector
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
namespace UnitaryProducts.PaperProof
theorem _root_.solution :
    Asymptotics.IsEquivalent (𝓝[>] 0)
      (fun θ ↦ 2 * frameLip (2 * π - θ) * walkLogSlope (2 * π - θ) ^ 2)
      (fun θ ↦ 4 * π / θ ^ 4) := by
  obtain ⟨hκ, _, hN, _, _⟩ := scalar_edge_limits
  have hproduct := (hN.mul (hκ.pow 2)).const_mul 2
  have hconstant : 2 * (1 / (2 * π) * (2 * π) ^ 2) = 4 * π := by
    field_simp
    ring
  rw [hconstant] at hproduct
  have hlimit : Tendsto
      (fun θ ↦ (2 * frameLip (2 * π - θ) * walkLogSlope (2 * π - θ) ^ 2) * θ ^ 4)
      (𝓝[>] 0) (𝓝 (4 * π)) := by
    convert hproduct using 1
    exact funext fun θ ↦ by ring
  apply Asymptotics.isEquivalent_of_tendsto_one
  have hratio := hlimit.div_const (4 * π)
  rw [div_self (by positivity : 4 * π ≠ 0)] at hratio
  simpa only [Pi.div_def, div_div_eq_mul_div] using hratio
end UnitaryProducts.PaperProof
