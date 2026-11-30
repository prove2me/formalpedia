-- Prove2me | solution 1 for PolyaBridge.CoreMinmax.formRayleigh_le_of_energy_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:04:07.656877+00:00
-- url     : https://prove2.me/submissions/d15d226a-a931-4988-94e5-b12e5157cf83

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral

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
    (J : V →L[ℝ] H) {v : V} {C : ℝ} (hC : 0 ≤ C)
    (hBound : B v v ≤ C * ‖J v‖ ^ 2) :
    formRayleigh B J v ≤ ENNReal.ofReal C := by
  apply ENNReal.div_le_of_le_mul
  rw [← ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal hBound
end PolyaBridge.CoreMinmax
