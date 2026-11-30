-- Prove2me | solution 1 for DirichletBridge.sobolevEigenvalue_eq_domainFormMinmax
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:32:53.265254+00:00
-- url     : https://prove2.me/submissions/de1e3adb-ca96-4c9a-a2d0-34fd4226ff4b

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
noncomputable section
noncomputable section
open DirichletBridge
open scoped InnerProductSpace
namespace DirichletBridge
theorem _root_.solution (Ω : Set ℂ) (hΩ : MeasurableSet Ω)
    (j : ℕ) : sobolevEigenvalue Ω j =
      PolyaBridge.CoreMinmax.formMinmaxOn (energyForm Ω) (inclusion Ω) ⊤ j := by
  simp only [sobolevEigenvalue, PolyaBridge.CoreMinmax.formMinmaxOn,
    PolyaBridge.CoreMinmax.formRayleigh, norm_inclusion_eq_value Ω hΩ]
end DirichletBridge
