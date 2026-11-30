-- Prove2me | solution 1 for DirichletBridge.inclusion_eq_zero_imp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:31:55.021908+00:00
-- url     : https://prove2.me/submissions/a129b7a3-03af-49a4-8e30-173a70e11134

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_74.hex_9c.Thm_DirichletBridge_value_eq_zero_imp
public import Theorems.hex_bc.hex_bd.Thm_DirichletBridge_inclusion_coeFn

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
open DirichletBridge
open MeasureTheory Set Topology
open scoped InnerProductSpace
namespace DirichletBridge
theorem _root_.solution (Ω : Set ℂ) (hΩ : MeasurableSet Ω)
    (u : H01 Ω) (hu : inclusion Ω u = 0) : u = 0 := by
  apply value_eq_zero_imp Ω u
  apply (Lp.eq_zero_iff_ae_eq_zero).2
  apply ae_of_ae_restrict_of_ae_restrict_compl Ω
  · have hzero : (inclusion Ω u : ℂ → ℝ) =ᵐ[volume.restrict Ω] 0 :=
      (Lp.eq_zero_iff_ae_eq_zero).1 hu
    exact (inclusion_coeFn Ω u).symm.trans hzero
  · have hzero : (restrictL2 Ωᶜ (value Ω u) : ℂ → ℝ) =ᵐ[volume.restrict Ωᶜ] 0 :=
      (Lp.eq_zero_iff_ae_eq_zero).1 (restrictL2_compl_value_zero Ω hΩ u)
    exact (restrictL2_coeFn Ωᶜ (value Ω u)).symm.trans hzero
end DirichletBridge
