-- Prove2me | solution 1 for DirichletBridge.spectralDirichletEigenvalue_tendsto_atTop
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:44:22.221839+00:00
-- url     : https://prove2.me/submissions/1d3da347-d163-4278-8d55-23427ba42714

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_63.hex_b9.Thm_DirichletBridge_dirichletResolventZero_strictPositive
public import Theorems.hex_37.hex_5c.Thm_DirichletBridge_dirichletResolventZero_symmetric
public import Theorems.hex_a3.hex_2f.Thm_DirichletBridge_domainL2_infinite
public import Theorems.hex_0c.hex_b0.Thm_DirichletBridge_dirichletResolventZero_compact
public import Theorems.hex_ee.hex_fe.Thm_DirichletBridge_spectralDirichletEigenvalue_eq_inverse
public import Theorems.hex_c8.hex_87.Thm_PolyaBridge_SpectralDiscrete_reciprocal_spectralEigenvalue_tendsto_atTop

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open DirichletBridge
open MeasureTheory Set Filter
open scoped Topology
namespace DirichletBridge
theorem _root_.solution (Ω : Set ℂ) (hopen : IsOpen Ω)
    (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω) :
    Tendsto (spectralDirichletEigenvalue Ω hbdd) atTop atTop := by
  have h := PolyaBridge.SpectralDiscrete.reciprocal_spectralEigenvalue_tendsto_atTop
    (dirichletResolventZero_compact Ω hopen hbdd)
    (dirichletResolventZero_symmetric Ω hbdd)
    (dirichletResolventZero_strictPositive Ω hopen hbdd)
    (domainL2_infinite Ω hopen hne)
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with j hj
  exact (spectralDirichletEigenvalue_eq_inverse Ω hbdd hj).symm
end DirichletBridge
