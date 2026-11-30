-- Prove2me | solution 1 for DirichletBridge.dirichletEigenvalue_eq_spectral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:43:17.786764+00:00
-- url     : https://prove2.me/submissions/0a191425-3558-4eb2-9c6c-0dd9a74c8695

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_e5.hex_d1.Thm_DirichletBridge_inclusion_injective
public import Theorems.hex_9b.hex_88.Thm_DirichletBridge_inclusion_dense
public import Theorems.hex_f7.hex_89.Thm_DirichletBridge_energyForm_symmetric
public import Theorems.hex_9d.hex_74.Thm_DirichletBridge_dirichletEigenvalue_eq_sobolevEigenvalue
public import Theorems.hex_48.hex_23.Thm_DirichletBridge_sobolevEigenvalue_eq_domainFormMinmax
public import Theorems.hex_a3.hex_2f.Thm_DirichletBridge_domainL2_infinite
public import Theorems.hex_1e.hex_86.Thm_PolyaBridge_SpectralMinmax_form_minmax_eq_inverse_spectral
public import Theorems.hex_58.hex_53.Thm_DirichletBridge_inclusion_compact_of_bounded
public import Theorems.hex_ee.hex_fe.Thm_DirichletBridge_spectralDirichletEigenvalue_eq_inverse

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
open DirichletBridge
open MeasureTheory Set Real
open scoped InnerProductSpace
namespace DirichletBridge
theorem _root_.solution (Ω : Set ℂ) (hopen : IsOpen Ω)
    (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω) {j : ℕ} (hj : 1 ≤ j) :
    dirichletEigenvalue Ω j = ENNReal.ofReal (spectralDirichletEigenvalue Ω hbdd j) := by
  rw [dirichletEigenvalue_eq_sobolevEigenvalue Ω hj,
    sobolevEigenvalue_eq_domainFormMinmax Ω hopen.measurableSet,
    spectralDirichletEigenvalue_eq_inverse Ω hbdd hj]
  exact PolyaBridge.SpectralMinmax.form_minmax_eq_inverse_spectral
    (inclusion Ω) (inclusion_injective Ω hopen.measurableSet) (inclusion_dense Ω hopen)
    (inclusion_compact_of_bounded Ω hopen hbdd) (energyForm Ω)
    (energyForm_coercive Ω hbdd) (energyForm_symmetric Ω)
    (domainL2_infinite Ω hopen hne) (by omega)
end DirichletBridge
