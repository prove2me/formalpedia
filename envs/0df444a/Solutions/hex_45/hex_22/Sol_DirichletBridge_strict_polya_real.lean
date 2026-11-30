-- Prove2me | solution 1 for DirichletBridge.strict_polya_real
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:23:31.27736+00:00
-- url     : https://prove2.me/submissions/9a2dbef2-3ee6-44e2-a818-f5dc3b03e645

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_6f.hex_b9.Thm_strict_polya_variational
public import Theorems.hex_27.hex_4f.Thm_dirichletEigenvalue_lt_top


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open DirichletBridge
open MeasureTheory Set Real
namespace DirichletBridge
theorem _root_.solution (Ω : Set ℂ) (hopen : IsOpen Ω)
    (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω)
    (hsc : SimplyConnectedSpace Ω) (j : ℕ) (hj : 1 ≤ j) :
    4 * π * j < (volume Ω).toReal * variationalEigenvalue Ω j := by
  have hv := hbdd.measure_lt_top (μ := volume)
  have heig := dirichletEigenvalue_lt_top hopen hne j
  have h := strict_polya_variational Ω hopen hbdd hsc j hj
  rw [← ENNReal.ofReal_toReal hv.ne, ← ENNReal.ofReal_toReal heig.ne,
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at h
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mp h
end DirichletBridge
