-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.sandwichedQuasi_re_ne_zero_of_pdSetLM
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:40:48.979158+00:00
-- url     : https://prove2.me/submissions/558c00d2-4589-42a2-ac1e-3b0f764aeb45

import Definitions.hex_21.hex_fd.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_ContinuityCore
import Definitions.hex_80.hex_d8.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_Monotonicity
import Theorems.hex_d9.hex_1d.Thm_SandwichedRenyiRelativeEntropy_isUnit_of_pdSetLM
import Theorems.hex_67.hex_a3.Thm_SandwichedRenyiRelativeEntropy_nonneg_of_pdSetLM
import Theorems.hex_1e.hex_15.Thm_SandwichedRenyiRelativeEntropy_sandwichedQuasi_re_eq_zero_iff


set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory TensorProduct
open scoped ComplexOrder NNReal Topology
universe u
namespace SandwichedRenyiRelativeEntropy
theorem _root_.solution
    {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
    {α : ℝ} (hα0 : 0 < α) {ρ σ : L ℋ}
    (hρ : ρ ∈ pdSetLM (ℋ := ℋ)) (hσ : σ ∈ pdSetLM (ℋ := ℋ)) :
    (sandwichedQuasi α ρ σ).re ≠ 0 := by
  have hrpow_unit : IsUnit (CFC.rpow σ ((1 - α) / (2 * α))) :=
    (isUnit_of_pdSetLM hσ).cfcRpow _ (nonneg_of_pdSetLM hσ)
  have hρ_unit : IsUnit ρ := isUnit_of_pdSetLM hρ
  intro hzero
  rw [sandwichedQuasi_re_eq_zero_iff (ρ := ρ) (σ := σ) hα0
    (nonneg_of_pdSetLM hρ)] at hzero
  exact (((hrpow_unit.mul hρ_unit).mul hrpow_unit).ne_zero) hzero
end SandwichedRenyiRelativeEntropy
