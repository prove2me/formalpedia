-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.pos_smul_one_pdSetLM
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:43:24.3697+00:00
-- url     : https://prove2.me/submissions/584c10ff-4a9b-451f-90e5-671687923408

import Definitions.hex_a6.hex_5f.Def_Quantum_QuantumEntropy_Common_TracePositiveDefinite
import Definitions.hex_38.hex_5a.Def_Quantum_QuantumEntropy_Common_PositiveDefinitePerturbation
import Theorems.hex_32.hex_22.Thm_SandwichedRenyiRelativeEntropy_pdSetLM_strictPositivity_certificate


set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory TensorProduct
open scoped ComplexOrder NNReal Topology
universe u
namespace SandwichedRenyiRelativeEntropy
theorem _root_.solution
    {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
    {ε : ℝ} (hε : 0 < ε) :
    ((ε : ℂ) • (1 : L ℋ)) ∈ pdSetLM (ℋ := ℋ) := by
  set τ : L ℋ := (ε : ℂ) • (1 : L ℋ) with hτ_def
  have hε_ne_complex : (ε : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hε
  have hε_nn_complex : (0 : ℂ) ≤ (ε : ℂ) := Complex.zero_le_real.mpr hε.le
  have h_isPos : τ.IsPositive :=
    LinearMap.isPositive_one.smul_of_nonneg hε_nn_complex
  have h_nn : (0 : L ℋ) ≤ τ :=
    (LinearMap.nonneg_iff_isPositive _).mpr h_isPos
  have h_unit : IsUnit τ := by
    refine ⟨⟨τ, ((ε : ℂ))⁻¹ • 1, ?_, ?_⟩, rfl⟩
    · rw [hτ_def, smul_mul_smul_comm, mul_inv_cancel₀ hε_ne_complex, mul_one, one_smul]
    · rw [hτ_def, smul_mul_smul_comm, inv_mul_cancel₀ hε_ne_complex, mul_one, one_smul]
  apply (pdSetLM_strictPositivity_certificate _).2
  exact h_unit.isStrictlyPositive h_nn
end SandwichedRenyiRelativeEntropy
