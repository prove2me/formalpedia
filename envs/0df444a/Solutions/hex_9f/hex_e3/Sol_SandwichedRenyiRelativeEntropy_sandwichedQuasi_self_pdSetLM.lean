-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.sandwichedQuasi_self_pdSetLM
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:31:03.339221+00:00
-- url     : https://prove2.me/submissions/5ae5633d-12bb-4ea8-9480-56beb869e0da

import Definitions.hex_97.hex_13.Def_Quantum_QuantumEntropy_Common_PositiveDefiniteTensor
import Definitions.hex_a6.hex_5f.Def_Quantum_QuantumEntropy_Common_TracePositiveDefinite
import Definitions.hex_e7.hex_c3.Def_Quantum_QuantumEntropy_SandwichedRenyi_JointConvexityLinear
import Definitions.hex_7e.hex_7a.Def_Quantum_QuantumEntropy_SandwichedRenyi_PositiveDefiniteLinear
import Theorems.hex_32.hex_22.Thm_SandwichedRenyiRelativeEntropy_pdSetLM_strictPositivity_certificate
import Theorems.hex_86.hex_e4.Thm_SandwichedRenyiRelativeEntropy_sandwichedQuasi_eq_direct


set_option autoImplicit true
open QuantumState
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy
open MeasureTheory QuantumChannel TensorProduct GeneralizedPerspectiveFunction
universe u₅
variable {ℋ : Type u₅} [Qudit ℋ] [Nontrivial ℋ]
omit [Nontrivial ℋ]
namespace SandwichedRenyiRelativeEntropy
theorem _root_.solution
    {α : ℝ} (hα_ne : α ≠ 0) {τ : L ℋ} (hτ : τ ∈ pdSetLM (ℋ := ℋ)) :
    sandwichedQuasi α τ τ = Tr τ := by
  have hτ_strict := (pdSetLM_strictPositivity_certificate τ).1 hτ
  have hτ_nn : (0 : L ℋ) ≤ τ := hτ_strict.nonneg
  have hτ_unit : IsUnit τ := hτ_strict.isUnit
  set β : ℝ := (1 - α) / (2 * α) with hβ_def
  have hexp1 : β + 1 + β = 1 / α := by rw [hβ_def]; field_simp; ring
  -- τ^β · τ · τ^β = τ^(1/α)
  have h_middle : CFC.rpow τ β * τ * CFC.rpow τ β = CFC.rpow τ (1 / α) := by
    have h_τ1 : τ = CFC.rpow τ 1 := (CFC.rpow_one τ hτ_nn).symm
    calc CFC.rpow τ β * τ * CFC.rpow τ β
        = CFC.rpow τ β * CFC.rpow τ 1 * CFC.rpow τ β := by rw [← h_τ1]
      _ = CFC.rpow τ (β + 1) * CFC.rpow τ β := by
          exact congrArg (fun P : L ℋ => P * CFC.rpow τ β)
            (CFC.rpow_add hτ_unit).symm
      _ = CFC.rpow τ (β + 1 + β) := by
          exact (CFC.rpow_add hτ_unit).symm
      _ = CFC.rpow τ (1 / α) := by rw [hexp1]
  -- (τ^(1/α))^α = τ
  have h_outer : CFC.rpow (CFC.rpow τ (1 / α)) α = τ := by
    have h1α_ne : (1 / α : ℝ) ≠ 0 := one_div_ne_zero hα_ne
    calc CFC.rpow (CFC.rpow τ (1 / α)) α
        = CFC.rpow τ ((1 / α) * α) :=
          CFC.rpow_rpow τ (1 / α) α h1α_ne (hτ_unit.isStrictlyPositive hτ_nn)
      _ = CFC.rpow τ 1 := by rw [show (1 / α) * α = 1 from by field_simp]
      _ = τ := CFC.rpow_one τ hτ_nn
  rw [sandwichedQuasi_eq_direct, h_middle, h_outer]
end SandwichedRenyiRelativeEntropy
