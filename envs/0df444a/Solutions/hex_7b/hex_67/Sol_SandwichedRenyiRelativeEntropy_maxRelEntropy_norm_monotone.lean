-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.maxRelEntropy_norm_monotone
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:45:17.675919+00:00
-- url     : https://prove2.me/submissions/7cd68d5b-e6ce-4a93-bd22-3589e09c538e

import Definitions.hex_c8.hex_a6.Def_Quantum_QuantumEntropy_SandwichedRenyi_MaxRelativeEntropy_Defs
import Definitions.hex_80.hex_d8.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_Monotonicity
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_6f.hex_8a.Def_Quantum_QuantumEntropy_SandwichedRenyi_MaxRelativeEntropy_Monotonicity
import Theorems.hex_b3.hex_ef.Thm_SandwichedRenyiRelativeEntropy_maxRelEntropyNN_eq_log_norm
import Theorems.hex_16.hex_fa.Thm_SandwichedRenyiRelativeEntropy_maxRelEntropyNN_monotone
import Theorems.hex_a0.hex_a8.Thm_SandwichedRenyiRelativeEntropy_supportLE_map_of_cptp


set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory TensorProduct
open scoped ComplexOrder NNReal Topology
universe u
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
namespace SandwichedRenyiRelativeEntropy
theorem _root_.solution
    {𝒦 : Type u} [Qudit 𝒦] [Nontrivial 𝒦]
    (Φ : CPTP ℋ 𝒦)
    {ρ σ : L ℋ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ)
    (hsupp : SupportLE ρ σ) :
    Real.log ‖CFC.rpow (Φ.toFun σ) (-(1/2)) *
      Φ.toFun ρ *
      CFC.rpow (Φ.toFun σ) (-(1/2))‖
      ≤ Real.log ‖CFC.rpow σ (-(1/2)) * ρ * CFC.rpow σ (-(1/2))‖ := by
  have hΦρ : 0 ≤ Φ.toFun ρ := map_nonneg Φ.toCompletelyPositiveMap hρ
  have hΦσ : 0 ≤ Φ.toFun σ := map_nonneg Φ.toCompletelyPositiveMap hσ
  have hΦsupp := supportLE_map_of_cptp Φ hρ hσ hsupp
  have hmono := maxRelEntropyNN_monotone Φ hρ hσ
  rw [maxRelEntropyNN_eq_log_norm hΦsupp, maxRelEntropyNN_eq_log_norm hsupp,
    EReal.coe_le_coe_iff] at hmono
  exact hmono
end SandwichedRenyiRelativeEntropy
