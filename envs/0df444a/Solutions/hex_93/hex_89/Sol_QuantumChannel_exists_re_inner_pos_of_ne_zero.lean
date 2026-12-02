-- Prove2me | solution 1 for QuantumChannel.exists_re_inner_pos_of_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:56:25.738168+00:00
-- url     : https://prove2.me/submissions/2344a09b-841c-4098-a9d1-2dadf5617b1d

import Definitions.hex_b0.hex_b1.Def_Quantum_QuantumMechanics_QuantumState
import Definitions.hex_0f.hex_95.Def_Quantum_QuantumMechanics_OperatorInstances
import Definitions.hex_32.hex_96.Def_Quantum_QuantumMechanics_OperatorBridge
import Theorems.hex_6a.hex_db.Thm_QuantumChannel_nonneg_apply_eq_zero_of_inner_self_eq_zero

set_option autoImplicit true
open QuantumChannel
open QuantumState
open scoped ComplexOrder NNReal Topology
universe u
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
namespace QuantumChannel
theorem _root_.solution {ρ : L ℋ} (hρ : 0 ≤ ρ) (hρ0 : ρ ≠ 0) :
    ∃ x, 0 < RCLike.re (inner ℂ (ρ x) x) := by
  by_contra h
  push_neg at h
  apply hρ0
  have hρ_pos : ρ.IsPositive := (LinearMap.nonneg_iff_isPositive ρ).mp hρ
  ext x
  have hle : RCLike.re (inner ℂ (ρ x) x) ≤ 0 := h x
  have hge : 0 ≤ RCLike.re (inner ℂ (ρ x) x) := hρ_pos.2 x
  have heq : RCLike.re (inner ℂ (ρ x) x) = 0 := le_antisymm hle hge
  have hzero := QuantumChannel.nonneg_apply_eq_zero_of_inner_self_eq_zero hρ heq
  rw [LinearMap.zero_apply]; exact hzero
end QuantumChannel
