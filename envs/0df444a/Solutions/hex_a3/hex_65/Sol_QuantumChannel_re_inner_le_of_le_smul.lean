-- Prove2me | solution 1 for QuantumChannel.re_inner_le_of_le_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:56:09.741157+00:00
-- url     : https://prove2.me/submissions/1719ffac-c9d4-4df3-97d3-02ebded17668

import Definitions.hex_b0.hex_b1.Def_Quantum_QuantumMechanics_QuantumState
import Definitions.hex_0f.hex_95.Def_Quantum_QuantumMechanics_OperatorInstances
import Definitions.hex_32.hex_96.Def_Quantum_QuantumMechanics_OperatorBridge

set_option autoImplicit true
open QuantumChannel
open QuantumState
open scoped ComplexOrder NNReal Topology
universe u
variable {ℋ : Type u} [Qudit ℋ]
namespace QuantumChannel
theorem _root_.solution {ρ σ : L ℋ} {lam : ℝ}
    (h : ρ ≤ (lam : ℂ) • σ) (x : ℋ) :
    RCLike.re (inner ℂ (ρ x) x) ≤ lam * RCLike.re (inner ℂ (σ x) x) := by
  rw [LinearMap.le_def] at h
  obtain ⟨_, h2⟩ := h
  have hx := h2 x
  change 0 ≤ RCLike.re (inner ℂ (((lam : ℂ) • σ - ρ) x) x) at hx
  have heq : ((lam : ℂ) • σ - ρ) x = (lam : ℂ) • σ x - ρ x := by
    rfl
  rw [heq, inner_sub_left, inner_smul_left, Complex.conj_ofReal, map_sub] at hx
  have hre : RCLike.re ((lam : ℂ) * inner ℂ (σ x) x) = lam * RCLike.re (inner ℂ (σ x)
    x) := by
    change (((lam : ℂ) * inner ℂ (σ x) x)).re = _
    rw [Complex.re_ofReal_mul]; rfl
  rw [hre] at hx
  linarith
end QuantumChannel
