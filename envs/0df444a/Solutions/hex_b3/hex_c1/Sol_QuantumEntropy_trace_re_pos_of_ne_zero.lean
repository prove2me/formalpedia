-- Prove2me | solution 1 for QuantumEntropy.trace_re_pos_of_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:35:40.483924+00:00
-- url     : https://prove2.me/submissions/8da5a76f-04f1-43f8-9e68-adec9831d41e

import Definitions.hex_32.hex_96.Def_Quantum_QuantumMechanics_OperatorBridge
import Definitions.hex_10.hex_b8.Def_Quantum_QuantumEntropy_Common_TraceReCore

set_option autoImplicit true
open QuantumEntropy
open QuantumState
open scoped ComplexOrder NNReal Topology
universe u
variable {ℋ : Type u} [Qudit ℋ]
namespace QuantumEntropy
theorem _root_.solution
    {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ] {ρ : L ℋ} (hρ : 0 ≤ ρ) (hne : ρ ≠ 0) :
    0 < (Tr ρ).re := by
  have hρ_pos : ρ.IsPositive := (LinearMap.nonneg_iff_isPositive _).mp hρ
  have hρ_sym := hρ_pos.isSymmetric
  set n := Module.finrank ℂ ℋ with hn_def
  have hn : Module.finrank ℂ ℋ = n := rfl
  rw [show (Tr ρ).re = ∑ i, hρ_sym.eigenvalues hn i from
        hρ_sym.re_trace_eq_sum_eigenvalues hn]
  have h_eig_nn : ∀ i, 0 ≤ hρ_sym.eigenvalues hn i := fun i => hρ_pos.nonneg_eigenvalues hn i
  rcases eq_or_lt_of_le (Finset.sum_nonneg (fun i _ => h_eig_nn i)) with hsum | hsum
  · exfalso
    apply hne
    have h_all : ∀ i, hρ_sym.eigenvalues hn i = 0 := by
      intro i
      have hle : hρ_sym.eigenvalues hn i ≤ ∑ j, hρ_sym.eigenvalues hn j :=
        Finset.single_le_sum (f := fun j => hρ_sym.eigenvalues hn j)
          (fun j _ => h_eig_nn j) (Finset.mem_univ i)
      linarith [h_eig_nn i, hsum, hle]
    have h_apply : ∀ i, ρ (hρ_sym.eigenvectorBasis hn i) = 0 := by
      intro i
      rw [hρ_sym.apply_eigenvectorBasis hn i, h_all i]; simp
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.zero_apply]
    conv_lhs => rw [← (hρ_sym.eigenvectorBasis hn).sum_repr x]
    rw [map_sum]
    exact Finset.sum_eq_zero (fun i _ => by rw [LinearMap.map_smul, h_apply i, smul_zero])
  · exact hsum
end QuantumEntropy
