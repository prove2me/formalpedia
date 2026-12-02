-- Prove2me | solution 1 for QuantumChannel.positive_full_spectral_outer_product
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:45:50.947226+00:00
-- url     : https://prove2.me/submissions/c1ec3f44-e1c3-46b3-ab91-f0479d0fdbc2

import Definitions.hex_41.hex_6a.Def_Quantum_QuantumMechanics_Channel_TensorModel
import Definitions.hex_4a.hex_85.Def_Quantum_QuantumMechanics_Channel_Representations

set_option autoImplicit true
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
open QuantumChannel
open QuantumState
open TensorProduct
universe u v w
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]
variable {ι : Type*} [DecidableEq ι] [Fintype ι]
namespace QuantumChannel
theorem _root_.solution
    {E : Type*} [Qudit E] (T : L E) (hT : 0 ≤ T) :
    let n := Module.finrank ℂ E
    let hTpos : T.IsPositive := (LinearMap.nonneg_iff_isPositive T).mp hT
    let hSym : T.IsSymmetric := hTpos.isSymmetric
    ∃ u : Fin n → E,
      T = ∑ i : Fin n, outer_product (u i) (u i) ∧
        ∀ i : Fin n, hSym.eigenvalues rfl i = 0 → u i = 0 := by
  classical
  dsimp
  let n := Module.finrank ℂ E
  let hTpos : T.IsPositive := (LinearMap.nonneg_iff_isPositive T).mp hT
  let hSym : T.IsSymmetric := hTpos.isSymmetric
  let u : Fin n → E :=
    fun i => ((hSym.eigenvalues rfl i).sqrt : ℂ) • hSym.eigenvectorBasis rfl i
  refine ⟨u, ?_, ?_⟩
  · ext x
    rw [show (∑ i : Fin n, outer_product (u i) (u i)) x =
        ∑ i : Fin n, inner ℂ (u i) x • u i by
      simp [outer_product_eq_rankOne]]
    have happly (i : Fin n) : (hSym.eigenvalues rfl i : ℂ) •
        hSym.eigenvectorBasis rfl i = T (hSym.eigenvectorBasis rfl i) :=
      (hSym.apply_eigenvectorBasis rfl i).symm
    simp_rw [u, inner_smul_left, smul_smul, mul_assoc, Complex.conj_ofReal,
      mul_comm (inner ℂ _ _), ← mul_assoc, ← Complex.ofReal_mul,
      ← Real.sqrt_mul (hTpos.nonneg_eigenvalues rfl _),
      Real.sqrt_mul_self (hTpos.nonneg_eigenvalues rfl _), mul_comm _ (inner ℂ _ _),
      ← smul_eq_mul, smul_assoc, happly, ← map_smul, ← map_sum,
      ← OrthonormalBasis.repr_apply_apply, OrthonormalBasis.sum_repr]
  · intro i hi
    simp [u, hi]
end QuantumChannel
