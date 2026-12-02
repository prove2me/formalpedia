-- Prove2me | solution 1 for TensorCFC.cfc_real_apply_eigenvector
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:44:19.258265+00:00
-- url     : https://prove2.me/submissions/91f9d47b-78ab-423e-b425-14158ce390e3

import Definitions.hex_94.hex_06.Def_Quantum_QuantumMechanics_Channel_Equivalence
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.LinearAlgebra.Lagrange
import Definitions.hex_7c.hex_ec.Def_Quantum_QuantumEntropy_TensorCFCCore
section
open QuantumState QuantumChannel TensorProduct
open scoped NNReal Polynomial
namespace TensorCFC
universe u v
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]
variable [Nontrivial ℋ₁] [Nontrivial ℋ₂]
private lemma spectrum_real_finite {ℋ : Type*} [Qudit ℋ]
    (T : B ℋ) : Set.Finite (spectrum ℝ T) := by
  letI : IsScalarTower ℝ ℂ (B ℋ) :=
    RestrictScalars.isScalarTower ℝ ℂ (B ℋ)
  rw [← spectrum.preimage_algebraMap ℂ (R := ℝ), ContinuousLinearMap.spectrum_eq]
  exact (Module.End.finite_spectrum (T : L ℋ)).preimage
    (fun _ _ _ _ h => RCLike.ofReal_injective h)
end TensorCFC
namespace TensorCFC
section
open QuantumState
open scoped ComplexOrder NNReal Topology
universe u
private lemma pow_apply_of_eigenvector
    {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
    {A : B ℋ} {v : ℋ} {c : ℂ} (hv : A v = c • v) :
    ∀ n : ℕ, (A ^ n) v = c ^ n • v
  | 0 => by rw [pow_zero, ContinuousLinearMap.one_apply, pow_zero, one_smul]
  | n + 1 => by
    rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hv, map_smul,
        pow_apply_of_eigenvector hv n, smul_smul]
    congr 1
    rw [← pow_succ']
end
end TensorCFC
namespace TensorCFC
section
open QuantumState
open scoped ComplexOrder NNReal Topology
universe u
private lemma aeval_apply_of_eigenvector_real
    {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
    {A : B ℋ} {v : ℋ} {c : ℝ} (hv : A v = ((c : ℝ) : ℂ) • v) (p : Polynomial ℝ) :
    (Polynomial.aeval A p) v = ((p.eval c : ℝ) : ℂ) • v := by
  induction p using Polynomial.induction_on with
  | C r =>
    rw [Polynomial.aeval_C, Polynomial.eval_C]
    rw [show ((algebraMap ℝ (B ℋ)) r : B ℋ) = ((r : ℝ) : ℂ) • (1 : B ℋ) from by
      rw [show ((r : ℝ) : ℂ) • (1 : B ℋ) = (algebraMap ℂ (B ℋ)) ((r : ℝ) : ℂ) from
        (Algebra.algebraMap_eq_smul_one ((r : ℝ) : ℂ)).symm]
      rfl]
    rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply]
  | add p q hp hq =>
    rw [map_add, Polynomial.eval_add, ContinuousLinearMap.add_apply, hp, hq,
        Complex.ofReal_add, add_smul]
  | monomial n r _ =>
    rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        Complex.ofReal_mul, Complex.ofReal_pow]
    rw [show ((algebraMap ℝ (B ℋ)) r : B ℋ) = ((r : ℝ) : ℂ) • (1 : B ℋ) from by
      rw [show ((r : ℝ) : ℂ) • (1 : B ℋ) = (algebraMap ℂ (B ℋ)) ((r : ℝ) : ℂ) from
        (Algebra.algebraMap_eq_smul_one ((r : ℝ) : ℂ)).symm]
      rfl]
    rw [smul_mul_assoc, one_mul, ContinuousLinearMap.smul_apply,
        pow_apply_of_eigenvector hv (n + 1), smul_smul]
end
end TensorCFC
namespace TensorCFC
section
open QuantumState
open scoped ComplexOrder NNReal Topology
universe u
end
end TensorCFC
namespace TensorCFC
section
open QuantumState
open scoped ComplexOrder NNReal Topology
universe u
end
end TensorCFC
namespace TensorCFC
section
open QuantumState
open scoped ComplexOrder NNReal Topology
universe u
end
end TensorCFC
namespace TensorCFC
section LinearMaps
universe u v
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]
attribute [local instance] tensorCFCInst tensorNSCInst
end LinearMaps
end TensorCFC
end

set_option autoImplicit true
open QuantumState QuantumChannel TensorProduct
open scoped NNReal Polynomial
open TensorCFC
open QuantumState
open scoped ComplexOrder NNReal Topology
universe u
namespace TensorCFC
theorem _root_.solution
    {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
    {A : B ℋ} (hA : IsSelfAdjoint A) (f : ℝ → ℝ)
    {v : ℋ} {μ : ℝ} (hv : A v = (μ : ℂ) • v) (hμ : μ ∈ spectrum ℝ A) :
    cfc f A v = ((f μ : ℝ) : ℂ) • v := by
  classical
  set S : Finset ℝ := (TensorCFC.spectrum_real_finite A).toFinset with hS
  set q : Polynomial ℝ := Lagrange.interpolate S id f with hq
  have hInj : Set.InjOn (id : ℝ → ℝ) (S : Set ℝ) := Function.injective_id.injOn
  have hEvalNode : ∀ x ∈ S, q.eval x = f x := by
    intro x hx
    have := Lagrange.eval_interpolate_at_node (r := f) (v := id) hInj hx
    exact this
  have hEqOn : (spectrum ℝ A).EqOn f (fun x => q.eval x) := by
    intro x hx
    have hxS : x ∈ S := by rw [hS, Set.Finite.mem_toFinset]; exact hx
    exact (hEvalNode x hxS).symm
  have h1 : cfc f A = cfc (fun x => q.eval x) A := cfc_congr hEqOn
  have h2 : cfc (fun x => q.eval x) A = Polynomial.aeval A q := cfc_polynomial q A
  have hμS : μ ∈ S := by rw [hS, Set.Finite.mem_toFinset]; exact hμ
  rw [h1, h2, aeval_apply_of_eigenvector_real hv q, hEvalNode μ hμS]
end TensorCFC
