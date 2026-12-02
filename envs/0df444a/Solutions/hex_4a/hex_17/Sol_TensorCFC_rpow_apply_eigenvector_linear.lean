-- Prove2me | solution 1 for TensorCFC.rpow_apply_eigenvector_linear
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:52:37.580118+00:00
-- url     : https://prove2.me/submissions/82c38051-1980-47d4-aa0b-4992c5e7c5c0

import Definitions.hex_94.hex_06.Def_Quantum_QuantumMechanics_Channel_Equivalence
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.LinearAlgebra.Lagrange
import Definitions.hex_7c.hex_ec.Def_Quantum_QuantumEntropy_TensorCFCCore
import Theorems.hex_46.hex_e9.Thm_TensorCFC_tensorProduct_map_le_map_right
attribute [local gcongr] TensorCFC.tensorProduct_map_le_map_right

set_option autoImplicit true
open QuantumState QuantumChannel TensorProduct
open scoped NNReal Polynomial
open TensorCFC
universe u v
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]
namespace TensorCFC
theorem _root_.solution {ℋ : Type*} [Qudit ℋ]
    (T : L ℋ) (hT : 0 ≤ T) (p : ℝ) (v : ℋ) (μ : ℝ)
    (hv : T v = (algebraMap ℝ ℂ μ) • v) (hμ : μ ∈ spectrum ℝ T) :
    CFC.rpow T p v = (algebraMap ℝ ℂ (μ ^ p)) • v := by
  classical
  haveI : IsScalarTower ℝ ℂ (L ℋ) := RestrictScalars.isScalarTower ℝ ℂ (L ℋ)
  have hfin : Set.Finite (spectrum ℝ T) := by
    rw [← spectrum.preimage_algebraMap ℂ (R := ℝ)]
    exact (Module.End.finite_spectrum T).preimage
      (fun _ _ _ _ h => RCLike.ofReal_injective h)
  let S := hfin.toFinset
  let q := Lagrange.interpolate S id (fun x : ℝ => x ^ p)
  have hq : ∀ x ∈ S, q.eval x = x ^ p :=
    fun x hx => Lagrange.eval_interpolate_at_node _ Function.injective_id.injOn hx
  rw [CFC.rpow_eq_pow, CFC.rpow_eq_cfc_real (a := T) (y := p) (ha := hT)]
  have hcfc : cfc (fun x : ℝ => x ^ p) T = cfc q.eval T :=
    cfc_congr fun x hx => (hq x (hfin.mem_toFinset.mpr hx)).symm
  rw [hcfc, cfc_polynomial q T (IsSelfAdjoint.of_nonneg hT)]
  by_cases hv0 : v = 0
  · simp [hv0]
  have hev : Module.End.HasEigenvector T (algebraMap ℝ ℂ μ) v :=
    ⟨Module.End.mem_eigenspace_iff.mpr hv, hv0⟩
  have hqapply : Polynomial.aeval T q v =
      (Polynomial.aeval (algebraMap ℝ ℂ μ) q) • v := by
    have hpoly : Polynomial.aeval T q =
        Polynomial.aeval T (q.map (algebraMap ℝ ℂ)) := by
      exact Polynomial.aeval_eq_aeval_map (IsScalarTower.algebraMap_eq ℝ ℂ (L ℋ)) q T
    rw [hpoly, Module.End.aeval_apply_of_hasEigenvector hev]
    congr 1
    rw [Polynomial.eval_map_algebraMap, Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]
  rw [hqapply, Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval,
    hq μ (hfin.mem_toFinset.mpr hμ)]
end TensorCFC
