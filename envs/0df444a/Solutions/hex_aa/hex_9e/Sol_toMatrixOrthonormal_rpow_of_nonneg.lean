-- Prove2me | solution 1 for toMatrixOrthonormal_rpow_of_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:44:14.655595+00:00
-- url     : https://prove2.me/submissions/b4289e76-2e4e-4b8e-8c55-17afd6191cb4

import Definitions.hex_dd.hex_8f.Def_Quantum_QuantumMechanics_QuantumChannelCore
import Definitions.hex_0b.hex_06.Def_Quantum_QuantumMechanics_OperatorInstancesProbe
import Mathlib.Analysis.CStarAlgebra.Matrix
import Definitions.hex_5f.hex_b4.Def_Quantum_QuantumEntropy_YoungInequalityLinear

set_option autoImplicit true
open QuantumState
open scoped ComplexOrder
open scoped MatrixOrder
open scoped Matrix.Norms.L2Operator
universe u
attribute [local instance] matrixStarRingOfRing
attribute [local instance] matrixNonnegSpectrumClassOfRing
theorem _root_.solution {ℋ : Type u} [Qudit ℋ]
    (b : OrthonormalBasis (Fin (Module.finrank ℂ ℋ)) ℂ ℋ)
    (X : L ℋ) (hX : 0 ≤ X) (p : ℝ) :
    LinearMap.toMatrixOrthonormal b (CFC.rpow X p) =
      CFC.rpow (LinearMap.toMatrixOrthonormal b X) p := by
  haveI : IsScalarTower ℝ ℂ (L ℋ) := RestrictScalars.isScalarTower ℝ ℂ (L ℋ)
  let φ := LinearMap.toMatrixOrthonormal b
  have hfin : Set.Finite (spectrum ℝ X) := by
    rw [← spectrum.preimage_algebraMap ℂ (R := ℝ)]
    exact (Module.End.finite_spectrum X).preimage
      (fun _ _ _ _ h => RCLike.ofReal_injective h)
  have hf := hfin.continuousOn (f := fun x : ℝ => x ^ p)
  have hφX : 0 ≤ φ X := map_nonneg φ hX
  change φ (CFC.rpow X p) = CFC.rpow (φ X) p
  rw [CFC.rpow_eq_pow, CFC.rpow_eq_pow,
    CFC.rpow_eq_cfc_real (a := X) (y := p) (ha := hX),
    CFC.rpow_eq_cfc_real (a := φ X) (y := p) (ha := hφX)]
  exact StarAlgHomClass.map_cfc (R := ℝ) φ _ X hf
    (StarAlgEquiv.isometry φ).continuous (IsSelfAdjoint.of_nonneg hX)
    (IsSelfAdjoint.of_nonneg hφX)
