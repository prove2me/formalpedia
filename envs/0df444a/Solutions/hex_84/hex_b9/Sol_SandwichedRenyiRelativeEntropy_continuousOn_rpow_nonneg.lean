-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.continuousOn_rpow_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T01:00:04.009088+00:00
-- url     : https://prove2.me/submissions/edccfd27-d238-40ba-8ed3-f84d4bb400f3

import Definitions.hex_73.hex_08.Def_Quantum_QuantumEntropy_Common_OperatorScalarTower
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Definitions.hex_58.hex_87.Def_Quantum_QuantumEntropy_Common_RpowContinuity

set_option autoImplicit true
open QuantumState
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy
universe u
namespace SandwichedRenyiRelativeEntropy
theorem _root_.solution
    {𝒦 : Type u} [Qudit 𝒦] [Nontrivial 𝒦] {p : ℝ} (hp : 0 ≤ p) :
    ContinuousOn (fun A : B 𝒦 => CFC.rpow A p)
      {A : B 𝒦 | (0 : B 𝒦) ≤ A} :=
  (continuousOn_id (s := {A : B 𝒦 | (0 : B 𝒦) ≤ A}))
    |>.cfc_nnreal_of_mem_nhdsSet (s := Set.univ) (f := (· ^ p)) Filter.univ_mem
      (ha' := fun _ hA => hA) (hf := (NNReal.continuous_rpow_const hp).continuousOn)
end SandwichedRenyiRelativeEntropy
