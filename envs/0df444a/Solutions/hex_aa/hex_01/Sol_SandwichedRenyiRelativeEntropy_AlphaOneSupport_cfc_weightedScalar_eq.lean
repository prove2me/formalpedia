-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.AlphaOneSupport.cfc_weightedScalar_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:51:08.642429+00:00
-- url     : https://prove2.me/submissions/7746780f-2fcc-4ffa-b786-55a50d39be63

import Definitions.hex_5b.hex_e2.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupport
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_c6.hex_78.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportResiduals
import Theorems.hex_6d.hex_fb.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_weightedScalar_eq
section
section EigenvectorTransport
open QuantumState
private lemma spectrum_real_finite_clm_support {ℋ : Type*} [Qudit ℋ]
    (T : B ℋ) : Set.Finite (spectrum ℝ T) := by
  letI : IsScalarTower ℝ ℂ (B ℋ) := RestrictScalars.isScalarTower ℝ ℂ (B ℋ)
  rw [← spectrum.preimage_algebraMap ℂ (R := ℝ), ContinuousLinearMap.spectrum_eq]
  exact (Module.End.finite_spectrum (T : L ℋ)).preimage
    (fun _ _ _ _ h => RCLike.ofReal_injective h)
end EigenvectorTransport
section RepresentationSupport
open QuantumState SandwichedRenyiRelativeEntropy
open scoped ComplexOrder NNReal Topology
universe uDef
variable {ℋ : Type uDef} [Qudit ℋ]
end RepresentationSupport
open QuantumState QuantumChannel GeneralizedPerspectiveFunction MeasureTheory
open scoped ComplexOrder NNReal Topology UniformConvergence
namespace SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]
end SandwichedRenyiRelativeEntropy.AlphaOneSupport
end

set_option autoImplicit true
open QuantumState QuantumChannel GeneralizedPerspectiveFunction MeasureTheory
open scoped ComplexOrder NNReal Topology UniformConvergence
open SandwichedRenyiRelativeEntropy SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]
omit [Nontrivial H]
namespace SandwichedRenyiRelativeEntropy.AlphaOneSupport
theorem _root_.solution {K : B H} (hK : 0 ≤ K) {s : ℝ} (hs : 0 < s) :
    cfc (weightedScalar s) K = CFC.rpow K s * CFC.log K := by
  rw [CFC.rpow_eq_pow, CFC.rpow_eq_cfc_real hK]
  change _ = cfc (fun x : ℝ => x ^ s) K * cfc Real.log K
  rw [← cfc_mul (fun x : ℝ => x ^ s) Real.log K
    ((spectrum_real_finite_clm_support K).continuousOn _)
    ((spectrum_real_finite_clm_support K).continuousOn _)]
  apply cfc_congr
  intro x hx
  exact weightedScalar_eq (spectrum_nonneg_of_nonneg hK hx) hs
end SandwichedRenyiRelativeEntropy.AlphaOneSupport
