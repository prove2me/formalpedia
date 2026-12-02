-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.AlphaOneSupport.log_quasi_derivative_support
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:57:41.945155+00:00
-- url     : https://prove2.me/submissions/c80ce2cd-1736-43dc-bf8a-1c56ed2fac2e

import Definitions.hex_c0.hex_de.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportContinuity
import Definitions.hex_5a.hex_ee.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportCompression
import Definitions.hex_36.hex_00.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportLimit
import Theorems.hex_b3.hex_c1.Thm_QuantumEntropy_trace_re_pos_of_ne_zero
import Theorems.hex_a2.hex_ee.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_compression_domain
import Theorems.hex_ff.hex_43.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_compression_invariance
import Theorems.hex_44.hex_21.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_quasi_derivative_psd_pd
import Theorems.hex_67.hex_a3.Thm_SandwichedRenyiRelativeEntropy_nonneg_of_pdSetLM
import Theorems.hex_a8.hex_f5.Thm_SandwichedRenyiRelativeEntropy_sandwichedQuasi_one_re


set_option autoImplicit true
open QuantumState QuantumChannel GeneralizedPerspectiveFunction
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]
attribute [local instance] subspaceQudit
namespace SandwichedRenyiRelativeEntropy.AlphaOneSupport
theorem _root_.solution {ρ σ : L H} (hρ : 0 ≤ ρ) (hρ0 : ρ ≠ 0)
    (hσ : 0 ≤ σ) (hsupp : SupportLE ρ σ) :
    HasDerivAt (fun α => Real.log (sandwichedQuasi α ρ σ).re)
      (umegakiNorm ρ σ) 1 := by
  obtain ⟨hS, hρc, _, hσc⟩ := compression_domain hρ hρ0 hσ hsupp
  letI := hS
  obtain ⟨hTr, hQ, _, hU⟩ := compression_invariance hρ hσ hsupp
  have hQ1 : (sandwichedQuasi 1 (compress σ ρ) (compress σ σ)).re =
      (Tr (compress σ ρ)).re :=
    sandwichedQuasi_one_re (compress σ ρ).toContinuousLinearMap
      (compress σ σ).toContinuousLinearMap (nonneg_of_pdSetLM hσc) hρc
  have hpos : 0 < (Tr (compress σ ρ)).re := by
    rw [hTr]
    exact QuantumEntropy.trace_re_pos_of_ne_zero hρ hρ0
  have hd : HasDerivAt
      (fun α => Real.log (sandwichedQuasi α (compress σ ρ) (compress σ σ)).re)
      (umegakiNorm (compress σ ρ) (compress σ σ)) 1 := by
    convert (quasi_derivative_psd_pd hρc hσc).log (hQ1 ▸ ne_of_gt hpos) using 1
    rw [hQ1]
    rfl
  rw [hU] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)] with α hα
  exact congrArg (fun z : ℂ => Real.log z.re) (hQ α hα).symm
end SandwichedRenyiRelativeEntropy.AlphaOneSupport
