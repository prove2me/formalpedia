-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.tendsto_sandwichedRenyiDiv_umegakiNorm_of_pd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:48:41.802125+00:00
-- url     : https://prove2.me/submissions/8b2a2cb5-6b53-47a2-b034-75f1e8f73e5b

import Definitions.hex_b0.hex_b1.Def_Quantum_QuantumMechanics_QuantumState
import Definitions.hex_1d.hex_ed.Def_Quantum_QuantumMechanics_OperatorNotation
import Definitions.hex_0f.hex_95.Def_Quantum_QuantumMechanics_OperatorInstances
import Definitions.hex_42.hex_dd.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneCore
import Definitions.hex_80.hex_d8.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_Monotonicity
import Definitions.hex_bf.hex_e8.Def_Quantum_QuantumEntropy_SandwichedRenyi_DefinitionCore
import Definitions.hex_a6.hex_5f.Def_Quantum_QuantumEntropy_Common_TracePositiveDefinite
import Definitions.hex_d8.hex_cc.Def_Quantum_QuantumEntropy_Common_PositiveDefiniteSet
import Definitions.hex_e9.hex_28.Def_Quantum_QuantumEntropy_SandwichedRenyi_Umegaki_AlphaOneLinear
import Definitions.hex_50.hex_45.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneLimit
import Theorems.hex_88.hex_66.Thm_SandwichedRenyiRelativeEntropy_hasDerivAt_sandwichedQuasi_re_one
import Theorems.hex_67.hex_a3.Thm_SandwichedRenyiRelativeEntropy_nonneg_of_pdSetLM
import Theorems.hex_a8.hex_f5.Thm_SandwichedRenyiRelativeEntropy_sandwichedQuasi_one_re
import Theorems.hex_56.hex_c6.Thm_SandwichedRenyiRelativeEntropy_sandwichedQuasi_re_ne_zero_of_pdSetLM
import Theorems.hex_11.hex_8e.Thm_SandwichedRenyiRelativeEntropy_trace_re_pos_of_pdSetLM
import Theorems.hex_2b.hex_40.Thm_SandwichedRenyiRelativeEntropy_umegakiNorm_eq_toContinuousLinearMap


set_option autoImplicit true
open QuantumState QuantumChannel GeneralizedPerspectiveFunction
open scoped ComplexOrder Topology
open SandwichedRenyiRelativeEntropy
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]
namespace SandwichedRenyiRelativeEntropy
theorem _root_.solution {ρ σ : L H}
    (hρ : ρ ∈ pdSetLM) (hσ : σ ∈ pdSetLM) :
    Filter.Tendsto (fun α => sandwichedRenyiDiv α ρ σ) (𝓝[≠] (1 : ℝ))
      (𝓝 (umegakiNorm ρ σ)) := by
  have hTr : 0 < (Tr ρ).re := trace_re_pos_of_pdSetLM hρ
  have hQ1 : (sandwichedQuasi 1 ρ σ).re = (Tr ρ).re :=
    sandwichedQuasi_one_re ρ.toContinuousLinearMap σ.toContinuousLinearMap
      (show 0 ≤ σ.toContinuousLinearMap from nonneg_of_pdSetLM hσ)
      (show 0 ≤ ρ.toContinuousLinearMap from nonneg_of_pdSetLM hρ)
  have hQ1ne : (sandwichedQuasi 1 ρ σ).re ≠ 0 := hQ1 ▸ ne_of_gt hTr
  have hd : HasDerivAt (fun α => Real.log (sandwichedQuasi α ρ σ).re)
      (umegakiNorm ρ σ) 1 := by
    convert (hasDerivAt_sandwichedQuasi_re_one hρ hσ).log hQ1ne using 1
    rw [hQ1, umegakiNorm_eq_toContinuousLinearMap]
  refine hd.tendsto_slope.congr' ?_
  have hαpos : ∀ᶠ α : ℝ in 𝓝[≠] (1 : ℝ), 0 < α :=
    (eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hαpos] with α hα
  have hQne := sandwichedQuasi_re_ne_zero_of_pdSetLM hα hρ hσ
  rw [slope_def_field, hQ1, sandwichedRenyiDiv, Real.log_div hQne (ne_of_gt hTr)]
  ring
end SandwichedRenyiRelativeEntropy
