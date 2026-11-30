-- Prove2me | solution 1 for GlobalTheory.WeightOrderLemmas.fock_ideal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:59:14.822907+00:00
-- url     : https://prove2.me/submissions/ac4d103d-f228-4fab-9cdc-31b61c45ad21

import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LetAct
import Definitions.hex_05.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_WeightVariableFormula
import Theorems.hex_23.hex_25.Thm_GlobalTheory_WeightOrderLemmas_fock_qf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WeightOrderLemmas
open MvPolynomial
open scoped MonomialOrder
variable {σ ι κ : Type} [Fintype σ] [Fintype ι] [Fintype κ] (x y : ι → κ → σ)
variable {K : Type} [Field K]
namespace GlobalTheory.WeightOrderLemmas
theorem _root_.solution {f h : MvPolynomial σ K} (hf : f ∈ Ideal.span (Set.range (qf x y K)))
    (hh : ∀ i, lp x y i h = 0) : fock σ K f h = 0 := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hf
  rw [map_sum, LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun i _ => by rw [fock_qf, hh, map_zero]
end GlobalTheory.WeightOrderLemmas
