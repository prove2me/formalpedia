-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Tau.TraceIntegralityAlt.uniform_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:12:29.122669+00:00
-- url     : https://prove2.me/submissions/a03481f7-ee1c-4635-8610-39c7de45fe36

import Definitions.hex_99.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_LatticeVectorsBoundedBelow
import Definitions.hex_1c.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_MemIntegersOfMemIntAd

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
open NumberField Matrix IsDedekindDomain
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Tau
open Formalism.L2.SG.Pf.Tau.TraceIntegralityAlt
namespace Formalism.L2.SG.Pf.Tau.TraceIntegralityAlt
theorem _root_.solution {ι : Type} [Fintype ι] (P : ι → ℕ → Prop) (hP : ∀ i m k, P i m → P i (k * m))
    (h : ∀ i, ∃ m : ℕ, 1 ≤ m ∧ P i m) : ∃ m : ℕ, 1 ≤ m ∧ ∀ i, P i m := by
  classical
  choose m hm hmP using h
  refine ⟨∏ i, m i, Finset.one_le_prod' fun i _ => hm i, fun i => ?_⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  exact hP i _ _ (hmP i)
end Formalism.L2.SG.Pf.Tau.TraceIntegralityAlt
