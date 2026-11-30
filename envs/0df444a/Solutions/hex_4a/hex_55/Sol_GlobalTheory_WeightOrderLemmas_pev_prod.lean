-- Prove2me | solution 1 for GlobalTheory.WeightOrderLemmas.pev_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:34:17.892214+00:00
-- url     : https://prove2.me/submissions/8e1f2630-e96b-49d1-832d-1a53310f5b9f

import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LetAct
import Definitions.hex_05.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_WeightVariableFormula
import Theorems.hex_79.hex_a6.Thm_GlobalTheory_WeightOrderLemmas_pev_self
import Theorems.hex_33.hex_a7.Thm_GlobalTheory_WeightOrderLemmas_pev_ne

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
open Formalism.GradedWeylDivisibility
variable {K : Type} [Field K] {S : Type} [Fintype S] [DecidableEq S] {n : ℕ}
namespace GlobalTheory.WeightOrderLemmas
theorem _root_.solution (t : S) (z : S × (Fin n × Fin n) → K) (f : S → MvPolynomial (Fin n × Fin n) K) :
    pev t z (∏ s, blockEmb K s (f s)) = (∏ s ∈ Finset.univ.erase t, eval (fun v => z (s, v)) (f s)) • f t := by
  rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ t), pev_self, smul_eq_C_mul, map_prod, mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun s hs => pev_ne (Finset.ne_of_mem_erase hs) _ _
end GlobalTheory.WeightOrderLemmas
