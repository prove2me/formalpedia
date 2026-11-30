-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ExtRobba.exists_mem_wittInt_eq_mul_p
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:26:04.84336+00:00
-- url     : https://prove2.me/submissions/15cd1205-b36e-45f9-b97f-9fcbba7960db

import Mathlib
import Definitions.hex_1c.hex_f2.Def_GroundTheory_PAdicHodge_ExtRobbaCohen
import Definitions.hex_75.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaGamma
import Theorems.hex_ec.hex_40.Thm_GroundTheory_PAdicHodge_ExtRobba_mem_wittInt_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ExtRobba
open IsLocalRing WittVector Ideal TensorProduct
variable (p : ℕ) [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
variable [CharP L p] [PerfectRing L p]
namespace GroundTheory.PAdicHodge.ExtRobba
theorem _root_.solution {w : WittVector p L} (hw : w ∈ wittInt p) (h0 : w.coeff 0 = 0) :
    ∃ v ∈ wittInt p, w = v * (p : WittVector p L) := by
  obtain ⟨v, hv⟩ := mem_span_singleton'.1 ((mem_span_p_iff_coeff_zero_eq_zero w).2 h0)
  refine ⟨v, ?_, hv.symm⟩
  rw [mem_wittInt_iff] at hw ⊢
  intro n
  have h1 := hw (n + 1)
  rw [← hv, mul_charP_coeff_succ, norm_pow] at h1
  exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hp.out.ne_zero).1 h1
end GroundTheory.PAdicHodge.ExtRobba
