-- Prove2me | solution 1 for LateralTheory.Q.SFewOfCut.pe_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:34:52.470341+00:00
-- url     : https://prove2.me/submissions/6f26ebe2-3ddc-4e09-baba-327de7845790

import Definitions.hex_e1.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LemmaKOfSteps
import Definitions.hex_bc.hex_75.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SFewOfCut
import Theorems.hex_f7.hex_a8.Thm_LateralTheory_Q_SFewOfCut_cast_dvd_of_not_dvd
import Theorems.hex_e8.hex_89.Thm_LateralTheory_Q_SFewOfCut_not_dvd_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace IsDedekindDomain UpperTheory.V.KL UpperTheory.V.ZK
open LateralTheory LateralTheory.Q LateralTheory.Q.SFewOfCut
namespace LateralTheory.Q.SFewOfCut
theorem _root_.solution (l c ν M E : ℕ) (hl : l.Prime) (hc : 1 ≤ c) (hM : M < l ^ c) (hE : E < M) :
    (pe (1 + l ^ c) M E : ZMod (l ^ ν)) ∣ (l : ZMod (l ^ ν)) ^ (M * (c + M)) := by
  have h1 : (pe (1 + l ^ c) M E : ZMod (l ^ ν)) ∣
      ∏ _j ∈ (Finset.range M).erase E, (l : ZMod (l ^ ν)) ^ (c + M) := by
    unfold pe
    rw [Int.cast_prod]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun j hj => cast_dvd_of_not_dvd l ν _ hl _ ?_
    rw [Finset.mem_erase, Finset.mem_range] at hj
    push_cast
    rcases lt_or_gt_of_ne hj.1 with h | h
    · exact not_dvd_sub l c M E j hl hc hM h hE
    · rw [dvd_sub_comm]
      exact not_dvd_sub l c M j E hl hc hM h hj.2
  refine h1.trans ?_
  rw [Finset.prod_const, ← pow_mul, mul_comm]
  refine pow_dvd_pow _ (Nat.mul_le_mul_right _ ?_)
  exact (Finset.card_erase_le).trans (Finset.card_range M).le
end LateralTheory.Q.SFewOfCut
