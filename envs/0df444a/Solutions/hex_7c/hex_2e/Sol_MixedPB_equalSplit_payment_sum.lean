-- Prove2me | solution 1 for MixedPB.equalSplit_payment_sum
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T09:50:00.379169+00:00
-- url     : https://prove2.me/submissions/2f36d525-9245-4586-b12e-9b872f80c2a6

import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased

set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace MixedPB
namespace PayLemma

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

/-- Double counting: summing a per-project quantity over each voter's approved
pre-selected projects counts every project once per supporter. -/
theorem sum_voters_approved (I : Instance n P) (P₀ : Finset P) (f : P → ℝ) :
    ∑ i, ∑ p ∈ P₀ ∩ I.approvals i, f p = ∑ p ∈ P₀, ((supporters I p).card : ℝ) * f p := by
  have h1 : ∀ i, ∑ p ∈ P₀ ∩ I.approvals i, f p =
      ∑ p ∈ P₀, if p ∈ I.approvals i then f p else 0 := by
    intro i
    rw [← Finset.sum_filter]
    congr 1
  simp_rw [h1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rfl

theorem card_supp_pos (I : Instance n P) (p : P) : (0 : ℝ) < (supporters I p).card := by
  exact_mod_cast Finset.card_pos.2 (I.support_nonempty p)

end PayLemma
end MixedPB

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (P₀ : Finset P) :
    ∑ i, equalSplitPayment I P₀ i = costSet I P₀ := by
  unfold equalSplitPayment
  rw [MixedPB.PayLemma.sum_voters_approved]
  unfold costSet
  apply Finset.sum_congr rfl
  intro p _
  have := MixedPB.PayLemma.card_supp_pos I p
  field_simp
