-- Prove2me | solution 1 for P02_PairExchange
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T21:20:36.345494+00:00
-- url     : https://prove2.me/submissions/c68c79bf-e5b2-47d3-82c7-140ff654f2ef

import Definitions.hex_c7.hex_44.Def_P02_PairExchangeModel

namespace PairExchange
variable {α : Type} [DecidableEq α]

theorem offsetConstant (u : α → Int) (v : α → α → Int)
    (symm : ∀ i j, v i j = v j i)
    (exchange : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → v i k - v j k = u i - u j)
    (a b : α) (hab : a ≠ b) :
    ∀ i j, i ≠ j → offset u v i j = offset u v a b := by
  have os : ∀ i j, offset u v i j = offset u v j i := by
    intro i j
    unfold offset
    have h := symm i j
    omega
  have sameSecond : ∀ i j k, i ≠ k → j ≠ k → offset u v i k = offset u v j k := by
    intro i j k hik hjk
    by_cases he : i = j
    · subst j
      rfl
    · have h := exchange i j k he hik hjk
      unfold offset
      omega
  intro i j hij
  by_cases hia : i = a
  · subst i
    exact (os a j).trans ((sameSecond j b a hij.symm hab.symm).trans (os b a))
  · exact (os i j).trans ((sameSecond j a i hij.symm (fun h => hia h.symm)).trans
      ((os a i).trans ((sameSecond i b a hia hab.symm).trans (os b a))))

end PairExchange

open PairExchange

theorem solution : PairExchange.Statement := by
  intro α _ u v symm exchange a b hab
  refine ⟨offset u v a b, rfl, ?_⟩
  intro i j hij
  have h := offsetConstant u v symm exchange a b hab i j hij
  unfold offset at h
  unfold offset
  omega

#print axioms PairExchange.offsetConstant
#print axioms solution
