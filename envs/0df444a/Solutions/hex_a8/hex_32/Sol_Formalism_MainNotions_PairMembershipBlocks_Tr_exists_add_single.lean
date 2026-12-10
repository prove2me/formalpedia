-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.Tr.exists_add_single
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T05:51:00.585284+00:00
-- url     : https://prove2.me/submissions/ad5388f8-845b-4b91-a471-5f1b3b21aa9f

import Mathlib.Data.Finsupp.Basic
import Mathlib.Algebra.MvPolynomial.Basic

open MvPolynomial Finset Classical
noncomputable section

theorem solution {σ : Type*} (i : σ) (s : σ →₀ ℕ) (h : s i ≠ 0) :
    ∃ s', s = s' + Finsupp.single i 1 := by
  refine ⟨s - Finsupp.single i 1, ?_⟩
  ext j
  by_cases hj : j = i
  · subst hj
    simp
    omega
  · simp [Finsupp.single_apply, Ne.symm hj]
