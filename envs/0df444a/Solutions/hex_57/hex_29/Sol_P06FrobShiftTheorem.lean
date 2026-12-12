-- Prove2me | solution 1 for P06FrobShiftTheorem
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-12T19:07:29.280468+00:00
-- url     : https://prove2.me/submissions/91aa74a6-9cc0-4e94-bddf-0203f3a0dd29

import Definitions.hex_dc.hex_3d.Def_P06FrobShift

namespace P06FrobShift
open MvPolynomial

private theorem telescope {R : Type} [CommRing R] [CharP R 2] {k : ℕ} (y : Fin (k + 1) → R) :
    (∑ i : Fin k, (y i.succ + y i.castSucc)) = y (Fin.last k) + y 0 := by
  have h := (Fin.sum_univ_succ y).symm.trans (Fin.sum_univ_castSucc y)
  rw [Finset.sum_add_distrib]
  apply (add_right_cancel_iff (a := y 0)).mp
  rw [add_right_comm, add_comm _ (y 0), h, add_right_comm, CharTwo.add_self_eq_zero,
    zero_add, CharTwo.add_cancel_right]

private theorem doubled {ι σ : Type} (p : Poly ι) (f : ι → Poly σ)
    (hf : ∀ i, (f i).totalDegree ≤ 2) :
    (bind₁ f p).totalDegree ≤ p.totalDegree * 2 := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  have hm' := Nat.mul_le_mul_right 2 (le_totalDegree hm)
  rw [Finsupp.sum, Finset.sum_mul] at hm'
  exact le_trans (Finset.sum_le_sum fun i _ =>
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hf i))) hm'

private theorem kept_min (n : ℕ) : IsLeast {d | kept (n + 1) d} 1 := by
  constructor
  · refine ⟨∑ i : Fin (n + 1), (X (.inr (true,i)) + X (.inr (false,i))), ?_, ?_, ?_⟩
    · apply totalDegree_finsetSum_le
      intro i _
      exact (totalDegree_add _ _).trans (by simp)
    · simp [off]
    · rw [map_sum]
      refine Eq.trans ?_ (telescope (X : Fin (n + 1 + 1) → Poly (Input (n + 1))))
      apply Finset.sum_congr rfl
      intro i _
      simp only [map_add, bind₁_X_right, chain, add_assoc, CharTwo.add_cancel_left]
  · rintro d ⟨p,hp,hzero,hval⟩
    by_contra! h
    have hd : p.totalDegree = 0 := by omega
    rw [totalDegree_eq_zero_iff_eq_C.mp hd, bind₁_C_right] at hzero hval
    have hz := hval.symm.trans hzero
    have he := eq_neg_of_add_eq_zero_left hz
    rw [CharTwo.neg_eq] at he
    have bad := congrArg Fin.val (X_injective he)
    simp at bad

private theorem reduced_min (n : ℕ) : IsLeast {d | reduced (n + 1) d} (2 ^ n) := by
  constructor
  · refine ⟨∑ i : Fin (n+1), X true ^ (2 ^ i.val), ?_, ?_, ?_⟩
    · apply totalDegree_finsetSum_le
      intro i _
      rw [totalDegree_X_pow]
      exact Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ i.isLt)
    · simp only [map_sum, map_pow, bind₁_X_right, if_true]
      exact Finset.sum_eq_zero fun i _ => zero_pow (by positivity)
    · rw [map_sum]
      have h := telescope (k := n+1) (fun i => x ^ (2 ^ i.val))
      simp only [Fin.val_last, Fin.val_zero, pow_zero, pow_one] at h
      refine Eq.trans ?_ h
      apply Finset.sum_congr rfl
      intro i _
      simp only [map_pow, bind₁_X_right, if_true, add_pow_char_pow, Fin.val_succ,
        Fin.val_castSucc, pow_succ' 2 i.val, pow_mul x 2]
  · rintro d ⟨p,hp,_,hval⟩
    have hg : 1 < (2:ℕ) ^ (n + 1) := one_lt_pow₀ (by decide) (Nat.succ_ne_zero n)
    have ht : (x ^ (2 ^ (n+1)) + x).totalDegree = 2 ^ (n+1) := by
      unfold x
      rw [totalDegree_add_eq_left_of_totalDegree_lt, totalDegree_X_pow]
      simpa only [totalDegree_X, totalDegree_X_pow] using hg
    have h := doubled p (fun z : Bool => if z then x ^ 2 + x else x) (by
      intro z
      cases z
      · simp [x]
      · exact (totalDegree_add (x^2) x).trans (by simp [x]))
    rw [hval, ht, pow_succ] at h
    omega
end P06FrobShift

open P06FrobShift MvPolynomial
theorem solution : ∀ k : ℕ, 0 < k →
    (∀ i : Fin k, MvPolynomial.bind₁ (P06FrobShift.expand k)
      (P06FrobShift.chain k (.inr (true, i))) = 0) ∧
    MvPolynomial.bind₁ (P06FrobShift.expand k)
      (MvPolynomial.X (Fin.last k) + MvPolynomial.X 0 : P06FrobShift.Poly (P06FrobShift.Input k)) =
      P06FrobShift.x ^ (2 ^ k) + P06FrobShift.x ∧
    IsLeast {d | P06FrobShift.kept k d} 1 ∧
    IsLeast {d | P06FrobShift.reduced k d} (2 ^ (k - 1)) := by
  intro k hk
  refine ⟨?_, ?_, ?_⟩
  · intro i
    simp only [chain, map_add, map_pow, bind₁_X_right, expand, Fin.val_succ,
      Fin.val_castSucc, pow_succ 2 i.val, pow_mul, CharTwo.add_self_eq_zero]
  · simp [expand]
  · cases k with
    | zero => omega
    | succ n => exact ⟨kept_min n, reduced_min n⟩
