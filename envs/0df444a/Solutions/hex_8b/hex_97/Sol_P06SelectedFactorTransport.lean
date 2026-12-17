-- Prove2me | solution 1 for P06SelectedFactorTransport
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-17T02:01:22.935552+00:00
-- url     : https://prove2.me/submissions/bd197a81-171a-43a0-bb81-68d8b3838fef

import Definitions.hex_d3.hex_41.Def_P06SelectedFactor

namespace P06SelectedFactor
open Finset

noncomputable section

theorem totalDegree_aeval_le {A B : Type*} (f : A → P B) (p : P A)
    (m : ℕ) (hf : ∀ a, (f a).totalDegree ≤ m) :
    (MvPolynomial.aeval f p).totalDegree ≤ p.totalDegree * m := by
  classical
  have hp : MvPolynomial.aeval f p = ∑ e ∈ p.support,
      MvPolynomial.aeval f (MvPolynomial.monomial e (MvPolynomial.coeff e p)) := by
    conv_lhs => rw [p.as_sum, map_sum]
  rw [hp]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro e he
  rw [MvPolynomial.aeval_monomial]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  simp only [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C, zero_add]
  rw [Finsupp.prod]
  calc
    (∏ a ∈ e.support, f a ^ e a).totalDegree ≤
        ∑ a ∈ e.support, (f a ^ e a).totalDegree :=
      MvPolynomial.totalDegree_finsetProd _ _
    _ ≤ ∑ a ∈ e.support, e a * m := by
      apply Finset.sum_le_sum
      intro a _
      exact (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hf a))
    _ = (e.sum fun _ n => n) * m := by rw [Finsupp.sum, Finset.sum_mul]
    _ ≤ p.totalDegree * m := Nat.mul_le_mul_right m (MvPolynomial.le_totalDegree he)

theorem transport {X S T : Type*} (old : S → P X) (new : T → P X)
    (f : S → P (X ⊕ T)) (m : ℕ)
    (hzero : ∀ s, MvPolynomial.aeval (weak (X := X) (S := T)) (f s) = 0)
    (heval : ∀ s, MvPolynomial.aeval (strong new) (f s) = old s)
    (hdegree : ∀ s, (f s).totalDegree ≤ m)
    (c : P (X ⊕ S))
    (hc0 : MvPolynomial.aeval (weak (X := X) (S := S)) c = 0)
    (hc1 : MvPolynomial.aeval (strong old) c = 1) :
    ∃ d : P (X ⊕ T),
      d.totalDegree ≤ c.totalDegree * max 1 m ∧
      MvPolynomial.aeval (weak (X := X) (S := T)) d = 0 ∧
      MvPolynomial.aeval (strong new) d = 1 := by
  classical
  have hw : (MvPolynomial.aeval (weak (X := X) (S := T))).comp
      (MvPolynomial.aeval (images f)) = MvPolynomial.aeval (weak (X := X) (S := S)) := by
    ext v : 1
    cases v with
    | inl x => simp [images, weak]
    | inr s => simpa [images, weak] using hzero s
  have hs : (MvPolynomial.aeval (strong new)).comp
      (MvPolynomial.aeval (images f)) = MvPolynomial.aeval (strong old) := by
    ext v : 1
    cases v with
    | inl x => simp [images, strong]
    | inr s => simpa [images, strong] using heval s
  refine ⟨MvPolynomial.aeval (images f) c, ?_, ?_, ?_⟩
  · apply totalDegree_aeval_le
    intro v
    cases v with
    | inl x => simp [images]
    | inr s => exact (hdegree s).trans (le_max_right 1 m)
  · exact (DFunLike.congr_fun hw c).trans hc0
  · exact (DFunLike.congr_fun hs c).trans hc1

end
end P06SelectedFactor

open P06SelectedFactor

/-- A selected-generator factorization transports IPS certificates with a
controlled joint source degree. -/
theorem solution {X S T : Type*} (old : S → P X) (new : T → P X)
    (select : S → T) (factor : S → P X) (m : ℕ)
    (hfactor : ∀ s, old s = new (select s) * factor s)
    (hbound : ∀ s, (factor s).totalDegree ≤ m)
    (c : P (X ⊕ S))
    (hc0 : MvPolynomial.aeval (weak (X := X) (S := S)) c = 0)
    (hc1 : MvPolynomial.aeval (strong old) c = 1) :
    ∃ d : P (X ⊕ T),
      d.totalDegree ≤ c.totalDegree * max 1 (m + 1) ∧
      MvPolynomial.aeval (weak (X := X) (S := T)) d = 0 ∧
      MvPolynomial.aeval (strong new) d = 1 := by
  apply transport old new (selectedFactor select factor) (m + 1)
  · intro s
    simp [selectedFactor, weak, MvPolynomial.aeval_rename]
  · intro s
    simpa [selectedFactor, strong, MvPolynomial.aeval_rename,
      MvPolynomial.aeval_X_left_apply, Function.comp_def, mul_comm] using (hfactor s).symm
  · intro s
    calc
      (selectedFactor select factor s).totalDegree ≤
          (MvPolynomial.rename Sum.inl (factor s)).totalDegree +
            (MvPolynomial.X (.inr (select s)) : P (X ⊕ T)).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
      _ ≤ m + 1 := by
        simpa using Nat.add_le_add_right
          ((MvPolynomial.totalDegree_rename_le Sum.inl (factor s)).trans (hbound s)) 1
  · exact hc0
  · exact hc1
