-- Prove2me | solution 1 for P06CorrectionFamilyTransport
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-15T23:44:28.399728+00:00
-- url     : https://prove2.me/submissions/772c5167-61f0-4ea9-aabc-e912e16a9f07

import Definitions.hex_01.hex_ea.Def_P06Correction

namespace P06Correction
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

theorem characteristic_two (X : Type*) : CharP (P X) 2 := by
  have htwo : (2 : P X) = 0 := by
    rw [← one_add_one_eq_two]
    have hz : (1 : F) + 1 = 0 := by decide
    simpa only [map_add, map_one, map_zero] using
      congrArg (MvPolynomial.C : F →+* P X) hz
  exact CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero htwo

theorem correction_family_replacement {X T : Type*} (old : P X)
    (new : T → P X) (core : T) (index : ℕ → T) (q : ℕ → P X) (n m : ℕ)
    (heq : old + new core = ∑ i ∈ Finset.range n, new (index i) * q i)
    (hdegree : ∀ i < n, (q i).totalDegree ≤ m) :
    ∃ f : P (X ⊕ T),
      MvPolynomial.aeval (weak (X := X) (S := T)) f = 0 ∧
      MvPolynomial.aeval (strong new) f = old ∧
      f.totalDegree ≤ max 1 (m + 1) := by
  classical
  let f : P (X ⊕ T) :=
    MvPolynomial.X (.inr core) +
      ∑ i ∈ Finset.range n,
        MvPolynomial.rename Sum.inl (q i) * MvPolynomial.X (.inr (index i))
  refine ⟨f, ?_, ?_, ?_⟩
  · simp [f, weak, MvPolynomial.aeval_rename]
  · let : CharP (P X) 2 := characteristic_two X
    calc
      MvPolynomial.aeval (strong new) f =
          new core + ∑ i ∈ Finset.range n, new (index i) * q i := by
        simp [f, strong, MvPolynomial.aeval_rename,
          MvPolynomial.aeval_X_left_apply, Function.comp_def, mul_comm]
      _ = new core + (old + new core) := by rw [← heq]
      _ = (new core + new core) + old := by ac_rfl
      _ = old := by rw [CharTwo.add_self_eq_zero, zero_add]
  · dsimp [f]
    apply (MvPolynomial.totalDegree_add _ _).trans
    apply max_le
    · simp
    · apply MvPolynomial.totalDegree_finsetSum_le
      intro i hi
      have hren : (MvPolynomial.rename (Sum.inl : X → X ⊕ T) (q i)).totalDegree ≤ m :=
        (MvPolynomial.totalDegree_rename_le _ _).trans (hdegree i (Finset.mem_range.mp hi))
      calc
        ((MvPolynomial.rename (Sum.inl : X → X ⊕ T) (q i)) *
            (MvPolynomial.X (.inr (index i)) : P (X ⊕ T))).totalDegree ≤
            (MvPolynomial.rename (Sum.inl : X → X ⊕ T) (q i)).totalDegree +
              (MvPolynomial.X (.inr (index i)) : P (X ⊕ T)).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
        _ ≤ m + 1 := by simpa using Nat.add_le_add_right hren 1
        _ ≤ max 1 (m + 1) := le_max_right _ _

end
end P06Correction

open P06Correction

theorem solution {X S T : Type*}
    (old : S → P X) (new : T → P X)
    (core : S → T) (index : S → ℕ → T) (q : S → ℕ → P X)
    (n : S → ℕ) (m : ℕ)
    (heq : ∀ s, old s + new (core s) =
      ∑ i ∈ Finset.range (n s), new (index s i) * q s i)
    (hdegree : ∀ s i, i < n s → (q s i).totalDegree ≤ m)
    (c : P (X ⊕ S))
    (hc0 : MvPolynomial.aeval (weak (X := X) (S := S)) c = 0)
    (hc1 : MvPolynomial.aeval (strong old) c = 1) :
    ∃ d : P (X ⊕ T),
      d.totalDegree ≤ c.totalDegree * (m + 1) ∧
      MvPolynomial.aeval (weak (X := X) (S := T)) d = 0 ∧
      MvPolynomial.aeval (strong new) d = 1 := by
  classical
  have hrep : ∀ s, ∃ f : P (X ⊕ T),
      MvPolynomial.aeval (weak (X := X) (S := T)) f = 0 ∧
      MvPolynomial.aeval (strong new) f = old s ∧
      f.totalDegree ≤ max 1 (m + 1) := by
    intro s
    exact correction_family_replacement (old s) new (core s) (index s)
      (q s) (n s) m (heq s) (hdegree s)
  choose f hfzero hfeval hfdegree using hrep
  have hbound : ∀ s, (f s).totalDegree ≤ m + 1 := by
    intro s
    simpa [max_eq_right (Nat.succ_le_succ (Nat.zero_le m))] using hfdegree s
  simpa [max_eq_right (Nat.succ_le_succ (Nat.zero_le m))] using
    transport old new f (m + 1) hfzero hfeval hbound c hc0 hc1
