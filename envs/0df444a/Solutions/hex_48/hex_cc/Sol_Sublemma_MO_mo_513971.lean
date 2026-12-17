-- Prove2me | solution 1 for Sublemma.MO.mo_513971
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T03:07:24.049268+00:00
-- url     : https://prove2.me/submissions/577908d5-5c44-4ec1-8410-8f3c5df74997

import Mathlib
import Definitions.hex_30.hex_f8.Def_Sublemma_Rem_mo_513971

set_option autoImplicit false

open Problem

open Problem

private def ins3 (x : List Bool) : List (List Bool) → List (List Bool)
  | [] => [x]
  | y :: ys => if lexLe x y then x :: y :: ys else y :: ins3 x ys

private def rowSortF : List (List Bool) → List (List Bool)
  | [] => []
  | x :: xs => ins3 x (rowSortF xs)

private def trans3 : List (List Bool) → List (List Bool)
  | [[a, b, c], [d, e, f], [g, h, i]] => [[a, d, g], [b, e, h], [c, f, i]]
  | M => M

private def colSortF (M : List (List Bool)) : List (List Bool) :=
  trans3 (rowSortF (trans3 M))

private def iterF : ℕ → List (List Bool) → List (List Bool)
  | 0, M => M
  | t + 1, M => if t % 2 = 0 then rowSortF (iterF t M) else colSortF (iterF t M)

private def stableF (M : List (List Bool)) : Bool :=
  (rowSortF M == M) && (colSortF M == M)

private theorem ins3_eq (x : List Bool) (xs : List (List Bool)) :
    List.orderedInsert (fun r s => lexLe r s = true) x xs = ins3 x xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.orderedInsert, ins3, ih]

private theorem rowSortF_eq (M : List (List Bool)) : rowSort M = rowSortF M := by
  induction M with
  | nil => rfl
  | cons x xs ih =>
    unfold rowSort List.insertionSort at ih ⊢
    simp only [List.foldr_cons, rowSortF]
    rw [ih, ins3_eq]

private theorem ins3_len (x : List Bool) (xs : List (List Bool)) :
    (ins3 x xs).length = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [ins3]
    cases lexLe x y <;> simp [ih]

private theorem ins3_mem {x r : List Bool} {xs : List (List Bool)}
    (h : r ∈ ins3 x xs) : r = x ∨ r ∈ xs := by
  induction xs with
  | nil => simpa [ins3] using h
  | cons y ys ih =>
    simp only [ins3] at h
    cases hlex : lexLe x y <;> simp [hlex] at h
    · rcases h with rfl | h'
      · exact Or.inr (List.mem_cons_self)
      · rcases ih h' with rfl | hy
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem _ hy)
    · rcases h with rfl | rfl | h'
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_self)
      · exact Or.inr (List.mem_cons_of_mem _ h')

private def Is3x3 (M : List (List Bool)) : Prop :=
  M.length = 3 ∧ ∀ r ∈ M, r.length = 3

private theorem exists_of_is3x3 {M : List (List Bool)} (h : Is3x3 M) :
    ∃ a b c d e f g h' i, M = [[a, b, c], [d, e, f], [g, h', i]] := by
  rcases h with ⟨hlen, hrows⟩
  rcases M with _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | _⟩⟩⟩ <;> simp at hlen
  have h1 : r1.length = 3 := hrows r1 (by simp)
  have h2 : r2.length = 3 := hrows r2 (by simp)
  have h3 : r3.length = 3 := hrows r3 (by simp)
  rcases r1 with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp at h1
  rcases r2 with _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | _⟩⟩⟩ <;> simp at h2
  rcases r3 with _ | ⟨g, _ | ⟨h', _ | ⟨i, _ | _⟩⟩⟩ <;> simp at h3
  exact ⟨a, b, c, d, e, f, g, h', i, rfl⟩

private theorem trans3_eq {M : List (List Bool)} (h : Is3x3 M) :
    M.transpose = trans3 M := by
  rcases exists_of_is3x3 h with ⟨a, b, c, d, e, f, g, h', i, rfl⟩
  simp [List.transpose, List.transpose.go, List.transpose.pop, trans3,
    Functor.map, Pure.pure, Bind.bind, StateT.map, StateT.pure, StateT.bind, Function.comp]

private theorem trans3_is3x3 {M : List (List Bool)} (h : Is3x3 M) :
    Is3x3 (trans3 M) := by
  rcases exists_of_is3x3 h with ⟨a, b, c, d, e, f, g, h', i, rfl⟩
  refine ⟨rfl, ?_⟩
  intro r hr
  simp only [trans3, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> rfl

private theorem rowSortF_len (M : List (List Bool)) : (rowSortF M).length = M.length := by
  induction M with
  | nil => rfl
  | cons x xs ih => simp [rowSortF, ins3_len, ih]

private theorem rowSortF_mem {r : List Bool} {M : List (List Bool)}
    (h : r ∈ rowSortF M) : r ∈ M := by
  induction M with
  | nil => simp [rowSortF] at h
  | cons x xs ih =>
    rcases ins3_mem h with rfl | h'
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h')

private theorem rowSortF_is3x3 {M : List (List Bool)} (h : Is3x3 M) :
    Is3x3 (rowSortF M) :=
  ⟨by rw [rowSortF_len, h.1], fun r hr => h.2 r (rowSortF_mem hr)⟩

private theorem colSortF_eq {M : List (List Bool)} (h : Is3x3 M) :
    colSort M = colSortF M := by
  unfold colSort colSortF
  rw [trans3_eq h, rowSortF_eq, trans3_eq (rowSortF_is3x3 (trans3_is3x3 h))]

private theorem colSortF_is3x3 {M : List (List Bool)} (h : Is3x3 M) :
    Is3x3 (colSortF M) :=
  trans3_is3x3 (rowSortF_is3x3 (trans3_is3x3 h))

private theorem iterF_eq_and_is3x3 (t : ℕ) {M : List (List Bool)} (h : Is3x3 M) :
    iter t M = iterF t M ∧ Is3x3 (iterF t M) := by
  induction t with
  | zero => exact ⟨rfl, h⟩
  | succ t ih =>
    rcases ih with ⟨heq, h3⟩
    simp only [iter, iterF, heq]
    split_ifs
    · exact ⟨rowSortF_eq _, rowSortF_is3x3 h3⟩
    · exact ⟨colSortF_eq h3, colSortF_is3x3 h3⟩

private theorem stable_iff_stableF {M : List (List Bool)} (h : Is3x3 M) :
    Stable M ↔ stableF M = true := by
  unfold Stable stableF
  rw [rowSortF_eq, colSortF_eq h]
  simp

private theorem toRows_3 (A : Fin 3 → Fin 3 → Bool) :
    toRows A = [[A 0 0, A 0 1, A 0 2], [A 1 0, A 1 1, A 1 2], [A 2 0, A 2 1, A 2 2]] := by
  simp [toRows, List.ofFn_succ]

private theorem all_stable_3 :
    ∀ a b c d e f g h i : Bool,
      stableF (iterF 3 [[a, b, c], [d, e, f], [g, h, i]]) = true := by
  decide +kernel

private theorem witness_not_stable_1 :
    stableF (iterF 1 [[false, true, false], [true, false, true], [true, true, false]]) = false := by
  decide +kernel

private theorem witness_not_stable_2 :
    stableF (iterF 2 [[false, true, false], [true, false, true], [true, true, false]]) = false := by
  decide +kernel

theorem solution :
    (∀ A : Fin 3 → Fin 3 → Bool, Stable (iter (2 * 3 - 3) (toRows A))) ∧
    ∃ A : Fin 3 → Fin 3 → Bool, ∀ t, 1 ≤ t → t < 2 * 3 - 3 → ¬ Stable (iter t (toRows A)) := by
  refine ⟨fun A => ?_, ?_⟩
  · rw [toRows_3]
    have h3 : Is3x3 [[A 0 0, A 0 1, A 0 2], [A 1 0, A 1 1, A 1 2], [A 2 0, A 2 1, A 2 2]] := by
      refine ⟨rfl, ?_⟩
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> rfl
    have hiter := iterF_eq_and_is3x3 3 h3
    change Stable (iter 3 _)
    rw [hiter.1, stable_iff_stableF hiter.2]
    exact all_stable_3 _ _ _ _ _ _ _ _ _
  · refine ⟨![![false, true, false], ![true, false, true], ![true, true, false]], ?_⟩
    intro t h1 h2
    have ht : t = 1 ∨ t = 2 := by omega
    rw [toRows_3]
    have hM :
        [[(![![false, true, false], ![true, false, true], ![true, true, false]] : Fin 3 → Fin 3 → Bool) 0 0,
          (![![false, true, false], ![true, false, true], ![true, true, false]] : Fin 3 → Fin 3 → Bool) 0 1,
          (![![false, true, false], ![true, false, true], ![true, true, false]] : Fin 3 → Fin 3 → Bool) 0 2],
         [(![![false, true, false], ![true, false, true], ![true, true, false]] : Fin 3 → Fin 3 → Bool) 1 0,
          (![![false, true, false], ![true, false, true], ![true, true, false]] : Fin 3 → Fin 3 → Bool) 1 1,
          (![![false, true, false], ![true, false, true], ![true, true, false]] : Fin 3 → Fin 3 → Bool) 1 2],
         [(![![false, true, false], ![true, false, true], ![true, true, false]] : Fin 3 → Fin 3 → Bool) 2 0,
          (![![false, true, false], ![true, false, true], ![true, true, false]] : Fin 3 → Fin 3 → Bool) 2 1,
          (![![false, true, false], ![true, false, true], ![true, true, false]] : Fin 3 → Fin 3 → Bool) 2 2]] =
        [[false, true, false], [true, false, true], [true, true, false]] := rfl
    rw [hM]
    have h3 : Is3x3 [[false, true, false], [true, false, true], [true, true, false]] := by
      refine ⟨rfl, ?_⟩
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> rfl
    rcases ht with rfl | rfl
    · have hiter := iterF_eq_and_is3x3 1 h3
      rw [hiter.1, stable_iff_stableF hiter.2, witness_not_stable_1]
      decide
    · have hiter := iterF_eq_and_is3x3 2 h3
      rw [hiter.1, stable_iff_stableF hiter.2, witness_not_stable_2]
      decide
