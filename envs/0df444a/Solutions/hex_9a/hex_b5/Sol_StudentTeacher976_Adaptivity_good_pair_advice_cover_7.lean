-- Prove2me | solution 7 for StudentTeacher976.Adaptivity.good_pair_advice_cover
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:32:52.023741+00:00
-- url     : https://prove2.me/submissions/ef4b8969-11be-43b4-a4a6-dcad4b1f7daa

import Theorems.hex_65.hex_06.Thm_StudentTeacher976_Adaptivity_greedy_affine_residual_cover
import Theorems.hex_d4.hex_87.Thm_StudentTeacher976_Adaptivity_good_pair_residual_recurrence
import Theorems.hex_14.hex_79.Thm_StudentTeacher976_Adaptivity_good_pair_exists

set_option autoImplicit false

open StudentTeacher976.Adaptivity

private theorem words_length (n : ℕ) : (wordsOfLength n).length = 2 ^ n := by
  induction n with
  | zero => simp [wordsOfLength]
  | succ n ih => simp [wordsOfLength, ih, pow_succ]; omega

private theorem words_mem (n : ℕ) (w : Word) : w ∈ wordsOfLength n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [wordsOfLength, List.length_eq_zero_iff]
  | succ n ih =>
    cases w with
    | nil => simp [wordsOfLength]
    | cons b w => cases b <;> simp [wordsOfLength, ih]

theorem solution (i : ℕ) (L : Language) (W : WitnessPresentation i L)
    (r q : ℕ → ℕ) (hr : AdmissibleRounds r) (hq : AdmissibleQueries q)
    (n k : ℕ) (hsize : k = resource r (n * k))
    (f : TupleStudent) (hf : UniformTupleStudent i f)
    (hshape : TupleStudentShape W n k (resource q (n * k)) f)
    (hsolve : TupleStudentWins W n k (resource q (n * k)) (normalize W f))
    (U : Finset Word) (hU : ∀ x, x ∈ U ↔ x ∈ positiveInputs W n) :
    ∃ A : List (Finset Word), ∃ R : Finset Word,
      A.length ≤ k * (n + 1) ∧
      (∀ S ∈ A, S ⊆ U ∧ S.card = k - 1) ∧ R ⊆ U ∧ R.card < k ∧
      ∀ x ∈ U, x ∈ R ∨ ∃ S ∈ A, x ∈ S ∨
        GoodPair W n k (resource q (n * k)) f S x := by
  classical
  have hk : 0 < k := by
    obtain ⟨ε, hε, hb⟩ := hr.2.2.2
    have hp := (hb (max 1 (n * k)) (by omega)).1
    rw [hsize]
    exact lt_of_lt_of_le Nat.zero_lt_one hp
  have hcard : U.card ≤ 2 ^ n := by
    calc
      U.card ≤ (wordsOfLength n).toFinset.card := Finset.card_le_card (by
        intro x hx
        exact List.mem_toFinset.mpr ((words_mem n x).mpr ((hU x).mp hx).1))
      _ ≤ (wordsOfLength n).length := List.toFinset_card_le _
      _ = 2 ^ n := words_length n
  have hgood : ∀ V ⊆ U, V.card = k →
      ∃ x ∈ V, GoodPair W n k (resource q (n * k)) f (V.erase x) x := by
    intro V hVU hVk
    exact good_pair_exists i L W r q hr hq n k hsize f hf hshape hsolve V
      (fun x hx => (hU x).mp (hVU hx)) hVk
  let G := GoodPair W n k (resource q (n * k)) f
  let covers := fun (S : Finset Word) (x : Word) => x ∉ S ∧ G S x
  have progress : ∀ V ⊆ U, k ≤ V.card → ∃ S : Finset Word,
      (S ⊆ U ∧ S.card = k-1) ∧
      k * (V \ V.filter (covers S)).card ≤ (k-1)*V.card+(k-1) := by
    intro V hVU hbig
    obtain ⟨S,hSV,hScard,hrec⟩ := good_pair_residual_recurrence V k hk hbig G
      (fun T hTV => hgood T (hTV.trans hVU))
    exact ⟨S,⟨hSV.trans hVU,hScard⟩,hrec⟩
  obtain ⟨A,R,hA,hAS,hRU,hsmall,hcover⟩ :=
    greedy_affine_residual_cover U n k hk hcard covers
      (fun S : Finset Word => S ⊆ U ∧ S.card = k-1) progress
  have hbudget : max 1 ((k-1)*n)≤k*(n+1) := by
    apply max_le
    · exact Nat.mul_pos hk (Nat.succ_pos n)
    · exact (Nat.mul_le_mul_right n (Nat.sub_le k 1)).trans
        (Nat.mul_le_mul_left k (Nat.le_succ n))
  refine ⟨A,R,hA.trans hbudget,hAS,hRU,hsmall,?_⟩
  intro x hx
  rcases hcover x hx with hxR | ⟨S,hSA,hG⟩
  · exact Or.inl hxR
  · exact Or.inr ⟨S,hSA,Or.inr hG.2⟩
