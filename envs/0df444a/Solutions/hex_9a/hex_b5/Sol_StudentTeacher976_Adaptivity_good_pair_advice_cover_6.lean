-- Prove2me | solution 6 for StudentTeacher976.Adaptivity.good_pair_advice_cover
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:02:11.308531+00:00
-- url     : https://prove2.me/submissions/b12cc7e2-e052-4a76-9017-a59a63ffc7c9

import Theorems.hex_0a.hex_3e.Thm_StudentTeacher976_Adaptivity_short_good_pair_iteration_bound
import Theorems.hex_d4.hex_87.Thm_StudentTeacher976_Adaptivity_good_pair_residual_recurrence
import Theorems.hex_14.hex_79.Thm_StudentTeacher976_Adaptivity_good_pair_exists
import Mathlib.Tactic.Linarith

set_option autoImplicit false
namespace StudentTeacher976.Adaptivity

theorem polynomial_good_pair_cover_short {α : Type*} [DecidableEq α]
    (U : Finset α) (n k : ℕ) (hk : 0 < k) (hU : U.card ≤ 2 ^ n)
    (G : Finset α → α → Prop)
    (hgood : ∀ V ⊆ U, V.card = k → ∃ x ∈ V, G (V.erase x) x) :
    ∃ A : List (Finset α), ∃ R : Finset α,
      A.length ≤ max 1 ((k-1)*n) ∧
      (∀ S ∈ A, S ⊆ U ∧ S.card = k - 1) ∧ R ⊆ U ∧ R.card < k ∧
      ∀ x ∈ U, x ∈ R ∨ ∃ S ∈ A, G S x := by
  classical
  let Dense := fun V : Finset α => ∃ S ⊆ V, S.card = k - 1 ∧
    k * (V \ (V.filter fun x => x ∉ S ∧ G S x)).card ≤
      (k - 1) * V.card + (k - 1)
  let pick := fun V : Finset α => if h : Dense V then h.choose else ∅
  have pick_spec (V : Finset α) (h : Dense V) :
      pick V ⊆ V ∧ (pick V).card = k - 1 ∧
      k * (V \ (V.filter fun x => x ∉ pick V ∧ G (pick V) x)).card ≤
        (k - 1) * V.card + (k - 1) := by
    have he : pick V = h.choose := by simp [pick,dif_pos h]
    rw [he]
    exact h.choose_spec
  let next := fun z : List (Finset α) × Finset α =>
    if z.2.card < k then z else
      (pick z.2 :: z.1,z.2 \ (z.2.filter fun x => x ∉ pick z.2 ∧ G (pick z.2) x))
  let state := fun t : ℕ => next^[t] ([],U)
  have hsucc (t : ℕ) : state (t + 1) = next (state t) := by
    simp only [state,Function.iterate_succ_apply']
  have hdense (V : Finset α) (hVU : V ⊆ U) (hbig : k ≤ V.card) : Dense V :=
    good_pair_residual_recurrence V k hk hbig G
      (fun T hTV => hgood T (hTV.trans hVU))
  have hinv : ∀ t : ℕ,
      (state t).1.length ≤ t ∧
      (∀ S ∈ (state t).1, S ⊆ U ∧ S.card = k - 1) ∧ (state t).2 ⊆ U ∧
      ∀ x ∈ U, x ∈ (state t).2 ∨ ∃ S ∈ (state t).1, G S x := by
    intro t
    induction t with
    | zero =>
      exact ⟨by simp [state],by simp [state],Finset.Subset.refl _,
        fun x hx => Or.inl hx⟩
    | succ t ih =>
      obtain ⟨hAlen,hsets,hRU,hcover⟩ := ih
      rw [hsucc]
      dsimp only [next]
      split_ifs with hs
      · exact ⟨by omega,hsets,hRU,hcover⟩
      · obtain ⟨hsub,hcard,hrec⟩ :=
          pick_spec (state t).2 (hdense _ hRU (by omega))
        refine ⟨by simp; omega,?_,Finset.sdiff_subset.trans hRU,?_⟩
        · intro S hS
          rcases List.mem_cons.mp hS with rfl | hS
          · exact ⟨hsub.trans hRU,hcard⟩
          · exact hsets S hS
        · intro x hx
          rcases hcover x hx with hR | ⟨S,hS,hG⟩
          · by_cases hC : x ∈ (state t).2.filter
                (fun x => x ∉ pick (state t).2 ∧ G (pick (state t).2) x)
            · exact Or.inr ⟨_,List.mem_cons_self,(Finset.mem_filter.mp hC).2.2⟩
            · exact Or.inl (Finset.mem_sdiff.mpr ⟨hR,hC⟩)
          · exact Or.inr ⟨S,List.mem_cons_of_mem _ hS,hG⟩
  have hstep (t : ℕ) : k * (state (t + 1)).2.card ≤
      (k - 1) * (state t).2.card + (k - 1) := by
    rw [hsucc]
    dsimp only [next]
    split_ifs with hs
    · have hkle : k - 1 + 1 = k := by omega
      nlinarith
    · exact (pick_spec (state t).2 (hdense _ (hinv t).2.2.1 (by omega))).2.2
  have hsmall : (state (max 1 ((k-1)*n))).2.card < k :=
    short_good_pair_iteration_bound n k hk (fun t => (state t).2.card)
      (by simpa [state] using hU) hstep
  obtain ⟨hlen,hsets,hsub,hcover⟩ := hinv (max 1 ((k-1)*n))
  exact ⟨_,_,hlen,hsets,hsub,hsmall,hcover⟩

end StudentTeacher976.Adaptivity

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
  obtain ⟨A,R,hA,hAS,hRU,hsmall,hcover⟩ :=
    polynomial_good_pair_cover_short U n k hk hcard
      (GoodPair W n k (resource q (n * k)) f) hgood
  have hbudget : max 1 ((k-1)*n)≤k*(n+1) := by
    apply max_le
    · exact Nat.mul_pos hk (Nat.succ_pos n)
    · exact (Nat.mul_le_mul_right n (Nat.sub_le k 1)).trans
        (Nat.mul_le_mul_left k (Nat.le_succ n))
  refine ⟨A,R,hA.trans hbudget,hAS,hRU,hsmall,?_⟩
  intro x hx
  rcases hcover x hx with hxR | ⟨S,hSA,hG⟩
  · exact Or.inl hxR
  · exact Or.inr ⟨S,hSA,Or.inr hG⟩
