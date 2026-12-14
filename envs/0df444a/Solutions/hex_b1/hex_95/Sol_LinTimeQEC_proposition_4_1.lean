-- Prove2me | solution 1 for LinTimeQEC.proposition_4_1
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:47:26.885762+00:00
-- url     : https://prove2.me/submissions/e0fcc014-0e26-4a3d-8ef5-dbe0f928153e

import Mathlib
import Definitions.hex_36.hex_f4.Def_LinTimeQEC_Code
import Definitions.hex_e6.hex_a3.Def_LinTimeQEC_Concat

set_option autoImplicit false

open LinTimeQEC

private lemma message_injective (C : EncodedCode) : Function.Injective C.mpos := by
  intro i j h
  exact Sum.inl.inj (Sum.inr.inj (C.pos.injective h))

private lemma concat_sizes (C A P B : EncodedCode) (h : IsConcatenation C A P B) :
    C.K = A.K ∧ P.N = B.K ∧ C.N = A.K + B.N := by
  obtain ⟨a, p, b, ha, hp, hb, hchecks, hblock, hd, hcover, ⟨hK, _⟩, _⟩ := h
  refine ⟨hK, ?_, ?_⟩
  · have he := congrArg Set.ncard hblock
    rw [Set.ncard_range_of_injective hp,
      Set.ncard_range_of_injective (hb.comp (message_injective B))] at he
    simpa only [Nat.card_fin] using he
  · have hsub : Set.range (a ∘ A.checkPos) ⊆ Set.range b := by
      rw [hchecks]
      rintro _ ⟨j, rfl⟩
      have hj : p (P.mpos j) ∈ Set.range p := ⟨_, rfl⟩
      rw [hblock] at hj
      obtain ⟨i, hi⟩ := hj
      exact ⟨B.mpos i, hi⟩
    have hfull : Set.range (a ∘ A.mpos) ∪ Set.range b = Set.univ := by
      apply Set.eq_univ_of_forall
      intro i
      have hi : i ∈ Set.range a ∪ Set.range b := by rw [hcover]; trivial
      rcases hi with ⟨j, rfl⟩ | hi
      · obtain ⟨x, rfl⟩ := A.pos.surjective j
        rcases x with x | m | z
        · exact Or.inr (hsub ⟨Sum.inl x, rfl⟩)
        · exact Or.inl ⟨m, rfl⟩
        · exact Or.inr (hsub ⟨Sum.inr z, rfl⟩)
      · exact Or.inr hi
    have he := congrArg Set.ncard hfull
    rw [Set.ncard_union_eq hd, Set.ncard_range_of_injective (ha.comp (message_injective A)),
      Set.ncard_range_of_injective hb, Set.ncard_univ] at he
    simpa only [Nat.card_fin] using he.symm

theorem solution (r1 r2 : ℝ) (n0 : ℕ) (n : ℕ → ℕ) (Q R1 R2 : ℕ → EncodedCode)
    (hfam : ConcatFamily r1 r2 n0 n Q R1 R2) (k : ℕ) :
    (Q k).K = n k ∧ ((Q k).N : ℝ) = n k / concatRate r1 r2 := by
  obtain ⟨hr1, hr1', hr2, _, hR, hn, _, hK0, hN0, hstep⟩ := hfam
  induction k with
  | zero =>
    have hn0 : n 0 = n0 := by exact_mod_cast (show (n 0 : ℝ) = n0 by simpa using hn 0)
    rw [hn0]
    exact ⟨hK0, hN0⟩
  | succ k ih =>
    obtain ⟨_, hA, _, _, hB, hc, _⟩ := hstep (k + 1) (Nat.succ_pos _)
    rw [Nat.add_sub_cancel] at hc
    obtain ⟨hK, hP, hN⟩ := concat_sizes _ _ _ _ hc
    refine ⟨hK.trans hA, ?_⟩
    have hprev : (n k : ℝ) = n (k + 1) * (1 - concatRate r1 r2) * r2 := by
      have hdiff : 0 < 1 - r1 := sub_pos.mpr hr1'
      rw [hn k, hn (k + 1), pow_succ, concatRate]
      field_simp
      ring
    have hlen : ((R2 (k + 1)).N : ℝ) = (Q k).N / r2 := by
      rw [hP, hB, mul_div_cancel_left₀ _ hr2.ne']
    rw [hN, Nat.cast_add, hA, hlen, ih.2, hprev]
    field_simp
    ring
