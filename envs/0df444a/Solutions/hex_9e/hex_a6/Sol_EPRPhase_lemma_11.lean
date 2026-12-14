-- Prove2me | solution 1 for EPRPhase.lemma_11
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:05:51.122009+00:00
-- url     : https://prove2.me/submissions/895d7832-9528-4384-8e06-7c2cdda06436

import Mathlib
import Definitions.hex_5b.hex_e6.Def_EPRPhase_Arrangement

open EPRPhase

namespace P2M_9ea6a4a9

/-- The triplet part of a rank function. -/
def trip (f : Fin 4 → Fin 4) : Fin 3 → Fin 4 := fun i => f i.succ

/-- Invariant of an arrangement: the singlet rank together with the sorted triplet ranks. -/
def key (f : Fin 4 → Fin 4) : Fin 4 × (Fin 3 → Fin 4) :=
  (f 0, trip f ∘ Tuple.sort (trip f))

/-- A permutation of `Fin 4` fixing `0` restricts to a permutation of the successors. -/
lemma exists_tau (σ : Equiv.Perm (Fin 4)) (hσ : σ 0 = 0) :
    ∃ τ : Equiv.Perm (Fin 3), ∀ x : Fin 3, σ x.succ = (τ x).succ := by
  obtain ⟨⟨p, τ⟩, hpτ⟩ : ∃ q, Equiv.Perm.decomposeFin.symm q = σ :=
    ⟨_, Equiv.symm_apply_apply _ σ⟩
  subst hpτ
  have hp : p = 0 := by simpa using hσ
  subst hp
  exact ⟨τ, fun x => by simp⟩

lemma key_comp (σ : Equiv.Perm (Fin 4)) (hσ : σ 0 = 0) (f : Fin 4 → Fin 4) :
    key (f ∘ σ) = key f := by
  obtain ⟨τ, hτ⟩ := exists_tau σ hσ
  have htrip : trip (f ∘ σ) = trip f ∘ τ := by
    funext x
    simp [trip, hτ]
  unfold key
  rw [htrip, Tuple.comp_perm_comp_sort_eq_comp_sort]
  simp [hσ]

/-- Canonical representatives: weak orderings with sorted triplet ranks. -/
abbrev Canon : Type :=
  {f : Fin 4 → Fin 4 // (∀ i : Fin 4, ∀ m : Fin 4, m < f i → ∃ j, f j = m) ∧ f 1 ≤ f 2 ∧ f 2 ≤ f 3}

lemma card_canon : Nat.card Canon = 20 := by
  rw [Nat.card_eq_fintype_card]
  decide

lemma trip_monotone_iff (f : Fin 4 → Fin 4) : Monotone (trip f) ↔ f 1 ≤ f 2 ∧ f 2 ≤ f 3 := by
  rw [Fin.monotone_iff_le_succ]
  constructor
  · intro h
    exact ⟨h 0, h 1⟩
  · rintro ⟨h1, h2⟩ i
    fin_cases i
    · exact h1
    · exact h2

lemma key_canon (c : Canon) : key c.1 = (c.1 0, trip c.1) := by
  have hmono : Monotone (trip c.1) := (trip_monotone_iff c.1).2 c.2.2
  unfold key
  rw [(Tuple.sort_eq_refl_iff_monotone).2 hmono]
  rfl

lemma canon_ext (c c' : Canon) (h : key c.1 = key c'.1) : c = c' := by
  rw [key_canon, key_canon, Prod.mk.injEq] at h
  obtain ⟨h0, ht⟩ := h
  apply Subtype.ext
  funext i
  refine Fin.cases ?_ (fun x => ?_) i
  · exact h0
  · exact congrFun ht x

/-- The invariant descends to arrangements. -/
def keyA : Arrangement → Fin 4 × (Fin 3 → Fin 4) :=
  Quot.lift (fun r : WeakOrderRank => key r.1) (by
    rintro r r' ⟨σ, hσ, h⟩
    show key r.1 = key r'.1
    rw [h, key_comp σ hσ])

/-- The map from canonical representatives to arrangements. -/
def toArr (c : Canon) : Arrangement := Quot.mk _ ⟨c.1, c.2.1⟩

lemma toArr_injective : Function.Injective toArr := by
  intro c c' h
  apply canon_ext
  have := congrArg keyA h
  exact this

lemma toArr_surjective : Function.Surjective toArr := by
  intro q
  induction q using Quot.ind with
  | mk r =>
    set τ := Tuple.sort (trip r.1) with hτ
    set σ : Equiv.Perm (Fin 4) := Equiv.Perm.decomposeFin.symm (0, τ) with hσdef
    have hσ0 : σ 0 = 0 := by simp [hσdef]
    have hσs : ∀ x : Fin 3, σ x.succ = (τ x).succ := by
      intro x
      simp [hσdef]
    have hvalid : ∀ i : Fin 4, ∀ m : Fin 4, m < (r.1 ∘ σ) i → ∃ j, (r.1 ∘ σ) j = m := by
      intro i m hm
      obtain ⟨j, hj⟩ := r.2 (σ i) m hm
      exact ⟨σ.symm j, by simp [hj]⟩
    have htrip : trip (r.1 ∘ σ) = trip r.1 ∘ τ := by
      funext x
      simp [trip, hσs]
    have hmono : Monotone (trip (r.1 ∘ σ)) := by
      rw [htrip, hτ]
      exact Tuple.monotone_sort _
    have hsorted := (trip_monotone_iff _).1 hmono
    refine ⟨⟨r.1 ∘ σ, hvalid, hsorted⟩, ?_⟩
    unfold toArr
    symm
    exact Quot.sound ⟨σ, hσ0, rfl⟩

end P2M_9ea6a4a9

open P2M_9ea6a4a9 in
theorem solution : Nat.card Arrangement = 20 := by
  rw [← card_canon]
  exact (Nat.card_congr (Equiv.ofBijective toArr ⟨toArr_injective, toArr_surjective⟩)).symm
