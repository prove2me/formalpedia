-- Prove2me | solution 1 for AlgoMonoculture.remark_pure_nash_equilibria
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-19T05:02:47.518997+00:00
-- url     : https://prove2.me/submissions/0287b971-fbb2-4bbb-abb1-ecf93b8633a4

import Mathlib
import Definitions.hex_17.hex_05.Def_AlgoMonoculture_TwoPlayerGame
import Definitions.hex_e8.hex_20.Def_AlgoMonoculture_CoordinationGames

open AlgoMonoculture TwoPlayerGame

theorem solution {A : Type*} [Fintype A] [DecidableEq A]
    (hn : 1 < Fintype.card A) :
    {p : A × A | (coordinationGame A).IsPureNash p.1 p.2}.ncard = Fintype.card A ∧
    {p : A × A | (divergenceGame A).IsPureNash p.1 p.2}.ncard =
      Fintype.card A * (Fintype.card A - 1) ∧
    (∀ p q : A × A, (coordinationGame A).IsPureNash p.1 p.2 →
      (coordinationGame A).IsPureNash q.1 q.2 → ∀ i : Player,
        (coordinationGame A).u i p.1 p.2 = (coordinationGame A).u i q.1 q.2) ∧
    (∀ p q : A × A, (divergenceGame A).IsPureNash p.1 p.2 →
      (divergenceGame A).IsPureNash q.1 q.2 → ∀ i : Player,
        (divergenceGame A).u i p.1 p.2 = (divergenceGame A).u i q.1 q.2) := by
  have hcoord : ∀ a b : A, (coordinationGame A).IsPureNash a b ↔ a = b := by
    intro a b
    constructor
    · rintro ⟨h1, -⟩
      by_contra hab
      have := h1 b
      simp [coordinationGame, hab] at this
      norm_num at this
    · rintro rfl
      refine ⟨fun a' => ?_, fun b' => ?_⟩ <;> simp [coordinationGame] <;> split_ifs <;> simp
  have hdiv : ∀ a b : A, (divergenceGame A).IsPureNash a b ↔ a ≠ b := by
    intro a b
    constructor
    · rintro ⟨h1, -⟩ hab
      subst hab
      obtain ⟨a', ha'⟩ : ∃ a' : A, a' ≠ a := by
        by_contra hcon
        push Not at hcon
        have : Fintype.card A ≤ 1 := Fintype.card_le_one_iff.mpr (fun x y => by
          rw [hcon x, hcon y])
        omega
      have := h1 a'
      simp [divergenceGame, ha'] at this
      norm_num at this
    · intro hab
      refine ⟨fun a' => ?_, fun b' => ?_⟩ <;> simp [divergenceGame, hab] <;> split_ifs <;> simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : {p : A × A | (coordinationGame A).IsPureNash p.1 p.2} = ↑(Finset.diag (Finset.univ : Finset A)) := by
      ext p; simp [hcoord, Finset.mem_diag]
    rw [this, Set.ncard_coe_finset, Finset.diag_card, Finset.card_univ]
  · have : {p : A × A | (divergenceGame A).IsPureNash p.1 p.2} = ↑(Finset.offDiag (Finset.univ : Finset A)) := by
      ext p; simp [hdiv, Finset.mem_offDiag]
    rw [this, Set.ncard_coe_finset, Finset.offDiag_card, Finset.card_univ, Nat.mul_sub, mul_one]
  · intro p q hp hq i
    rw [hcoord] at hp hq
    simp [coordinationGame, hp, hq]
  · intro p q hp hq i
    rw [hdiv] at hp hq
    simp [divergenceGame, hp, hq]
