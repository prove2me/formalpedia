-- Prove2me | solution 1 for HousingImprove.lemma_3_claim
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-14T16:25:11.430283+00:00
-- url     : https://prove2.me/submissions/a0656113-cfc7-4e43-bbdb-af19795d363f

import Mathlib
import Definitions.hex_de.hex_83.Def_HousingImprove_IsPImprovement
import Definitions.hex_da.hex_b0.Def_HousingImprove_Step
import Theorems.hex_af.hex_09.Thm_HousingImprove_distinct_improvers
import Theorems.hex_4f.hex_9d.Thm_HousingImprove_step_invariants
import Theorems.hex_91.hex_5f.Thm_HousingImprove_proposition_2

open HousingImprove

universe u

private lemma tildeAcc_refl {N : Type u} (H' : Market N) (p : N) (X : Equiv.Perm N)
    (Q : Set N) (hQ : Q ⊆ Qset H' X p) (x : Tilde Q) :
    tildeAcc H' p Q x x := by
  cases x with
  | inl a =>
    refine ⟨(H'.isStrictOrder a).irrefl a, ?_⟩
    rintro ⟨haQ, rfl⟩
    exact (hQ haQ).1 rfl
  | inr q => rfl

private lemma acceptable_imp_tildeAcc {N : Type u} (H' : Market N) (p : N) (X : Equiv.Perm N)
    (Q : Set N) (hQ : Q ⊆ Qset H' X p) {x y : Tilde Q}
    (hacc : (tildeMarket H' p Q).Acceptable x y) :
    tildeAcc H' p Q x y := by
  by_contra hnot
  exact hacc (Or.inr ⟨hnot, tildeAcc_refl H' p X Q hQ x⟩)

private lemma X_acceptable_H' {N : Type u} [Fintype N] (H H' : Market N) (p : N)
    (X : Equiv.Perm N) (hX : H.IsCore X) (hH : IsPImprovement p H H') (a : N) :
    H'.Acceptable a (X a) := by
  have hchar := (distinct_improvers p H H').1.mp hH
  intro hlt
  by_cases hap : a = p
  · subst hap
    rw [hchar.1] at hlt
    exact hX.1 a hlt
  · by_cases hXp : X a = p
    · rw [hXp] at hlt
      have hHlt := (hchar.2 a hap).2.2 a hlt
      rw [← hXp] at hHlt
      exact hX.1 a hHlt
    · have hHlt := ((hchar.2 a hap).1 (X a) a hXp hap).mp hlt
      exact hX.1 a hHlt

private lemma tildeAcc_inl_imp_H'_acc {N : Type u} [Fintype N] (H H' : Market N) (p : N)
    (X : Equiv.Perm N) (hX : H.IsCore X) (hH : IsPImprovement p H H')
    (Q : Set N) (hQ : Q ⊆ Qset H' X p) {a : N} {c : Tilde Q}
    (hacc : tildeAcc H' p Q (.inl a) c) :
    H'.Acceptable a (tildeIota p c) := by
  cases c with
  | inl c₀ => exact hacc.1
  | inr q =>
    have hqa : q.1 = a := hacc
    have haQ : a ∈ Q := hqa ▸ q.2
    have hXp : H'.lt a (X a) p := (hQ haQ).2
    intro hpa
    exact X_acceptable_H' H H' p X hX hH a ((H'.isStrictOrder a).trans (X a) p a hXp hpa)

theorem solution {N : Type u} [Fintype N] (H H' : Market N) (p : N) (X : Equiv.Perm N)
    (hX : H.IsCore X) (hH : IsPImprovement p H H')
    (Q : Set N) (hQ : IsQChoice H H' X p Q) (s : HMState Q) (hs : HMReachable H' X p Q s) (hT : s.IsTerminal)
    (XR : Equiv.Perm s.RN) (X' : N → N) (hout : s.IsOutput p XR X') (a b : N) (ha : a ∉ s.RN)
    (hab : H'.lt a (X' a) b) :
    ¬ (a ∈ Q ∧ b = p) ∧
    ∃ c, s.Y (Sum.inl a) = some c ∧ (tildeMarket H' p Q).lt (Sum.inl a) c (Sum.inl b) := by
  have hinv := step_invariants H H' p X hX hH Q hQ s hs
  have ha_alive : Sum.inl a ∈ s.alive := ha
  have ha_notV : Sum.inl a ∉ s.V := by
    intro hV
    obtain ⟨q, hq⟩ := hinv.2.1 hV
    cases hq
  have hYa_ne : s.Y (.inl a) ≠ none := fun h => ha_notV ⟨ha_alive, h⟩
  obtain ⟨c, hYa⟩ := Option.ne_none_iff_exists'.mp hYa_ne
  have hX'a : X' a = tildeIota p c := hout.2 a c ha hYa
  have hnot_qp : ¬ (a ∈ Q ∧ b = p) := by
    rintro ⟨haQ, hbp⟩
    rw [hbp] at hab
    have hY0 : (hmInit X Q).Y (.inl a) = some (.inr ⟨a, haQ⟩) := by simp [hmInit, haQ]
    have hprop := proposition_2 H H' p X hX hH Q hQ (hmInit X Q) s
      Relation.ReflTransGen.refl hs (.inl a) ha (.inr ⟨a, haQ⟩) c hY0 hYa
    rcases hprop with heq | hlt
    · rw [hX'a, ← heq] at hab
      exact (H'.isStrictOrder a).irrefl p hab
    · have hacc_q : tildeAcc H' p Q (.inl a) (.inr ⟨a, haQ⟩) := rfl
      have hrel : tildeRel H' p Q (.inl a) (.inr ⟨a, haQ⟩) c := by
        rcases hlt with ⟨_, _, hrel⟩ | ⟨hnot, _⟩
        · exact hrel
        · exact absurd hacc_q hnot
      have hpX' : H'.lt a p (X' a) := by
        simpa [tildeRel, tildeIota, hX'a] using hrel
      exact (H'.isStrictOrder a).irrefl p ((H'.isStrictOrder a).trans p (X' a) p hpX' hab)
  refine ⟨hnot_qp, c, hYa, ?_⟩
  have hacc_c : tildeAcc H' p Q (.inl a) c :=
    acceptable_imp_tildeAcc H' p X Q hQ.2 (hinv.1.1 _ _ hYa).2.2
  have hacc_H'c : H'.Acceptable a (tildeIota p c) :=
    tildeAcc_inl_imp_H'_acc H H' p X hX hH Q hQ.2 hacc_c
  have hab_iota : H'.lt a (tildeIota p c) b := by rwa [← hX'a]
  have hacc_H'b : H'.Acceptable a b := by
    intro hba
    exact hacc_H'c ((H'.isStrictOrder a).trans (tildeIota p c) b a hab_iota hba)
  have hacc_b : tildeAcc H' p Q (.inl a) (.inl b) := ⟨hacc_H'b, hnot_qp⟩
  exact Or.inl ⟨hacc_c, hacc_b, hab_iota⟩
