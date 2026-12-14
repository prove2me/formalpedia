-- Prove2me | solution 1 for HousingImprove.p_not_irrelevant
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-14T16:25:50.287823+00:00
-- url     : https://prove2.me/submissions/1ffabb2a-b24d-4590-bea5-660b22ac4c9b

import Mathlib
import Definitions.hex_de.hex_83.Def_HousingImprove_IsPImprovement
import Definitions.hex_da.hex_b0.Def_HousingImprove_Step
import Theorems.hex_af.hex_09.Thm_HousingImprove_distinct_improvers
import Theorems.hex_ec.hex_99.Thm_HousingImprove_init_subAllocation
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

private lemma card_subSources_eq_card_subSinks {M : Type u} [Fintype M]
    (H : Market M) (W : Set M) (Y : M → Option M) (hsub : IsSubAllocation H W Y) :
    letI := Classical.propDecidable
    (Finset.univ.filter (fun x => x ∈ subSources W Y)).card =
    (Finset.univ.filter (fun x => x ∈ subSinks W Y)).card := by
  classical
  let Wf : Finset M := Finset.univ.filter (fun x => x ∈ W)
  let dom : Finset M := Wf.filter (fun x => (Y x).isSome)
  let img : Finset M := Wf.filter (fun x => ∃ a, Y a = some x)
  have hVf : Finset.univ.filter (fun x => x ∈ subSinks W Y) = Wf.filter (fun x => ¬ (Y x).isSome) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Wf]
    show (x ∈ W ∧ Y x = none) ↔ x ∈ W ∧ ¬ (Y x).isSome
    cases Y x <;> simp
  have hUf : Finset.univ.filter (fun x => x ∈ subSources W Y) = Wf.filter (fun x => ¬ ∃ a, Y a = some x) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Wf]
    show (x ∈ W ∧ ∀ a, Y a ≠ some x) ↔ x ∈ W ∧ ¬ ∃ a, Y a = some x
    simp
  have h1 : dom.card + (Wf.filter (fun x => ¬ (Y x).isSome)).card = Wf.card :=
    Finset.card_filter_add_card_filter_not (s := Wf) (p := fun x => (Y x).isSome)
  have h2 : img.card + (Wf.filter (fun x => ¬ ∃ a, Y a = some x)).card = Wf.card :=
    Finset.card_filter_add_card_filter_not (s := Wf) (p := fun x => ∃ a, Y a = some x)
  have hbij : dom.card = img.card := by
    refine Finset.card_bij (fun a ha => (Y a).get (Finset.mem_filter.mp ha).2) ?_ ?_ ?_
    · intro a ha
      have hsome : (Y a).isSome := (Finset.mem_filter.mp ha).2
      have hYa : Y a = some ((Y a).get hsome) := (Option.some_get hsome).symm
      have hbW : (Y a).get hsome ∈ W := (hsub.1 a _ hYa).2.1
      simp only [img, Wf, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hbW, ⟨a, hYa⟩⟩
    · intro a₁ ha₁ a₂ ha₂ heq
      have h1' : Y a₁ = some ((Y a₁).get (Finset.mem_filter.mp ha₁).2) :=
        (Option.some_get _).symm
      have h2' : Y a₂ = some ((Y a₁).get (Finset.mem_filter.mp ha₁).2) := by
        rw [heq]
        exact (Option.some_get _).symm
      exact hsub.2 a₁ a₂ _ h1' h2'
    · intro b hb
      simp only [img, Wf, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      obtain ⟨_, a, hYa⟩ := hb
      have haW : a ∈ W := (hsub.1 a b hYa).1
      have ha_dom : a ∈ dom := by
        simp only [dom, Wf, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨haW, by simp [hYa]⟩
      refine ⟨a, ha_dom, ?_⟩
      have hget : some ((Y a).get (Finset.mem_filter.mp ha_dom).2) = some b := by
        rw [Option.some_get, hYa]
      exact Option.some.inj hget
  rw [hUf, hVf]
  omega

theorem solution {N : Type u} [Fintype N] (H H' : Market N) (p : N) (X : Equiv.Perm N)
    (hX : H.IsCore X) (hH : IsPImprovement p H H')
    (Q : Set N) (hQ : IsQChoice H H' X p Q) :
    (∀ s : HMState Q, HMReachable H' X p Q s → Sum.inl p ∉ s.R) ∧
    (∀ s : HMState Q, HMReachable H' X p Q s → s.IsTerminal →
      ∀ (XR : Equiv.Perm s.RN) (X' : N → N), s.IsOutput p XR X' →
        X p = X' p ∨ H.lt p (X p) (X' p)) := by
  classical
  have hp_not_R : ∀ s : HMState Q, HMReachable H' X p Q s → Sum.inl p ∉ s.R := by
    intro s hs
    induction hs with
    | refl => simp [hmInit]
    | tail hs₁ hstep ih =>
      rename_i s₁ _
      cases hstep with
      | step2a => exact ih
      | step2b => exact ih
      | step3 u u' hne hnoaug huU huV hYu =>
        intro hpR
        rcases Set.mem_insert_iff.mp hpR with hpu | hpR1
        · subst hpu
          have hinv := step_invariants H H' p X hX hH Q hQ s₁ hs₁
          have hcard := card_subSources_eq_card_subSinks (tildeMarket H' p Q) s₁.alive s₁.Y hinv.1
          have hUpos : 0 < (Finset.univ.filter (fun x => x ∈ s₁.U)).card := by
            refine Finset.card_pos.mpr ⟨.inl p, ?_⟩
            simp [huU]
          have hVpos : 0 < (Finset.univ.filter (fun x => x ∈ s₁.V)).card := by
            change 0 < (Finset.univ.filter (fun x => x ∈ subSinks s₁.alive s₁.Y)).card
            rw [← hcard]
            exact hUpos
          obtain ⟨v, hv⟩ := Finset.card_pos.mp hVpos
          have hvV : v ∈ s₁.V := (Finset.mem_filter.mp hv).2
          obtain ⟨q, rfl⟩ := hinv.2.1 hvV
          have hacc_qp : (tildeMarket H' p Q).Acceptable (.inr q) (.inl p) := by
            rintro (⟨_, _, hrel⟩ | ⟨hnot, _⟩)
            · cases hrel.1
            · exact hnot rfl
          have haug : s₁.Aug H' p (.inr q) (.inl p) :=
            ⟨hvV.1, huU.1, hacc_qp, Or.inl ⟨hvV, Sum.inr_ne_inl⟩⟩
          exact hnoaug (.inr q) (.inl p) huU haug
        · exact ih hpR1
  refine ⟨hp_not_R, ?_⟩
  intro s hs hT XR X' hout
  have hpR : Sum.inl p ∉ s.R := hp_not_R s hs
  have hpRN : p ∉ s.RN := hpR
  have hinv := step_invariants H H' p X hX hH Q hQ s hs
  have hp_notV : Sum.inl p ∉ s.V := by
    intro hV
    obtain ⟨q, hq⟩ := hinv.2.1 hV
    cases hq
  obtain ⟨c, hYp⟩ := Option.ne_none_iff_exists'.mp (fun h => hp_notV ⟨hpR, h⟩)
  have hacc_c : tildeAcc H' p Q (.inl p) c :=
    acceptable_imp_tildeAcc H' p X Q hQ.2 (hinv.1.1 _ _ hYp).2.2
  have hc_eq : c = .inl (X' p) := by
    have hX'p : X' p = tildeIota p c := hout.2 p c hpRN hYp
    cases c with
    | inl c₀ =>
      simp [tildeIota] at hX'p
      rw [hX'p]
    | inr q =>
      have hqp : q.1 = p := hacc_c
      exact absurd rfl (hQ.2 (hqp ▸ q.2)).1
  subst hc_eq
  have hp_notQ : p ∉ Q := fun hpQ => (hQ.2 hpQ).1 rfl
  have hY0 : (hmInit X Q).Y (.inl p) = some (.inl (X p)) := by simp [hmInit, hp_notQ]
  have hprop := proposition_2 H H' p X hX hH Q hQ (hmInit X Q) s
    Relation.ReflTransGen.refl hs (.inl p) hpR (.inl (X p)) (.inl (X' p)) hY0 hYp
  rcases hprop with heq | hlt
  · exact Or.inl (Sum.inl.inj heq)
  · right
    have hinit := init_subAllocation H H' p X hX hH Q hQ
    have hacc_Xp : tildeAcc H' p Q (.inl p) (.inl (X p)) :=
      acceptable_imp_tildeAcc H' p X Q hQ.2 (hinit.1.1 _ _ hY0).2.2
    have hltH' : H'.lt p (X p) (X' p) := by
      rcases hlt with ⟨_, _, hrel⟩ | ⟨hnot, _⟩
      · exact hrel
      · exact absurd hacc_Xp hnot
    have hpeq : H'.lt p = H.lt p := ((distinct_improvers p H H').1.mp hH).1
    rwa [hpeq] at hltH'
