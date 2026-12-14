-- Prove2me | solution 1 for HousingImprove.step_invariants
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-14T16:24:30.871252+00:00
-- url     : https://prove2.me/submissions/91154345-2044-42e5-bced-bf70d73a14d9

import Mathlib
import Definitions.hex_de.hex_83.Def_HousingImprove_IsPImprovement
import Definitions.hex_da.hex_b0.Def_HousingImprove_Step
import Theorems.hex_ec.hex_99.Thm_HousingImprove_init_subAllocation

open HousingImprove

universe u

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

private lemma step_preserves {N : Type u} (H' : Market N) (p : N) (Q : Set N)
    {s s' : HMState Q} (hsub : IsSubAllocation (tildeMarket H' p Q) s.alive s.Y)
    (hV : s.V ⊆ Set.range Sum.inr) (hstep : HMStep H' p Q s s') :
    IsSubAllocation (tildeMarket H' p Q) s'.alive s'.Y ∧ s'.V ⊆ Set.range Sum.inr := by
  classical
  cases hstep with
  | step2a a u u' hne hu haug haV hYa =>
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro x b hxb
      by_cases hxa : x = a
      · subst hxa
        simp only [Function.update_self, Option.some.injEq] at hxb
        subst hxb
        exact ⟨haug.1, haug.2.1, haug.2.2.1⟩
      · simp only [Function.update_of_ne hxa] at hxb
        exact hsub.1 x b hxb
    · intro x y c hxc hyc
      by_cases hxa : x = a <;> by_cases hya : y = a
      · rw [hxa, hya]
      · subst hxa
        simp only [Function.update_self, Option.some.injEq] at hxc
        subst hxc
        simp only [Function.update_of_ne hya] at hyc
        exact absurd hyc (hu.2 y)
      · subst hya
        simp only [Function.update_self, Option.some.injEq] at hyc
        subst hyc
        simp only [Function.update_of_ne hxa] at hxc
        exact absurd hxc (hu.2 x)
      · simp only [Function.update_of_ne hxa] at hxc
        simp only [Function.update_of_ne hya] at hyc
        exact hsub.2 x y c hxc hyc
    · intro v hv
      have hva : v ≠ a := by
        intro heq
        subst heq
        have hnone : Function.update s.Y v (some u) v = none := hv.2
        simp at hnone
      have hvV : v ∈ s.V := by
        refine ⟨hv.1, ?_⟩
        have hnone : Function.update s.Y a (some u) v = none := hv.2
        simpa [Function.update_of_ne hva] using hnone
      exact hV hvV
  | step2b a u hne hu haug haV =>
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro x b hxb
      by_cases hxa : x = a
      · subst hxa
        simp only [Function.update_self, Option.some.injEq] at hxb
        subst hxb
        exact ⟨haug.1, haug.2.1, haug.2.2.1⟩
      · simp only [Function.update_of_ne hxa] at hxb
        exact hsub.1 x b hxb
    · intro x y c hxc hyc
      by_cases hxa : x = a <;> by_cases hya : y = a
      · rw [hxa, hya]
      · subst hxa
        simp only [Function.update_self, Option.some.injEq] at hxc
        subst hxc
        simp only [Function.update_of_ne hya] at hyc
        exact absurd hyc (hu.2 y)
      · subst hya
        simp only [Function.update_self, Option.some.injEq] at hyc
        subst hyc
        simp only [Function.update_of_ne hxa] at hxc
        exact absurd hxc (hu.2 x)
      · simp only [Function.update_of_ne hxa] at hxc
        simp only [Function.update_of_ne hya] at hyc
        exact hsub.2 x y c hxc hyc
    · intro v hv
      have hva : v ≠ a := by
        intro heq
        subst heq
        have hnone : Function.update s.Y v (some u) v = none := hv.2
        simp at hnone
      have hvV : v ∈ s.V := by
        refine ⟨hv.1, ?_⟩
        have hnone : Function.update s.Y a (some u) v = none := hv.2
        simpa [Function.update_of_ne hva] using hnone
      exact hV hvV
  | step3 u u' hne hnoaug hu huV hYu =>
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro x b hxb
      have hxu : x ≠ u := by
        intro heq
        subst heq
        simp at hxb
      simp only [Function.update_of_ne hxu] at hxb
      have hxb' := hsub.1 x b hxb
      have hbu : b ≠ u := by
        intro heq
        subst heq
        exact hu.2 x hxb
      refine ⟨?_, ?_, hxb'.2.2⟩
      · show x ∉ insert u s.R
        simp [hxu, show x ∉ s.R from hxb'.1]
      · show b ∉ insert u s.R
        simp [hbu, show b ∉ s.R from hxb'.2.1]
    · intro x y c hxc hyc
      have hxu : x ≠ u := by
        intro heq; subst heq; simp at hxc
      have hyu : y ≠ u := by
        intro heq; subst heq; simp at hyc
      simp only [Function.update_of_ne hxu] at hxc
      simp only [Function.update_of_ne hyu] at hyc
      exact hsub.2 x y c hxc hyc
    · intro v hv
      have hvu : v ≠ u := by
        intro heq
        subst heq
        have : v ∉ insert v s.R := hv.1
        simp at this
      have hvalive : v ∈ s.alive := by
        have hv' : v ∉ insert u s.R := hv.1
        exact fun hR => hv' (Set.mem_insert_of_mem u hR)
      have hvnone : s.Y v = none := by
        have hnone : Function.update s.Y u none v = none := hv.2
        simpa [Function.update_of_ne hvu] using hnone
      exact hV ⟨hvalive, hvnone⟩

theorem solution {N : Type u} [Fintype N] (H H' : Market N) (p : N) (X : Equiv.Perm N)
    (hX : H.IsCore X) (hH : IsPImprovement p H H')
    (Q : Set N) (hQ : IsQChoice H H' X p Q) (s : HMState Q) (hs : HMReachable H' X p Q s) :
    IsSubAllocation (tildeMarket H' p Q) s.alive s.Y ∧
    s.V ⊆ Set.range Sum.inr ∧
    (¬ s.IsTerminal → ∃ s', HMStep H' p Q s s') := by
  classical
  have hinv : IsSubAllocation (tildeMarket H' p Q) s.alive s.Y ∧ s.V ⊆ Set.range Sum.inr := by
    induction hs with
    | refl =>
      have hinit := init_subAllocation H H' p X hX hH Q hQ
      have halive : (hmInit X Q).alive = Set.univ := by
        simp [HMState.alive, hmInit]
      refine ⟨?_, ?_⟩
      · simpa [halive] using hinit.1
      · intro v hv
        have : v ∈ subSinks Set.univ (hmInit X Q).Y := by
          simpa [HMState.V, halive] using hv
        rw [hinit.2.2] at this
        exact this
    | tail _ hstep ih =>
      exact step_preserves H' p Q ih.1 ih.2 hstep
  refine ⟨hinv.1, hinv.2, ?_⟩
  intro hnt
  have hne : s.U ≠ s.V := hnt
  by_cases haug : ∃ a u, u ∈ s.U ∧ s.Aug H' p a u
  · obtain ⟨a, u, hu, ha⟩ := haug
    by_cases haV : a ∈ s.V
    · exact ⟨_, HMStep.step2b s a u hne hu ha haV⟩
    · have hYa : s.Y a ≠ none := fun h => haV ⟨ha.1, h⟩
      obtain ⟨u', hu'⟩ := Option.ne_none_iff_exists'.mp hYa
      exact ⟨_, HMStep.step2a s a u u' hne hu ha haV hu'⟩
  · push Not at haug
    have hcard := card_subSources_eq_card_subSinks (tildeMarket H' p Q) s.alive s.Y hinv.1
    have hex : ∃ u, u ∈ s.U ∧ u ∉ s.V := by
      by_contra hno
      push Not at hno
      have hsubUV : Finset.univ.filter (fun x => x ∈ s.U) ⊆ Finset.univ.filter (fun x => x ∈ s.V) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact hno x hx
      have heqFin : Finset.univ.filter (fun x => x ∈ s.U) = Finset.univ.filter (fun x => x ∈ s.V) :=
        Finset.eq_of_subset_of_card_le hsubUV (le_of_eq hcard.symm)
      apply hne
      ext x
      have hx := Finset.ext_iff.mp heqFin x
      simpa using hx
    obtain ⟨u, huU, huV⟩ := hex
    have hYu : s.Y u ≠ none := fun h => huV ⟨huU.1, h⟩
    obtain ⟨u', hu'⟩ := Option.ne_none_iff_exists'.mp hYu
    exact ⟨_, HMStep.step3 s u u' hne haug huU huV hu'⟩
