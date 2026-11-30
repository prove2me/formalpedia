-- Prove2me | solution 1 for HarmonicRanking.Main.vertex_insertion
-- status  : ACCEPTED   (prove)
-- author  : @jdenwood
-- created : 2026-11-30T03:24:19.729818+00:00
-- url     : https://prove2.me/submissions/625f893b-3f53-492a-8b58-047bd81ec9b7

import Definitions.hex_aa.hex_c6.Def_HarmonicRanking_Main_Scan

set_option autoImplicit false

namespace Sol_HR_vertex_insertion

variable {L R : Type*}

/-- Invariant: matched lefts without `v` are matched with `v`; matched rights with `v`
are matched without `v`, apart from `v` itself. -/
def Inv (v : R) (M M' : Finset (L × R)) : Prop :=
  (∀ e ∈ M', ∃ f ∈ M, f.1 = e.1) ∧ (∀ e ∈ M, e.2 = v ∨ ∃ f ∈ M', f.2 = e.2)

theorem key {inst : DecidableEq (L × R)} (E E' : Finset (L × R)) (v : R)
    (hE' : ∀ e, e ∈ E' ↔ e ∈ E ∧ e.2 ≠ v)
    (F F' : Finset (L × R) → L × R → Finset (L × R))
    (hF1 : ∀ M e, (e ∈ E ∧ ∀ f ∈ M, f.1 ≠ e.1 ∧ f.2 ≠ e.2) → F M e = insert e M)
    (hF2 : ∀ M e, ¬ (e ∈ E ∧ ∀ f ∈ M, f.1 ≠ e.1 ∧ f.2 ≠ e.2) → F M e = M)
    (hG1 : ∀ M e, (e ∈ E' ∧ ∀ f ∈ M, f.1 ≠ e.1 ∧ f.2 ≠ e.2) → F' M e = insert e M)
    (hG2 : ∀ M e, ¬ (e ∈ E' ∧ ∀ f ∈ M, f.1 ≠ e.1 ∧ f.2 ≠ e.2) → F' M e = M) :
    ∀ (l : List (L × R)) (M M' : Finset (L × R)), Inv v M M' →
      Inv v (l.foldl F M) (l.foldl F' M') := by
  intro l
  induction l with
  | nil => intro M M' h; exact h
  | cons e l ih =>
    intro M M' h
    simp only [List.foldl_cons]
    apply ih
    obtain ⟨h1, h2⟩ := h
    by_cases c : e ∈ E ∧ ∀ f ∈ M, f.1 ≠ e.1 ∧ f.2 ≠ e.2
    · rw [hF1 M e c]
      by_cases c' : e ∈ E' ∧ ∀ f ∈ M', f.1 ≠ e.1 ∧ f.2 ≠ e.2
      · rw [hG1 M' e c']
        refine ⟨?_, ?_⟩
        · intro g hg
          rcases Finset.mem_insert.1 hg with rfl | hg
          · exact ⟨g, Finset.mem_insert_self _ _, rfl⟩
          · obtain ⟨f, hf, hfe⟩ := h1 g hg
            exact ⟨f, Finset.mem_insert_of_mem hf, hfe⟩
        · intro g hg
          rcases Finset.mem_insert.1 hg with rfl | hg
          · exact Or.inr ⟨g, Finset.mem_insert_self _ _, rfl⟩
          · rcases h2 g hg with h | ⟨f, hf, hfe⟩
            · exact Or.inl h
            · exact Or.inr ⟨f, Finset.mem_insert_of_mem hf, hfe⟩
      · rw [hG2 M' e c']
        refine ⟨?_, ?_⟩
        · intro g hg
          obtain ⟨f, hf, hfe⟩ := h1 g hg
          exact ⟨f, Finset.mem_insert_of_mem hf, hfe⟩
        · intro g hg
          rcases Finset.mem_insert.1 hg with rfl | hg
          · by_cases hv : g.2 = v
            · exact Or.inl hv
            · right
              have hmem : g ∈ E' := (hE' g).2 ⟨c.1, hv⟩
              by_contra hno
              apply c'
              refine ⟨hmem, fun f hf => ⟨?_, ?_⟩⟩
              · intro hfe
                obtain ⟨f2, hf2, hf2e⟩ := h1 f hf
                exact (c.2 f2 hf2).1 (hf2e.trans hfe)
              · intro hfe
                exact hno ⟨f, hf, hfe⟩
          · exact h2 g hg
    · rw [hF2 M e c]
      by_cases c' : e ∈ E' ∧ ∀ f ∈ M', f.1 ≠ e.1 ∧ f.2 ≠ e.2
      · rw [hG1 M' e c']
        refine ⟨?_, ?_⟩
        · intro g hg
          rcases Finset.mem_insert.1 hg with rfl | hg
          · have hgE := (hE' g).1 c'.1
            by_contra hno
            apply c
            refine ⟨hgE.1, fun f hf => ⟨fun hfe => hno ⟨f, hf, hfe⟩, ?_⟩⟩
            intro hfe
            rcases h2 f hf with h | ⟨f2, hf2, hf2e⟩
            · exact hgE.2 (hfe ▸ h)
            · exact (c'.2 f2 hf2).2 (hf2e.trans hfe)
          · exact h1 g hg
        · intro g hg
          rcases h2 g hg with h | ⟨f, hf, hfe⟩
          · exact Or.inl h
          · exact Or.inr ⟨f, Finset.mem_insert_of_mem hf, hfe⟩
      · rw [hG2 M' e c']
        exact ⟨h1, h2⟩

end Sol_HR_vertex_insertion

open HarmonicRanking.Main in
theorem solution
    {L R : Type*} [Fintype L] [Fintype R]
    (E : Finset (L × R)) (o : ScanOrder L R) (v : R) (z : L) (n : ℕ) :
    (∃ e ∈ greedy (withoutRight E v) (o.edges.take n), e.1 = z) →
    ∃ e ∈ greedy E (o.edges.take n), e.1 = z := by
  classical
  rintro ⟨e, he, hez⟩
  have hinv : Sol_HR_vertex_insertion.Inv v (greedy E (o.edges.take n))
      (greedy (withoutRight E v) (o.edges.take n)) := by
    unfold greedy
    refine Sol_HR_vertex_insertion.key (inst := ?_) E (withoutRight E v) v ?_ _ _
      (fun M e h => if_pos h) (fun M e h => if_neg h) (fun M e h => if_pos h)
      (fun M e h => if_neg h) _ _ _ ?_
    · intro e
      unfold withoutRight
      exact Finset.mem_filter
    · exact ⟨fun _ h => absurd h (Finset.notMem_empty _),
        fun _ h => absurd h (Finset.notMem_empty _)⟩
  obtain ⟨f, hf, hfe⟩ := hinv.1 e he
  exact ⟨f, hf, hfe.trans hez⟩
