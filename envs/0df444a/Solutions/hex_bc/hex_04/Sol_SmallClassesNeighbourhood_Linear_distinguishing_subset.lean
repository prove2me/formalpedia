-- Prove2me | solution 1 for SmallClassesNeighbourhood.Linear.distinguishing_subset
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:19:07.530488+00:00
-- url     : https://prove2.me/submissions/e9cdb47a-8d63-4b99-b130-69fe266aad9d

import Definitions.hex_d5.hex_88.Def_SmallClassesNeighbourhood_Linear_graphBasics

set_option autoImplicit false

open SmallClassesNeighbourhood.Linear

private theorem a179_trace_eq_iff {V : Type} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) (A : Finset V) (b c : V) :
    trace F A b = trace F A c ↔ ∀ a ∈ A, F.Adj b a ↔ F.Adj c a := by
  classical
  constructor
  · intro h a ha
    simpa only [trace, Finset.mem_filter, ha, true_and] using (Finset.ext_iff.mp h a)
  · intro h
    ext a
    simp only [trace, Finset.mem_filter]
    exact and_congr_right (h a)

private theorem a179_small_distinguishing {V : Type} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) (A B : Finset V) (hB : B.Nonempty) (hdiv : Diverse F A B) :
    ∃ D : Finset V, D ⊆ A ∧ D.card ≤ B.card - 1 ∧ Diverse F D B := by
  classical
  revert hB hdiv
  refine Finset.strongInductionOn B ?_
  intro B ih hB hdiv
  by_cases hsmall : B.card ≤ 1
  · refine ⟨∅, Finset.empty_subset _, by simp, ?_⟩
    intro b hb c hc _
    exact (Finset.card_le_one.mp hsmall) b hb c hc
  have htwo : 1 < B.card := by omega
  obtain ⟨b, hb, c, hc, hbc⟩ := Finset.one_lt_card.mp htwo
  have hw : ∃ a ∈ A, ¬ (F.Adj b a ↔ F.Adj c a) := by
    by_contra h
    simp only [not_exists, not_and, not_not] at h
    exact hbc (hdiv hb hc ((a179_trace_eq_iff F A b c).mpr h))
  obtain ⟨a, ha, hdiff⟩ := hw
  let B₀ := B.filter (fun b => F.Adj b a)
  let B₁ := B.filter (fun b => ¬ F.Adj b a)
  have hB₀ : B₀.Nonempty := by
    by_cases hba : F.Adj b a
    · exact ⟨b, Finset.mem_filter.mpr ⟨hb, hba⟩⟩
    · have hca : F.Adj c a := by
        by_contra hn
        exact hdiff (iff_of_false hba hn)
      exact ⟨c, Finset.mem_filter.mpr ⟨hc, hca⟩⟩
  have hB₁ : B₁.Nonempty := by
    by_cases hba : F.Adj b a
    · have hca : ¬ F.Adj c a := by
        intro hca
        exact hdiff (iff_of_true hba hca)
      exact ⟨c, Finset.mem_filter.mpr ⟨hc, hca⟩⟩
    · exact ⟨b, Finset.mem_filter.mpr ⟨hb, hba⟩⟩
  have hB₀lt : B₀ ⊂ B := by
    obtain ⟨v, hv⟩ := hB₁
    exact Finset.filter_ssubset.mpr ⟨v, (Finset.mem_filter.mp hv).1,
      (Finset.mem_filter.mp hv).2⟩
  have hB₁lt : B₁ ⊂ B := by
    obtain ⟨v, hv⟩ := hB₀
    exact Finset.filter_ssubset.mpr ⟨v, (Finset.mem_filter.mp hv).1,
      not_not.mpr (Finset.mem_filter.mp hv).2⟩
  have hdiv₀ : Diverse F A B₀ := fun x hx y hy h =>
    hdiv (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 h
  have hdiv₁ : Diverse F A B₁ := fun x hx y hy h =>
    hdiv (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 h
  obtain ⟨D₀, hD₀A, hD₀card, hD₀div⟩ := ih B₀ hB₀lt hB₀ hdiv₀
  obtain ⟨D₁, hD₁A, hD₁card, hD₁div⟩ := ih B₁ hB₁lt hB₁ hdiv₁
  refine ⟨insert a (D₀ ∪ D₁), Finset.insert_subset ha (Finset.union_subset hD₀A hD₁A), ?_, ?_⟩
  · have hins := Finset.card_insert_le a (D₀ ∪ D₁)
    have hun := Finset.card_union_le D₀ D₁
    have hsum : B₀.card + B₁.card = B.card := Finset.card_filter_add_card_filter_not _
    have hpos₀ := hB₀.card_pos
    have hpos₁ := hB₁.card_pos
    omega
  · intro x hx y hy htrace
    have hrel := (a179_trace_eq_iff F _ x y).mp htrace
    have haxy := hrel a (Finset.mem_insert_self _ _)
    by_cases hxa : F.Adj x a
    · apply hD₀div (Finset.mem_filter.mpr ⟨hx, hxa⟩)
        (Finset.mem_filter.mpr ⟨hy, haxy.mp hxa⟩)
      apply (a179_trace_eq_iff F D₀ x y).mpr
      intro v hv
      exact hrel v (Finset.mem_insert_of_mem (Finset.mem_union_left _ hv))
    · apply hD₁div (Finset.mem_filter.mpr ⟨hx, hxa⟩)
        (Finset.mem_filter.mpr ⟨hy, fun hya => hxa (haxy.mpr hya)⟩)
      apply (a179_trace_eq_iff F D₁ x y).mpr
      intro v hv
      exact hrel v (Finset.mem_insert_of_mem (Finset.mem_union_right _ hv))

private theorem a179_minimal_mutual {V : Type} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) (D B : Finset V) (hdiv : Diverse F D B) :
    ∃ C : Finset V, C ⊆ D ∧ C.card ≤ D.card ∧ Diverse F C B ∧ Diverse F B C := by
  classical
  have hex : ∃ k : ℕ, ∃ C : Finset V, C ⊆ D ∧ Diverse F C B ∧ C.card = k :=
    ⟨D.card, D, Finset.Subset.refl _, hdiv, rfl⟩
  obtain ⟨C, hCD, hCdiv, hCk⟩ := Nat.find_spec hex
  have hmin (U : Finset V) (hUD : U ⊆ D) (hUdiv : Diverse F U B) : C.card ≤ U.card := by
    rw [hCk]
    exact Nat.find_min' hex ⟨U, hUD, hUdiv, rfl⟩
  refine ⟨C, hCD, hmin D (Finset.Subset.refl _) hdiv, hCdiv, ?_⟩
  intro x hx y hy hxy
  by_contra hne
  have herase : Diverse F (C.erase x) B := by
    intro b hb c hc hbc
    apply hCdiv hb hc
    apply (a179_trace_eq_iff F C b c).mpr
    intro a ha
    have hrel := (a179_trace_eq_iff F (C.erase x) b c).mp hbc
    by_cases hax : a = x
    · subst a
      have hyerase : y ∈ C.erase x := Finset.mem_erase.mpr ⟨Ne.symm hne, hy⟩
      have hby := hrel y hyerase
      have hxb := (a179_trace_eq_iff F B x y).mp hxy b hb
      have hxc := (a179_trace_eq_iff F B x y).mp hxy c hc
      constructor
      · intro hbx
        have hbyAdj : F.Adj b y := (hxb.mp hbx.symm).symm
        have hcyAdj : F.Adj c y := hby.mp hbyAdj
        exact (hxc.mpr hcyAdj.symm).symm
      · intro hcx
        have hcyAdj : F.Adj c y := (hxc.mp hcx.symm).symm
        have hbyAdj : F.Adj b y := hby.mpr hcyAdj
        exact (hxb.mpr hbyAdj.symm).symm
    · exact hrel a (Finset.mem_erase.mpr ⟨hax, ha⟩)
  have hbound := hmin (C.erase x) ((Finset.erase_subset _ _).trans hCD) herase
  have hcard := Finset.card_erase_lt_of_mem hx
  omega

theorem solution {V : Type} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) (A B : Finset V) (hparts : Bipartition F A B)
    (hA : A.Nonempty) (hB : B.Nonempty) (hdiv : Diverse F A B) :
    ∃ A' : Finset V, A' ⊆ A ∧ A'.card ≤ B.card - 1 ∧ Diverse F A' B ∧ Diverse F B A' := by
  obtain ⟨D, hDA, hDcard, hDdiv⟩ := a179_small_distinguishing F A B hB hdiv
  obtain ⟨C, hCD, hCcard, hCdiv, hBCdiv⟩ := a179_minimal_mutual F D B hDdiv
  exact ⟨C, hCD.trans hDA, hCcard.trans hDcard, hCdiv, hBCdiv⟩

