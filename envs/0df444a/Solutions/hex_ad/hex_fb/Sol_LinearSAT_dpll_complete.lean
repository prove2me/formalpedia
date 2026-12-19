-- Prove2me | solution 1 for LinearSAT.dpll_complete
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-19T13:07:23.747864+00:00
-- url     : https://prove2.me/submissions/2cfb4e05-acac-4e74-ada8-ba4b5662bf24

import Definitions.hex_48.hex_69.Def_LinearSAT_DPLL

open LinearSAT

private theorem opposite_opposite (l : Literal) : opposite (opposite l) = l := by
  cases l with
  | mk i b => simp [opposite]

private theorem opposite_ne_self (l : Literal) : opposite l ≠ l := by
  cases l with
  | mk i b =>
    intro h
    have hb : (!b) = b := congrArg Prod.snd h
    cases b <;> simp at hb

private theorem consistent_insert {G : Clause} {l : Literal}
    (hG : Consistent G) (hopp : opposite l ∉ G) : Consistent (insert l G) := by
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hxG
  · intro hmem
    rcases Finset.mem_insert.mp hmem with heq | hmemG
    · exact opposite_ne_self x heq
    · exact hopp hmemG
  · intro hmem
    rcases Finset.mem_insert.mp hmem with heq | hmemG
    · have : l = opposite x := heq.symm
      have : opposite l = x := by rw [this, opposite_opposite]
      exact hopp (this ▸ hxG)
    · exact hG x hxG hmemG

private def cnfMeasure (D : CNF) : Nat :=
  D.card + ∑ c ∈ D, c.card

private theorem cnfMeasure_erase_lt {D : CNF} {c : Clause} (hc : c ∈ D) :
    cnfMeasure (D.erase c) < cnfMeasure D := by
  have hcard : (D.erase c).card < D.card := Finset.card_erase_lt_of_mem hc
  have hsum : ∑ x ∈ D.erase c, x.card ≤ ∑ x ∈ D, x.card := by
    have hsplit := Finset.add_sum_erase D (fun x : Clause => x.card) hc
    omega
  unfold cnfMeasure
  omega

private theorem cnfMeasure_reduce_lt {D : CNF} {c : Clause} {l : Literal}
    (hc : c ∈ D) (hl : l ∈ c) :
    cnfMeasure (insert (c.erase l) (D.erase c)) < cnfMeasure D := by
  by_cases hmem : c.erase l ∈ D.erase c
  · rw [Finset.insert_eq_of_mem hmem]
    exact cnfMeasure_erase_lt hc
  · have hcard_ins : (insert (c.erase l) (D.erase c)).card = (D.erase c).card + 1 :=
      Finset.card_insert_of_notMem hmem
    have hcard_er : (D.erase c).card + 1 = D.card := Finset.card_erase_add_one hc
    have hsum_ins : ∑ x ∈ insert (c.erase l) (D.erase c), x.card =
        (c.erase l).card + ∑ x ∈ D.erase c, x.card :=
      Finset.sum_insert hmem
    have hsum_split : c.card + ∑ x ∈ D.erase c, x.card = ∑ x ∈ D, x.card :=
      Finset.add_sum_erase D (fun x : Clause => x.card) hc
    have hcer : (c.erase l).card < c.card := Finset.card_erase_lt_of_mem hl
    unfold cnfMeasure
    omega

private theorem dpll_complete_aux :
    ∀ n : Nat, ∀ (G : Clause) (D : CNF),
      cnfMeasure D ≤ n → Consistent G → Compatible G D ∨ Refutes G D
  | 0, G, D, hle, hG => by
    have hcard : D.card = 0 := by
      unfold cnfMeasure at hle
      omega
    have hD : D = ∅ := Finset.card_eq_zero.mp hcard
    subst hD
    left
    refine ⟨fun i => decide ((i, true) ∈ G), ?_, ?_⟩
    · intro l hl
      cases l with
      | mk i b =>
        cases b
        · simp only [decide_eq_false_iff_not]
          exact hG (i, false) hl
        · simp [hl]
    · intro c hc
      exact False.elim ((Finset.notMem_empty c) hc)
  | n + 1, G, D, hle, hG => by
    by_cases hempty : (∅ : Clause) ∈ D
    · exact Or.inr (Refutes.conflict hempty)
    · by_cases hD0 : D = ∅
      · subst hD0
        left
        refine ⟨fun i => decide ((i, true) ∈ G), ?_, ?_⟩
        · intro l hl
          cases l with
          | mk i b =>
            cases b
            · simp only [decide_eq_false_iff_not]
              exact hG (i, false) hl
            · simp [hl]
        · intro c hc
          exact False.elim ((Finset.notMem_empty c) hc)
      · obtain ⟨c, hcD⟩ := Finset.nonempty_iff_ne_empty.mpr hD0
        have hcne : c.Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun h => hempty (h ▸ hcD))
        obtain ⟨l, hlc⟩ := hcne
        have hlt_er : cnfMeasure (D.erase c) ≤ n := by
          have := cnfMeasure_erase_lt hcD
          omega
        have hlt_red : cnfMeasure (insert (c.erase l) (D.erase c)) ≤ n := by
          have := cnfMeasure_reduce_lt hcD hlc
          omega
        by_cases hlG : l ∈ G
        · rcases dpll_complete_aux n G (D.erase c) hlt_er hG with ⟨v, hvG, hvD⟩ | hRef
          · left
            refine ⟨v, hvG, fun c' hc' => ?_⟩
            by_cases heq : c' = c
            · subst heq
              exact ⟨l, hlc, hvG l hlG⟩
            · exact hvD c' (Finset.mem_erase.mpr ⟨heq, hc'⟩)
          · exact Or.inr (Refutes.elim hlG hlc hcD hRef)
        · by_cases hoppG : opposite l ∈ G
          · rcases dpll_complete_aux n G (insert (c.erase l) (D.erase c)) hlt_red hG with
                ⟨v, hvG, hvD⟩ | hRef
            · left
              refine ⟨v, hvG, fun c' hc' => ?_⟩
              by_cases heq : c' = c
              · subst heq
                rcases hvD (c'.erase l) (Finset.mem_insert_self _ _) with ⟨l', hl', hv'⟩
                exact ⟨l', Finset.mem_of_mem_erase hl', hv'⟩
              · exact hvD c' (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨heq, hc'⟩))
            · right
              have hcl' : opposite (opposite l) ∈ c := by simpa [opposite_opposite] using hlc
              have hRef' : Refutes G (insert (c.erase (opposite (opposite l))) (D.erase c)) := by
                simpa [opposite_opposite] using hRef
              exact Refutes.reduce hoppG hcl' hcD hRef'
          · have hG1 : Consistent (insert l G) := consistent_insert hG hoppG
            have hG2 : Consistent (insert (opposite l) G) := by
              apply consistent_insert hG
              simpa [opposite_opposite] using hlG
            rcases dpll_complete_aux n (insert l G) (D.erase c) hlt_er hG1 with
                ⟨v, hvG1, hvD1⟩ | hRef1
            · left
              refine ⟨v, fun x hx => hvG1 x (Finset.mem_insert_of_mem hx), fun c' hc' => ?_⟩
              by_cases heq : c' = c
              · subst heq
                exact ⟨l, hlc, hvG1 l (Finset.mem_insert_self _ _)⟩
              · exact hvD1 c' (Finset.mem_erase.mpr ⟨heq, hc'⟩)
            · rcases dpll_complete_aux n (insert (opposite l) G)
                  (insert (c.erase l) (D.erase c)) hlt_red hG2 with
                  ⟨v, hvG2, hvD2⟩ | hRef2
              · left
                refine ⟨v, fun x hx => hvG2 x (Finset.mem_insert_of_mem hx), fun c' hc' => ?_⟩
                by_cases heq : c' = c
                · subst heq
                  rcases hvD2 (c'.erase l) (Finset.mem_insert_self _ _) with ⟨l', hl', hv'⟩
                  exact ⟨l', Finset.mem_of_mem_erase hl', hv'⟩
                · exact hvD2 c' (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨heq, hc'⟩))
              · right
                have hR1 : Refutes (insert l G) D :=
                  Refutes.elim (Finset.mem_insert_self _ _) hlc hcD hRef1
                have hcl' : opposite (opposite l) ∈ c := by simpa [opposite_opposite] using hlc
                have hRef2' : Refutes (insert (opposite l) G)
                    (insert (c.erase (opposite (opposite l))) (D.erase c)) := by
                  simpa [opposite_opposite] using hRef2
                have hR2 : Refutes (insert (opposite l) G) D :=
                  Refutes.reduce (Finset.mem_insert_self _ _) hcl' hcD hRef2'
                exact Refutes.split hR1 hR2

theorem solution (G : Clause) (D : CNF) (h : Consistent G) :
    Compatible G D ∨ Refutes G D :=
  dpll_complete_aux (cnfMeasure D) G D (le_refl _) h
