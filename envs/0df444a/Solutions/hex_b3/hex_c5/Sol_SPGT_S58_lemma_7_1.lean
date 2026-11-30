-- Prove2me | solution 1 for SPGT.S58.lemma_7_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:47:58.074378+00:00
-- url     : https://prove2.me/submissions/8b2651ac-632a-4dd2-91c3-8b2ac25e8833

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Theorems.hex_4f.hex_01.Thm_Menger_exists_separator_and_paths_of_not_adj

open SPGT

theorem solution {W : Type*} [Fintype W] [DecidableEq W] (J : SimpleGraph W) (hJ : IsThreeConn J)
    (c₁ c₂ x₁ x₂ : W) (hc : J.Adj c₁ c₂) (h₁ : J.Adj c₁ x₁) (h₂ : J.Adj c₁ x₂) (hx : x₁ ≠ x₂)
    (hx₁ : x₁ ≠ c₂) (hx₂ : x₂ ≠ c₂) :
    ∃ T₁ T₂ : List W, IsTrackIn J T₁ ∧ IsTrackIn J T₂ ∧
      T₁.head? = some c₁ ∧ T₂.head? = some c₁ ∧ T₁[1]? = some x₁ ∧ T₂[1]? = some x₂ ∧
      T₁.getLast? = some c₂ ∧ T₂.getLast? = some c₂ ∧
      ∀ z ∈ T₁, z ∈ T₂ → z = c₁ ∨ z = c₂ := by
  classical
  let J2 : SimpleGraph W :=
    { Adj := fun a b => J.Adj a b ∧ (a = c₁ → b = x₁ ∨ b = x₂) ∧ (b = c₁ → a = x₁ ∨ a = x₂)
      symm := ⟨fun a b h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun a h => h.1.ne rfl⟩ }
  have hJ2le : ∀ a b, J2.Adj a b → J.Adj a b := fun a b h => h.1
  have hc12 : c₁ ≠ c₂ := hc.ne
  have hnadj : ¬ J2.Adj c₁ c₂ := by
    rintro ⟨-, h, -⟩
    rcases h rfl with h | h
    · exact hx₁ h.symm
    · exact hx₂ h.symm
  obtain ⟨X, hc1X, hc2X, hsep, p, hpath, hdisj⟩ :=
    Menger.exists_separator_and_paths_of_not_adj J2 hc12 hnadj
  -- X has at least two elements
  have hcard : 2 ≤ X.card := by
    by_contra hlt
    push Not at hlt
    have : ∃ x, (x = x₁ ∨ x = x₂) ∧ x ∉ X := by
      by_contra hno
      push Not at hno
      have h1 := hno x₁ (Or.inl rfl)
      have h2 := hno x₂ (Or.inr rfl)
      have : ({x₁, x₂} : Finset W) ⊆ X := by
        intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
      have := Finset.card_le_card this
      rw [Finset.card_pair hx] at this
      omega
    obtain ⟨x, hxx, hxX⟩ := this
    have hcx : J.Adj c₁ x := by rcases hxx with rfl | rfl <;> assumption
    let S : Finset W := insert c₁ X
    have hS : S.card ≤ 2 := by
      calc S.card ≤ X.card + 1 := Finset.card_insert_le _ _
        _ ≤ 2 := by omega
    have hconn := hJ.2 S hS
    have hxS : x ∈ ((↑S : Set W)ᶜ) := by
      simp only [Set.mem_compl_iff, Finset.mem_coe, S, Finset.mem_insert, not_or]
      exact ⟨hcx.ne.symm, hxX⟩
    have hc2S : c₂ ∈ ((↑S : Set W)ᶜ) := by
      simp only [Set.mem_compl_iff, Finset.mem_coe, S, Finset.mem_insert, not_or]
      exact ⟨hc12.symm, hc2X⟩
    obtain ⟨q⟩ := hconn.preconnected ⟨x, hxS⟩ ⟨c₂, hc2S⟩
    let f : J.induce ((↑S : Set W)ᶜ) →g J2 :=
      { toFun := fun v => v.1
        map_rel' := by
          intro a b hab
          have ha : a.1 ≠ c₁ := by
            have := a.2; simp only [Set.mem_compl_iff, Finset.mem_coe, S, Finset.mem_insert,
              not_or] at this; exact this.1
          have hb : b.1 ≠ c₁ := by
            have := b.2; simp only [Set.mem_compl_iff, Finset.mem_coe, S, Finset.mem_insert,
              not_or] at this; exact this.1
          exact ⟨hab, fun h => absurd h ha, fun h => absurd h hb⟩ }
    have hcx2 : J2.Adj c₁ x := ⟨hcx, fun _ => hxx, fun h => absurd h hcx.ne.symm⟩
    let w : J2.Walk c₁ c₂ := SimpleGraph.Walk.cons hcx2 (q.map f)
    obtain ⟨z, hzX, hzw⟩ := hsep w
    simp only [w, SimpleGraph.Walk.support_cons, List.mem_cons, SimpleGraph.Walk.support_map,
      List.mem_map] at hzw
    rcases hzw with rfl | ⟨v, -, rfl⟩
    · exact hc1X hzX
    · have := v.2
      simp only [Set.mem_compl_iff, Finset.mem_coe, S, Finset.mem_insert, not_or] at this
      exact this.2 hzX
  -- second vertex of a walk from c₁ to c₂
  have hsecond : ∀ q : J2.Walk c₁ c₂, ∃ w, (w = x₁ ∨ w = x₂) ∧ q.support[1]? = some w := by
    intro q
    cases q with
    | nil => exact absurd rfl hc12
    | cons h q' =>
      rename_i w
      refine ⟨w, h.2.1 rfl, ?_⟩
      cases q' <;> simp
  let i0 : Fin X.card := ⟨0, by omega⟩
  let i1 : Fin X.card := ⟨1, by omega⟩
  have hi : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have htrack : ∀ i, IsTrackIn J (p i).support := by
    intro i
    refine ⟨SimpleGraph.Walk.support_ne_nil _, (hpath i).support_nodup, ?_⟩
    exact (SimpleGraph.Walk.isChain_adj_support (p i)).imp (fun a b h => h.1)
  have hhead : ∀ i, (p i).support.head? = some c₁ := by
    intro i; cases (p i) <;> simp
  have hlast : ∀ i, (p i).support.getLast? = some c₂ := by
    intro i
    rw [List.getLast?_eq_some_getLast (SimpleGraph.Walk.support_ne_nil _),
      SimpleGraph.Walk.getLast_support]
  obtain ⟨w0, hw0, hs0⟩ := hsecond (p i0)
  obtain ⟨w1, hw1, hs1⟩ := hsecond (p i1)
  have hmem : ∀ (l : List W) (w : W), l[1]? = some w → w ∈ l := fun l w h =>
    List.mem_of_getElem? h
  have hw01 : w0 ≠ w1 := by
    intro heq
    have := hdisj i0 i1 hi w0 (hmem _ _ hs0) (heq ▸ hmem _ _ hs1)
    rcases this with h | h
    · rcases hw0 with rfl | rfl
      · exact h₁.ne h.symm
      · exact h₂.ne h.symm
    · rcases hw0 with rfl | rfl
      · exact hx₁ h
      · exact hx₂ h
  rcases hw0 with rfl | rfl
  · have : w1 = x₂ := by rcases hw1 with rfl | rfl; exact absurd rfl hw01; rfl
    subst this
    exact ⟨_, _, htrack i0, htrack i1, hhead i0, hhead i1, hs0, hs1, hlast i0, hlast i1,
      fun z hz hz' => hdisj i0 i1 hi z hz hz'⟩
  · have : w1 = x₁ := by rcases hw1 with rfl | rfl; rfl; exact absurd rfl hw01
    subst this
    exact ⟨_, _, htrack i1, htrack i0, hhead i1, hhead i0, hs1, hs0, hlast i1, hlast i0,
      fun z hz hz' => hdisj i1 i0 hi.symm z hz hz'⟩
