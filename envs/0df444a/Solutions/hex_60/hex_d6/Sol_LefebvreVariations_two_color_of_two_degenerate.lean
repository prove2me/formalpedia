-- Prove2me | solution 1 for LefebvreVariations.two_color_of_two_degenerate
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T20:19:52.410178+00:00
-- url     : https://prove2.me/submissions/006bd732-e80d-4197-b74b-bed033379e67

import Definitions.hex_9a.hex_39.Def_opg169_planar_dichromatic



theorem tc2d_pred.{u} {V : Type u} (R : V → V → Prop) (v : V) :
    ∀ (l : List V) (z : V), List.IsChain R (z :: l) → v ∈ l → ∃ a ∈ z :: l, R a v := by
  intro l
  induction l with
  | nil => intro z _ h; simp at h
  | cons c l ih =>
    intro z hc hv
    rw [List.isChain_cons_cons] at hc
    rcases List.mem_cons.1 hv with rfl | hv
    · exact ⟨z, List.mem_cons_self, hc.1⟩
    · obtain ⟨a, ha, hR⟩ := ih c hc.2 hv
      exact ⟨a, List.mem_cons_of_mem _ ha, hR⟩

theorem tc2d_succ.{u} {V : Type u} (R : V → V → Prop) (v : V) :
    ∀ (l : List V) (z : V), List.IsChain R (l ++ [z]) → v ∈ l → ∃ b ∈ l ++ [z], R v b := by
  intro l
  induction l with
  | nil => intro z _ h; simp at h
  | cons c l ih =>
    intro z hc hv
    cases l with
    | nil =>
      simp at hv; subst hv
      simp [List.isChain_cons_cons] at hc
      exact ⟨z, by simp, hc⟩
    | cons d l =>
      rw [List.cons_append, List.cons_append, List.isChain_cons_cons] at hc
      rcases List.mem_cons.1 hv with rfl | hv
      · exact ⟨d, by simp, hc.1⟩
      · obtain ⟨b, hb, hR⟩ := ih z (by simpa using hc.2) hv
        exact ⟨b, List.mem_cons_of_mem _ hb, hR⟩

theorem tc2d_nbrs.{u} {V : Type u} (D : OPG169.Digraph V) (vs : List V)
    (h : OPG169.IsDirectedCycle D vs) (v : V) (hv : v ∈ vs) :
    (∃ a ∈ vs, D a v) ∧ (∃ b ∈ vs, D v b) := by
  obtain ⟨x, y, middle, rfl, -, -, hc, hyx⟩ := h
  have hc' : List.IsChain D (x :: (middle ++ [y])) := hc
  constructor
  · by_cases hvx : v = x
    · subst hvx; exact ⟨y, by simp, hyx⟩
    · have : v ∈ middle ++ [y] := by
        rcases List.mem_cons.1 hv with h | h
        · exact absurd h hvx
        · exact h
      exact tc2d_pred D v _ x hc' this
  · have hc2 : List.IsChain D ((x :: middle) ++ [y]) := by simpa using hc'
    by_cases hvy : v = y
    · subst hvy; exact ⟨x, by simp, hyx⟩
    · have : v ∈ x :: middle := by
        have : v ∈ (x :: middle) ++ [y] := by simpa using hv
        simpa [hvy] using this
      obtain ⟨b, hb, hR⟩ := tc2d_succ D v _ y hc2 this
      exact ⟨b, by simpa using hb, hR⟩

theorem tc2d_main.{u} {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : OPG169.Digraph V) (horientation : OPG169.IsOrientationOf D G)
    (hdeg : ∀ S : Finset V, S.Nonempty → ∃ v ∈ S, (S.filter (G.Adj v)).card ≤ 2)
    (S : Finset V) :
    ∃ c : V → Fin 2, ∀ k : Fin 2, ∀ vs : List V, OPG169.IsDirectedCycle D vs →
      (∀ u ∈ vs, u ∈ S) → (∀ u ∈ vs, c u = k) → False := by
  classical
  obtain ⟨hirr, hadj, hor⟩ := horientation
  induction S using Finset.strongInduction with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · refine ⟨fun _ => 0, fun k vs hvs hS _ => ?_⟩
      obtain ⟨x, y, middle, rfl, -⟩ := hvs
      exact absurd (hS x (by simp)) (by simp)
    obtain ⟨v, hvS, hcard⟩ := hdeg S hne
    obtain ⟨c, hc⟩ := ih (S.erase v) (Finset.erase_ssubset hvS)
    set N := S.filter (G.Adj v) with hN
    have hsplit : (N.filter (fun u => c u = 0)).card + (N.filter (fun u => ¬ c u = 0)).card
        = N.card := Finset.card_filter_add_card_filter_not _
    obtain ⟨k0, hk0⟩ : ∃ k0 : Fin 2, (N.filter (fun u => c u = k0)).card ≤ 1 := by
      by_cases h0 : (N.filter (fun u => c u = 0)).card ≤ 1
      · exact ⟨0, h0⟩
      · refine ⟨1, ?_⟩
        have : N.filter (fun u => c u = 1) = N.filter (fun u => ¬ c u = 0) := by
          ext u; simp only [Finset.mem_filter]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h2]; decide⟩
          · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
        rw [this]; omega
    refine ⟨Function.update c v k0, fun k vs hvs hS hcol => ?_⟩
    by_cases hv : v ∈ vs
    · obtain ⟨⟨a, ha, hav⟩, ⟨b, hb, hvb⟩⟩ := tc2d_nbrs D vs hvs v hv
      have hkv : k0 = k := by simpa using hcol v hv
      have hav' : a ≠ v := fun h => hirr v (h ▸ hav)
      have hbv : b ≠ v := fun h => hirr v (h ▸ hvb)
      have hab : a ≠ b := fun h => (hor (hadj hvb)).2 ⟨hvb, h ▸ hav⟩
      have hca : c a = k0 := by
        have := hcol a ha; rw [Function.update_of_ne hav'] at this; rw [this, hkv]
      have hcb : c b = k0 := by
        have := hcol b hb; rw [Function.update_of_ne hbv] at this; rw [this, hkv]
      have hsub : ({a, b} : Finset V) ⊆ N.filter (fun u => c u = k0) := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        simp only [hN, Finset.mem_filter]
        rcases hu with rfl | rfl
        · exact ⟨⟨hS _ ha, (hadj hav).symm⟩, hca⟩
        · exact ⟨⟨hS _ hb, hadj hvb⟩, hcb⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_pair hab] at this
      omega
    · refine hc k vs hvs (fun u hu => ?_) (fun u hu => ?_)
      · exact Finset.mem_erase.2 ⟨fun h => hv (h ▸ hu), hS u hu⟩
      · have hne : u ≠ v := fun h => hv (h ▸ hu)
        simpa [Function.update_of_ne hne] using hcol u hu

theorem solution.{u} {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : OPG169.Digraph V) (hplanar : OPG169.IsPlanar G) (horientation : OPG169.IsOrientationOf D G)
    (hdeg : ∀ S : Finset V, S.Nonempty →
      ∃ v ∈ S, (S.filter (G.Adj v)).card ≤ 2) :
    OPG169.HasAcyclicTwoColoring D := by
  obtain ⟨c, hc⟩ := tc2d_main G D horientation hdeg Finset.univ
  exact ⟨c, fun k ⟨vs, hvs, hcol⟩ => hc k vs hvs (fun u _ => Finset.mem_univ u) hcol⟩
