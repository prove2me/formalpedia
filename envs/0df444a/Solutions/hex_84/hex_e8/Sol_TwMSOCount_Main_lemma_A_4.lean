-- Prove2me | solution 1 for TwMSOCount.Main.lemma_A_4
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T14:39:38.031131+00:00
-- url     : https://prove2.me/submissions/6ea99d49-6807-4410-b3b7-533dcb3ba29e

import Mathlib
import Definitions.hex_b6.hex_b4.Def_PlantedSubgraphLD_tw
import Definitions.hex_ab.hex_24.Def_TwMSOCount_Main_MSO2
import Definitions.hex_6e.hex_ac.Def_TwMSOCount_Main_Weights
import Definitions.hex_ef.hex_55.Def_TwMSOCount_Main_BGraph
import Definitions.hex_bd.hex_5d.Def_TwMSOCount_Main_Separator

set_option autoImplicit false

namespace TwMSOCount.Main.TWA4

open Classical

variable {V : Type} [Fintype V] (G : SimpleGraph V)

/-- Outer vertex boundary `∂A`. -/
noncomputable def bd (A : Set V) : Finset V :=
  Finset.univ.filter (fun v => v ∉ A ∧ ∃ a ∈ A, G.Adj a v)

variable {G}

theorem mem_bd {A : Set V} {v : V} : v ∈ bd G A ↔ v ∉ A ∧ ∃ a ∈ A, G.Adj a v := by
  unfold bd; simp

theorem exit (A : Set V) {u v : V} (p : G.Walk u v) (hu : u ∈ A) (hv : v ∉ A) :
    ∃ x ∈ p.support, x ∈ bd G A := by
  induction p with
  | nil => exact absurd hu hv
  | @cons a b c h q ih =>
    by_cases hb : b ∈ A
    · obtain ⟨x, hx, hxb⟩ := ih hb hv
      exact ⟨x, by simp [hx], hxb⟩
    · exact ⟨b, by simp, mem_bd.2 ⟨hb, a, hu, h⟩⟩

variable {T₁ T₂ : Finset V}

theorem T1_sub (Y : Finset V) (hY : IsTermSep G T₁ T₂ Y) : ∀ u ∈ T₁, u ∈ reachSide G T₁ Y := by
  intro u hu
  have hY1 : u ∉ Y := fun h => Finset.disjoint_left.1 hY.1 h (Finset.mem_union_left _ hu)
  exact ⟨hY1, u, hu, SimpleGraph.Walk.nil, fun x hx => by simp at hx; subst hx; exact hY1⟩

theorem T2_not (Y : Finset V) (hY : IsTermSep G T₁ T₂ Y) : ∀ v ∈ T₂, v ∉ reachSide G T₁ Y := by
  rintro v hv ⟨-, u, hu, p, hp⟩
  obtain ⟨x, hx, hxY⟩ := hY.2 u hu v hv p
  exact hp x hx hxY

theorem reach_extend (Y : Finset V) {a v : V} (ha : a ∈ reachSide G T₁ Y) (hadj : G.Adj a v)
    (hv : v ∉ Y) : v ∈ reachSide G T₁ Y := by
  obtain ⟨-, u, hu, p, hp⟩ := ha
  refine ⟨hv, u, hu, p.concat hadj, fun x hx => ?_⟩
  rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | rfl
  · exact hp x hx
  · exact hv

theorem bd_sub (Y : Finset V) : bd G (reachSide G T₁ Y) ⊆ Y := by
  intro v hv
  obtain ⟨hvn, a, ha, hadj⟩ := mem_bd.1 hv
  by_contra hvY
  exact hvn (reach_extend Y ha hadj hvY)

theorem no_adj (Y : Finset V) (hY : IsTermSep G T₁ T₂ Y) {a t : V}
    (ha : a ∈ reachSide G T₁ Y) (ht : t ∈ T₂) : ¬ G.Adj a t := by
  intro hadj
  have htY : t ∉ Y := fun h => Finset.disjoint_left.1 hY.1 h (Finset.mem_union_right _ ht)
  exact T2_not Y hY t ht (reach_extend Y ha hadj htY)

theorem sep_of_bd (A : Set V) (h1 : ∀ u ∈ T₁, u ∈ A) (h2 : ∀ v ∈ T₂, v ∉ A)
    (h3 : ∀ a ∈ A, ∀ t ∈ T₂, ¬ G.Adj a t) : IsTermSep G T₁ T₂ (bd G A) := by
  refine ⟨Finset.disjoint_left.2 fun v hv hvT => ?_, fun u hu v hv p => exit A p (h1 u hu) (h2 v hv)⟩
  obtain ⟨hvA, a, ha, hadj⟩ := mem_bd.1 hv
  rcases Finset.mem_union.1 hvT with h | h
  · exact hvA (h1 v h)
  · exact h3 a ha v h hadj

theorem submod (A B : Set V) :
    (bd G (A ∪ B)).card + (bd G (A ∩ B)).card ≤ (bd G A).card + (bd G B).card := by
  unfold bd
  simp only [Finset.card_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  split_ifs with h1 h2 h3 h4 <;> (try omega) <;> (exfalso; grind)

theorem min_eq_bd (Y : Finset V) (hY : IsMinSep G T₁ T₂ Y) : Y = bd G (reachSide G T₁ Y) := by
  refine le_antisymm (fun y hy => ?_) (bd_sub Y)
  have hyL : y ∉ reachSide G T₁ Y := fun h => h.1 hy
  refine mem_bd.2 ⟨hyL, ?_⟩
  by_contra hno
  push Not at hno
  have hsep : IsTermSep G T₁ T₂ (Y.erase y) := by
    refine ⟨Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hY.1.1, fun u hu v hv p => ?_⟩
    obtain ⟨x, hx, hxb⟩ := exit (reachSide G T₁ Y) p (T1_sub Y hY.1 u hu) (T2_not Y hY.1 v hv)
    refine ⟨x, hx, Finset.mem_erase.2 ⟨?_, bd_sub Y hxb⟩⟩
    rintro rfl
    obtain ⟨-, a, ha, hadj⟩ := mem_bd.1 hxb
    exact hno a ha hadj
  have := hY.2 _ hsep
  rw [Finset.card_erase_of_mem hy] at this
  have hpos : 0 < Y.card := Finset.card_pos.2 ⟨y, hy⟩
  omega

theorem walk_in_reach (Y : Finset V) {u v : V} (hu : u ∈ T₁) (p : G.Walk u v)
    (hp : ∀ x ∈ p.support, x ∉ Y) : ∀ x ∈ p.support, x ∈ reachSide G T₁ Y := by
  intro x hx
  refine ⟨hp x hx, u, hu, p.takeUntil x hx, fun z hz => hp z ?_⟩
  exact p.support_takeUntil_subset_support hx hz

theorem reach_bd_sup (A : Set V) (hA : ∀ a ∈ A, ∃ u ∈ T₁, ∃ p : G.Walk u a, ∀ x ∈ p.support, x ∈ A) :
    A ⊆ reachSide G T₁ (bd G A) := by
  intro a ha
  obtain ⟨u, hu, p, hp⟩ := hA a ha
  refine ⟨fun h => (mem_bd.1 h).1 ha, u, hu, p, fun x hx hxb => (mem_bd.1 hxb).1 (hp x hx)⟩

theorem reach_closed (Y : Finset V) :
    ∀ a ∈ reachSide G T₁ Y, ∃ u ∈ T₁, ∃ p : G.Walk u a, ∀ x ∈ p.support, x ∈ reachSide G T₁ Y := by
  rintro a ⟨-, u, hu, p, hp⟩
  exact ⟨u, hu, p, walk_in_reach Y hu p hp⟩

theorem main (hex : ∃ Y, IsTermSep G T₁ T₂ Y) : ∃! Y, IsFarthestMinSep G T₁ T₂ Y := by
  -- a minimum separator exists
  have hS : (Finset.univ.filter (fun Y : Finset V => IsTermSep G T₁ T₂ Y)).Nonempty := by
    obtain ⟨Y, hY⟩ := hex; exact ⟨Y, by simpa using hY⟩
  obtain ⟨Y0, hY0, hY0min⟩ := Finset.exists_min_image _ Finset.card hS
  have hmin0 : IsMinSep G T₁ T₂ Y0 :=
    ⟨by simpa using hY0, fun Z hZ => hY0min Z (by simpa using hZ)⟩
  have hM : (Finset.univ.filter (fun Y : Finset V => IsMinSep G T₁ T₂ Y)).Nonempty :=
    ⟨Y0, by simpa using hmin0⟩
  obtain ⟨Ys, hYs, hYsmax⟩ := Finset.exists_max_image _ (fun Y => (reachSide G T₁ Y).ncard) hM
  have hYs' : IsMinSep G T₁ T₂ Ys := by simpa using hYs
  have far : IsFarthestMinSep G T₁ T₂ Ys := by
    refine ⟨hYs', fun Z hZ => ?_⟩
    set A := reachSide G T₁ Ys ∪ reachSide G T₁ Z with hA
    have hW : IsTermSep G T₁ T₂ (bd G A) := by
      refine sep_of_bd A (fun u hu => Or.inl (T1_sub Ys hYs'.1 u hu)) (fun v hv h => ?_)
        (fun a ha t ht => ?_)
      · rcases h with h | h
        · exact T2_not Ys hYs'.1 v hv h
        · exact T2_not Z hZ.1 v hv h
      · rcases ha with h | h
        · exact no_adj Ys hYs'.1 h ht
        · exact no_adj Z hZ.1 h ht
    have hI : IsTermSep G T₁ T₂ (bd G (reachSide G T₁ Ys ∩ reachSide G T₁ Z)) := by
      refine sep_of_bd _ (fun u hu => ⟨T1_sub Ys hYs'.1 u hu, T1_sub Z hZ.1 u hu⟩)
        (fun v hv h => T2_not Ys hYs'.1 v hv h.1) (fun a ha t ht => no_adj Ys hYs'.1 ha.1 ht)
    have hsm := submod (G := G) (reachSide G T₁ Ys) (reachSide G T₁ Z)
    have c1 := Finset.card_le_card (bd_sub (G := G) (T₁ := T₁) Ys)
    have c2 := Finset.card_le_card (bd_sub (G := G) (T₁ := T₁) Z)
    have c3 := hYs'.2 _ hI
    have c4 := hYs'.2 _ hZ.1
    have c5 := hZ.2 _ hYs'.1
    have hWmin : IsMinSep G T₁ T₂ (bd G A) := by
      refine ⟨hW, fun Z' hZ' => ?_⟩
      have := hYs'.2 Z' hZ'
      rw [← hA] at hsm
      omega
    have hsupA : A ⊆ reachSide G T₁ (bd G A) := by
      apply reach_bd_sup
      rintro a (ha | ha)
      · obtain ⟨u, hu, p, hp⟩ := reach_closed Ys a ha
        exact ⟨u, hu, p, fun x hx => Or.inl (hp x hx)⟩
      · obtain ⟨u, hu, p, hp⟩ := reach_closed Z a ha
        exact ⟨u, hu, p, fun x hx => Or.inr (hp x hx)⟩
    have hle := hYsmax (bd G A) (by simpa using hWmin)
    have hsub : reachSide G T₁ Ys ⊆ reachSide G T₁ (bd G A) :=
      fun x hx => hsupA (Or.inl hx)
    have heq : reachSide G T₁ Ys = reachSide G T₁ (bd G A) :=
      Set.eq_of_subset_of_ncard_le hsub hle (Set.toFinite _)
    rw [heq]
    exact fun x hx => hsupA (Or.inr hx)
  refine ⟨Ys, far, fun Y hY => ?_⟩
  have h1 := hY.2 Ys far.1
  have h2 := far.2 Y hY.1
  have heq : reachSide G T₁ Y = reachSide G T₁ Ys := le_antisymm h2 h1
  rw [min_eq_bd Y hY.1, min_eq_bd Ys far.1, heq]

end TwMSOCount.Main.TWA4

open TwMSOCount.Main in
/-- Lemma A.4: unique farthest minimum separator. -/
theorem solution {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (T₁ T₂ : Finset V) (hT : Disjoint T₁ T₂) (hex : ∃ Y, IsTermSep G T₁ T₂ Y) :
    ∃! Y, IsFarthestMinSep G T₁ T₂ Y :=
  TwMSOCount.Main.TWA4.main hex

#print axioms solution
