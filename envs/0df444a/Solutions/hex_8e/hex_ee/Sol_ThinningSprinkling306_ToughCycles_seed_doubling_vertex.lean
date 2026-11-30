-- Prove2me | solution 1 for ThinningSprinkling306.ToughCycles.seed_doubling_vertex
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:52:01.585644+00:00
-- url     : https://prove2.me/submissions/1a0c7ac2-8a92-40b8-80b1-ce937ee9848d

import Definitions.hex_5f.hex_31.Def_ThinningSprinkling306_ToughCycles_Sprinkling

open ThinningSprinkling306.ToughCycles

namespace DETAux

variable {n : ℕ} {G : SimpleGraph (Fin n)}

lemma reach_iff {s : Set (Fin n)} {a b : Fin n} (ha : a ∈ s) (hb : b ∈ s) :
    (G.induce s).Reachable ⟨a, ha⟩ ⟨b, hb⟩ ↔ ∃ w : G.Walk a b, ∀ x ∈ w.support, x ∈ s := by
  constructor
  · rintro ⟨p⟩
    let q := p.map (SimpleGraph.Embedding.induce s).toHom
    have hq : ∀ x ∈ q.support, x ∈ s := by
      intro x hx
      simp only [q, SimpleGraph.Walk.support_map, List.mem_map] at hx
      obtain ⟨y, -, rfl⟩ := hx
      exact y.2
    exact ⟨q, hq⟩
  · rintro ⟨w, hw⟩
    exact ⟨w.induce s hw⟩

lemma mem_component {W : Finset (Fin n)} {v u : Fin n} :
    u ∈ component G W v ↔ ∃ (hv : v ∈ W) (hu : u ∈ W),
      (G.induce (W : Set (Fin n))).Reachable ⟨v, hv⟩ ⟨u, hu⟩ := by
  unfold component
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨-, h⟩; exact h
  · rintro ⟨hv, hu, h⟩; exact ⟨hu, hv, hu, h⟩

lemma mem_component_iff_walk {W : Finset (Fin n)} {v u : Fin n} :
    u ∈ component G W v ↔ v ∈ W ∧ ∃ w : G.Walk v u, ∀ x ∈ w.support, x ∈ W := by
  rw [mem_component]
  constructor
  · rintro ⟨hv, hu, h⟩
    exact ⟨hv, (reach_iff (s := (W : Set (Fin n))) hv hu).1 h⟩
  · rintro ⟨hv, w, hw⟩
    have hu : u ∈ W := hw u w.end_mem_support
    exact ⟨hv, hu, (reach_iff (s := (W : Set (Fin n))) hv hu).2 ⟨w, hw⟩⟩

lemma self_mem_component {W : Finset (Fin n)} {v : Fin n} (hv : v ∈ W) :
    v ∈ component G W v :=
  mem_component.2 ⟨hv, hv, SimpleGraph.Reachable.refl _⟩

lemma component_subset (W : Finset (Fin n)) (v : Fin n) : component G W v ⊆ W := by
  intro u hu
  obtain ⟨_, hu, _⟩ := mem_component.1 hu
  exact hu

lemma mem_component_symm {W : Finset (Fin n)} {v u : Fin n} (h : u ∈ component G W v) :
    v ∈ component G W u := by
  obtain ⟨hv, hu, hr⟩ := mem_component.1 h
  exact mem_component.2 ⟨hu, hv, hr.symm⟩

lemma mem_component_trans {W : Finset (Fin n)} {v u x : Fin n} (h : u ∈ component G W v)
    (h' : x ∈ component G W u) : x ∈ component G W v := by
  obtain ⟨hv, hu, hr⟩ := mem_component.1 h
  obtain ⟨hu', hx, hr'⟩ := mem_component.1 h'
  exact mem_component.2 ⟨hv, hx, hr.trans hr'⟩

lemma component_eq_of_mem {W : Finset (Fin n)} {v u : Fin n} (h : u ∈ component G W v) :
    component G W u = component G W v := by
  ext x
  constructor
  · intro hx; exact mem_component_trans h hx
  · intro hx; exact mem_component_trans (mem_component_symm h) hx

lemma component_mono {W W' : Finset (Fin n)} (hWW : W ⊆ W') (v : Fin n) :
    component G W v ⊆ component G W' v := by
  intro u hu
  rw [mem_component_iff_walk] at hu ⊢
  obtain ⟨hv, w, hw⟩ := hu
  exact ⟨hWW hv, w, fun x hx => hWW (hw x hx)⟩

lemma component_eq_of_common {W : Finset (Fin n)} {u w x : Fin n} (hu : x ∈ component G W u)
    (hw : x ∈ component G W w) : component G W u = component G W w := by
  rw [← component_eq_of_mem hu, ← component_eq_of_mem hw]

end DETAux

open DETAux

lemma exposed_mono {n : ℕ} (U : ℕ → Finset (Fin n)) {i j : ℕ} (h : i ≤ j) :
    exposed U i ⊆ exposed U j := by
  unfold exposed
  intro x hx
  simp only [Finset.mem_biUnion, Finset.mem_range] at hx ⊢
  obtain ⟨a, ha, hx⟩ := hx
  exact ⟨a, by omega, hx⟩

lemma U0_sub_exposed {n : ℕ} (U : ℕ → Finset (Fin n)) (i : ℕ) : U 0 ⊆ exposed U i := by
  unfold exposed
  intro x hx
  simp only [Finset.mem_biUnion, Finset.mem_range]
  exact ⟨0, by omega, hx⟩

theorem solution {n : ℕ} (G : SimpleGraph (Fin n)) (ℓ : ℕ)
    (U : ℕ → Finset (Fin n)) (C : Finset (Fin n))
    (hC : C ∈ components G Finset.univ) (hseed : (C ∩ U 0).Nonempty) :
    ∃ v ∈ C ∩ U 0, ∀ i : ℕ, i < ℓ →
      component G (exposed U i) v ∩ U 0 = component G (exposed U (i + 1)) v ∩ U 0 ∨
      2 * (component G (exposed U i) v ∩ U 0).card ≤
        (component G (exposed U (i + 1)) v ∩ U 0).card := by
  classical
  -- C is the component of each of its points
  have hCcomp : ∀ v ∈ C, component G Finset.univ v = C := by
    intro v hv
    unfold components at hC
    obtain ⟨x0, -, rfl⟩ := Finset.mem_image.1 hC
    exact component_eq_of_mem hv
  set P : ℕ → Fin n → Prop := fun i v =>
    component G (exposed U i) v ∩ U 0 = component G (exposed U (i + 1)) v ∩ U 0 ∨
      2 * (component G (exposed U i) v ∩ U 0).card ≤
        (component G (exposed U (i + 1)) v ∩ U 0).card with hP
  -- if comp(W_i) u = comp(W_i) v for i ≥ j then P transfers
  have key : ∀ d, d ≤ ℓ → ∃ v ∈ C ∩ U 0, ∀ i, ℓ - d ≤ i → i < ℓ → P i v := by
    intro d
    induction d with
    | zero =>
      intro _
      obtain ⟨v, hv⟩ := hseed
      exact ⟨v, hv, fun i h1 h2 => by omega⟩
    | succ d ih =>
      intro hd
      obtain ⟨v, hvC, hv⟩ := ih (by omega)
      have hvU : v ∈ U 0 := (Finset.mem_inter.1 hvC).2
      have hvCC : v ∈ C := (Finset.mem_inter.1 hvC).1
      set j := ℓ - d with hj
      have hj1 : ℓ - (d + 1) = j - 1 := by omega
      have hjpos : 1 ≤ j := by omega
      by_cases hPv : P (j - 1) v
      · refine ⟨v, hvC, fun i h1 h2 => ?_⟩
        by_cases hij : i = j - 1
        · subst hij; exact hPv
        · exact hv i (by omega) h2
      · -- construct u
        have hjj : j - 1 + 1 = j := by omega
        rw [hP] at hPv
        simp only [hjj, not_or, not_le] at hPv
        obtain ⟨hne, hlt⟩ := hPv
        set X := component G (exposed U j) v ∩ U 0 with hX
        set B := component G (exposed U (j - 1)) v ∩ U 0 with hB
        have hBX : B ⊆ X := Finset.inter_subset_inter_right
          (component_mono (exposed_mono U (by omega)) v)
        have hBX' : B ≠ X := hne
        obtain ⟨w, hwX, hwB⟩ : ∃ w ∈ X, w ∉ B := by
          by_contra hcon
          push Not at hcon
          exact hBX' (Finset.Subset.antisymm hBX hcon)
        have hwU : w ∈ U 0 := (Finset.mem_inter.1 hwX).2
        have hwcomp : w ∈ component G (exposed U j) v := (Finset.mem_inter.1 hwX).1
        set Bw := component G (exposed U (j - 1)) w ∩ U 0 with hBw
        have hBwX : Bw ⊆ X := by
          intro x hx
          have hx1 := (Finset.mem_inter.1 hx).1
          refine Finset.mem_inter.2 ⟨?_, (Finset.mem_inter.1 hx).2⟩
          have : component G (exposed U (j - 1)) w ⊆ component G (exposed U j) w :=
            component_mono (exposed_mono U (by omega)) w
          rw [← component_eq_of_mem hwcomp]
          exact this hx1
        have hdisj : Disjoint B Bw := by
          rw [Finset.disjoint_left]
          intro x hxB hxBw
          have he := component_eq_of_common (Finset.mem_inter.1 hxB).1 (Finset.mem_inter.1 hxBw).1
          apply hwB
          refine Finset.mem_inter.2 ⟨?_, hwU⟩
          rw [he]
          exact self_mem_component (U0_sub_exposed U _ hwU)
        have hcard : B.card + Bw.card ≤ X.card := by
          rw [← Finset.card_union_of_disjoint hdisj]
          exact Finset.card_le_card (Finset.union_subset hBX hBwX)
        have hwC : w ∈ C := by
          rw [← hCcomp v hvCC]
          exact component_mono (Finset.subset_univ _) v hwcomp
        refine ⟨w, Finset.mem_inter.2 ⟨hwC, hwU⟩, fun i h1 h2 => ?_⟩
        by_cases hij : i = j - 1
        · rw [hij]
          right
          rw [hjj, component_eq_of_mem hwcomp]
          show 2 * Bw.card ≤ X.card
          omega
        · have hi : j ≤ i := by omega
          have heq : ∀ i', j ≤ i' → component G (exposed U i') w = component G (exposed U i') v := by
            intro i' hi'
            exact component_eq_of_mem (component_mono (exposed_mono U hi') v hwcomp)
          have := hv i (by omega) h2
          rw [hP] at this ⊢
          simp only at this ⊢
          rw [heq i hi, heq (i + 1) (by omega)]
          exact this
  obtain ⟨v, hv, h⟩ := key ℓ le_rfl
  exact ⟨v, hv, fun i hi => h i (by omega) hi⟩
