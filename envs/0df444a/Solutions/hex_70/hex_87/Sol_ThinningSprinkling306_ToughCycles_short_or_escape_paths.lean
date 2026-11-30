-- Prove2me | solution 1 for ThinningSprinkling306.ToughCycles.short_or_escape_paths
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:53:59.583042+00:00
-- url     : https://prove2.me/submissions/1f2df29d-bb2e-419a-afce-d5f363ec3f3d

import Definitions.hex_46.hex_26.Def_ThinningSprinkling306_ToughCycles_Paths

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

namespace DET43

variable {n k : ℕ} {G : SimpleGraph (Fin n)}

def Adm (G : SimpleGraph (Fin n)) (C : Fin k → Finset (Fin n)) (P : Path G) : Prop :=
  ((P.walk.length ≤ 3 ∧ JoinsParts C P) ∨
    (P.walk.length = 2 ∧ (∃ j, P.first ∈ C j) ∧
      P.last ∉ unionParts C ∪ externalNeighbors G (unionParts C)))

lemma mem_union_parts {C : Fin k → Finset (Fin n)} {x : Fin n} :
    x ∈ unionParts C ↔ ∃ i, x ∈ C i := by
  unfold unionParts; simp

lemma vertices_card_le (P : Path G) : P.vertices.card ≤ P.walk.length + 1 := by
  unfold Path.vertices
  have := List.toFinset_card_le P.walk.support
  rw [SimpleGraph.Walk.length_support] at this
  exact this

lemma first_mem (P : Path G) : P.first ∈ P.vertices := by
  unfold Path.vertices; rw [List.mem_toFinset]; exact P.walk.start_mem_support

lemma last_mem (P : Path G) : P.last ∈ P.vertices := by
  unfold Path.vertices; rw [List.mem_toFinset]; exact P.walk.end_mem_support

lemma outside_card (C : Fin k → Finset (Fin n))
    (hdisjoint : ∀ i j, i ≠ j → Disjoint (C i) (C j)) (P : Path G) (h : Adm G C P) :
    (P.vertices \ unionParts C).card ≤ 2 := by
  classical
  have hv := vertices_card_le P
  rcases h with ⟨hl, i, j, hij, hi, hj⟩ | ⟨hl, ⟨j, hj⟩, -⟩
  · have hne : P.first ≠ P.last := by
      intro he
      rw [he] at hi
      exact Finset.disjoint_left.1 (hdisjoint i j hij) hi hj
    have hsub : P.vertices \ unionParts C ⊆ (P.vertices.erase P.first).erase P.last := by
      intro x hx
      rw [Finset.mem_sdiff] at hx
      refine Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨?_, hx.1⟩⟩
      · rintro rfl; exact hx.2 (mem_union_parts.2 ⟨j, hj⟩)
      · rintro rfl; exact hx.2 (mem_union_parts.2 ⟨i, hi⟩)
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hne.symm, last_mem P⟩),
      Finset.card_erase_of_mem (first_mem P)] at h1
    omega
  · have hsub : P.vertices \ unionParts C ⊆ P.vertices.erase P.first := by
      intro x hx
      rw [Finset.mem_sdiff] at hx
      refine Finset.mem_erase.2 ⟨?_, hx.1⟩
      rintro rfl; exact hx.2 (mem_union_parts.2 ⟨j, hj⟩)
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (first_mem P)] at h1
    omega

def GoodLen (G : SimpleGraph (Fin n)) (C : Fin k → Finset (Fin n)) (W : Finset (Fin n)) (L : ℕ) :
    Prop :=
  ∃ i j : Fin k, i ≠ j ∧ ∃ a ∈ C i, ∃ b ∈ C j, ∃ w : G.Walk a b, w.length = L ∧
    ∀ x ∈ w.support, x ∉ W

lemma extend (t : ℝ) (C : Fin k → Finset (Fin n)) (hk : 2 ≤ k) (hG : Tough G t)
    (hne : ∀ i, (C i).Nonempty)
    (hdisjoint : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (hnoedges : ∀ i j, i ≠ j → ∀ u ∈ C i, ∀ v ∈ C j, ¬ G.Adj u v)
    (m : ℕ) (P : Fin m → Path G) (hP : ∀ i, Adm G C (P i))
    (hm : (m : ℝ) < (k : ℝ) * t / 2) :
    ∃ Q : Path G, Adm G C Q ∧ ∀ i, Disjoint (Q.vertices \ unionParts C)
      ((P i).vertices \ unionParts C) := by
  classical
  set X := unionParts C with hX
  set W : Finset (Fin n) := Finset.univ.biUnion (fun i => (P i).vertices \ X) with hW
  have hWX : ∀ x ∈ W, x ∉ X := by
    intro x hx
    rw [hW, Finset.mem_biUnion] at hx
    obtain ⟨i, -, hx⟩ := hx
    exact (Finset.mem_sdiff.1 hx).2
  have hWcard : W.card ≤ 2 * m := by
    calc W.card ≤ ∑ i, ((P i).vertices \ X).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin m, 2 := Finset.sum_le_sum fun i _ => outside_card C hdisjoint (P i) (hP i)
      _ = 2 * m := by simp [mul_comm]
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have htpos : 0 < t := by
    have : (0 : ℝ) ≤ m := by positivity
    by_contra h
    push Not at h
    have : (k : ℝ) * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hkpos.le h
    linarith
  have hCX : ∀ i, ∀ x ∈ C i, x ∉ W := fun i x hx hxW => hWX x hxW (mem_union_parts.2 ⟨i, hx⟩)
  -- Step A: a good walk exists
  have hex : ∃ L, GoodLen G C W L := by
    by_contra hno
    push Not at hno
    choose c hc using hne
    have hcW : ∀ i, c i ∈ Finset.univ \ W := fun i =>
      Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hCX i _ (hc i)⟩
    have hinj : ∀ i j, component G (Finset.univ \ W) (c i) = component G (Finset.univ \ W) (c j) →
        i = j := by
      intro i j he
      by_contra hij
      have hmem : c j ∈ component G (Finset.univ \ W) (c i) := by
        rw [he]; exact self_mem_component (hcW j)
      obtain ⟨-, w, hw⟩ := mem_component_iff_walk.1 hmem
      exact hno w.length ⟨i, j, hij, c i, hc i, c j, hc j, w, rfl,
        fun x hx => (Finset.mem_sdiff.1 (hw x hx)).2⟩
    have hcard : k ≤ (components G (Finset.univ \ W)).card := by
      have := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin k)))
        (t := components G (Finset.univ \ W))
        (fun i => component G (Finset.univ \ W) (c i))
        (fun i _ => by
          unfold components
          exact Finset.mem_image.2 ⟨c i, hcW i, rfl⟩)
        (fun i _ j _ he => hinj i j he)
      simpa using this
    have ht := hG W (Finset.subset_univ _) (le_trans hk hcard)
    have h1 : (k : ℝ) ≤ (components G (Finset.univ \ W)).card := by exact_mod_cast hcard
    have h2 : (W.card : ℝ) ≤ 2 * m := by exact_mod_cast hWcard
    nlinarith
  -- Step B: shortest good walk
  set L := Nat.find hex with hL
  have hLmin : ∀ L', GoodLen G C W L' → L ≤ L' := fun L' h => Nat.find_min' hex h
  obtain ⟨i, j, hij, a, ha, b, hb, w, hwlen, hwW⟩ := Nat.find_spec hex
  have haX : a ∈ X := mem_union_parts.2 ⟨i, ha⟩
  by_cases hL3 : L ≤ 3
  · refine ⟨⟨a, b, w.bypass, w.bypass_isPath⟩, Or.inl ⟨?_, i, j, hij, ha, hb⟩, ?_⟩
    · exact le_trans (w.length_bypass_le_length) (by omega)
    · intro i'
      rw [Finset.disjoint_left]
      intro x hx hx'
      have hx1 : x ∈ w.support := by
        have := (Finset.mem_sdiff.1 hx).1
        unfold Path.vertices at this
        rw [List.mem_toFinset] at this
        exact w.support_bypass_subset_support this
      apply hwW x hx1
      rw [hW, Finset.mem_biUnion]
      exact ⟨i', Finset.mem_univ _, hx'⟩
  · push Not at hL3
    cases w with
    | nil => simp at hwlen; omega
    | cons h1 w1 =>
      cases w1 with
      | nil => simp at hwlen; omega
      | cons h2 rest =>
        rename_i v1 v2
        simp only [SimpleGraph.Walk.length_cons] at hwlen
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hwW
        have hav : a ∉ W := hwW a (Or.inl rfl)
        have hv1 : v1 ∉ W := hwW v1 (Or.inr (Or.inl rfl))
        have hv2 : v2 ∉ W := hwW v2 (Or.inr (Or.inr rest.start_mem_support))
        have hrest : ∀ x ∈ rest.support, x ∉ W := fun x hx => hwW x (Or.inr (Or.inr hx))
        have hv2X : v2 ∉ X := by
          intro hx
          obtain ⟨l, hl⟩ := mem_union_parts.1 hx
          by_cases hli : l = i
          · subst hli
            have := hLmin rest.length ⟨l, j, hij, v2, hl, b, hb, rest, rfl, hrest⟩
            omega
          · have := hLmin 2 ⟨i, l, Ne.symm hli, a, ha, v2, hl,
              SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 SimpleGraph.Walk.nil), rfl, by
                intro x hx
                simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                  List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with rfl | rfl | rfl <;> assumption⟩
            omega
        have hv2N : v2 ∉ externalNeighbors G X := by
          intro hx
          unfold externalNeighbors at hx
          rw [Finset.mem_filter] at hx
          obtain ⟨-, -, u, huX, hu⟩ := hx
          obtain ⟨l, hl⟩ := mem_union_parts.1 huX
          have huW : u ∉ W := fun h => hWX u h huX
          by_cases hli : l = i
          · subst hli
            have := hLmin (rest.length + 1) ⟨l, j, hij, u, hl, b, hb,
              SimpleGraph.Walk.cons hu rest, by simp, by
                intro x hx
                simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
                rcases hx with rfl | hx
                · exact huW
                · exact hrest x hx⟩
            omega
          · have := hLmin 3 ⟨i, l, Ne.symm hli, a, ha, u, hl,
              SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2
                (SimpleGraph.Walk.cons hu.symm SimpleGraph.Walk.nil)), rfl, by
                intro x hx
                simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                  List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with rfl | rfl | rfl | rfl <;> assumption⟩
            omega
        have hav2 : a ≠ v2 := by rintro rfl; exact hv2X haX
        have hpath : (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2
            (SimpleGraph.Walk.nil : G.Walk v2 v2))).IsPath := by
          simp only [SimpleGraph.Walk.cons_isPath_iff, SimpleGraph.Walk.support_cons,
            SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false,
            SimpleGraph.Walk.IsPath.nil, true_and]
          refine ⟨G.ne_of_adj h2, ?_⟩
          rintro (h | h)
          · exact G.ne_of_adj h1 h
          · exact hav2 h
        refine ⟨⟨a, v2, _, hpath⟩, Or.inr ⟨rfl, ⟨i, ha⟩, ?_⟩, ?_⟩
        · show v2 ∉ X ∪ externalNeighbors G X
          rw [Finset.mem_union]; tauto
        · intro i'
          rw [Finset.disjoint_left]
          intro x hx hx'
          have hx1 := (Finset.mem_sdiff.1 hx).1
          unfold Path.vertices at hx1
          rw [List.mem_toFinset] at hx1
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
            List.mem_cons, List.not_mem_nil, or_false] at hx1
          have hxW : x ∈ W := by
            rw [hW, Finset.mem_biUnion]
            exact ⟨i', Finset.mem_univ _, hx'⟩
          rcases hx1 with rfl | rfl | rfl
          · exact hav hxW
          · exact hv1 hxW
          · exact hv2 hxW

end DET43

open DET43 in
theorem solution {n k : ℕ} (G : SimpleGraph (Fin n)) (t : ℝ)
    (C : Fin k → Finset (Fin n)) (hk : 2 ≤ k) (hG : Tough G t)
    (hne : ∀ i, (C i).Nonempty)
    (hdisjoint : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (hnoedges : ∀ i j, i ≠ j → ∀ u ∈ C i, ∀ v ∈ C j, ¬ G.Adj u v) :
    ∃ r : ℕ, ∃ P : Fin r → Path G,
      (k : ℝ) * t / 2 ≤ (r : ℝ) ∧ DisjointOutside (unionParts C) P ∧
      ∀ i, ((P i).walk.length ≤ 3 ∧ JoinsParts C (P i)) ∨
        ((P i).walk.length = 2 ∧ (∃ j, (P i).first ∈ C j) ∧
          (P i).last ∉ unionParts C ∪ externalNeighbors G (unionParts C)) := by
  have key : ∀ m : ℕ, m ≤ ⌈(k : ℝ) * t / 2⌉₊ → ∃ P : Fin m → Path G,
      (∀ i, Adm G C (P i)) ∧ DisjointOutside (unionParts C) P := by
    intro m
    induction m with
    | zero => intro _; exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
    | succ m ih =>
      intro hm
      obtain ⟨P, hP, hD⟩ := ih (by omega)
      have hlt : (m : ℝ) < (k : ℝ) * t / 2 := Nat.lt_ceil.1 (by omega)
      obtain ⟨Q, hQ, hQD⟩ := extend t C hk hG hne hdisjoint hnoedges m P hP hlt
      refine ⟨Fin.cons (α := fun _ => Path G) Q P, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun i => ?_) i
        · simpa using hQ
        · simpa using hP i
      · intro i j hij
        induction i using Fin.cases with
        | zero =>
          induction j using Fin.cases with
          | zero => exact absurd rfl hij
          | succ j => simpa using hQD j
        | succ i =>
          induction j using Fin.cases with
          | zero => simpa using (hQD i).symm
          | succ j =>
            simpa using hD i j (fun h => hij (by rw [h]))
  obtain ⟨P, hP, hD⟩ := key _ le_rfl
  exact ⟨_, P, Nat.le_ceil _, hD, hP⟩
