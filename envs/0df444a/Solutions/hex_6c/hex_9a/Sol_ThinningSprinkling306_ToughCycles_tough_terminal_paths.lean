-- Prove2me | solution 1 for ThinningSprinkling306.ToughCycles.tough_terminal_paths
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:00:02.743098+00:00
-- url     : https://prove2.me/submissions/2b82c454-4d6e-4269-b0e1-fa8bb3e49df5

import Theorems.hex_ad.hex_67.Thm_ThinningSprinkling306_ToughCycles_gallai_terminal_paths

open ThinningSprinkling306.ToughCycles

namespace L5

open Classical

lemma pullback {n m : ℕ} (G : SimpleGraph (Fin n)) (e : Fin m ↪ Fin n) (Z : Finset (Fin n)) :
    ∀ (u v : Fin n) (p : G.Walk u v), (∀ x ∈ p.support, x ∈ Set.range e ∧ x ∉ Z) →
      ∀ u' v' : Fin m, e u' = u → e v' = v →
        ∃ q : (G.comap e).Walk u' v', ∀ y ∈ q.support, e y ∉ Z := by
  intro u v p
  induction p with
  | nil =>
    intro h u' v' hu hv
    have : u' = v' := e.injective (hu.trans hv.symm)
    subst this
    refine ⟨SimpleGraph.Walk.nil, ?_⟩
    intro y hy
    simp at hy
    subst hy
    rw [hu]; exact (h _ (by simp)).2
  | @cons a b c hadj p ih =>
    intro h u' v' hu hv
    obtain ⟨⟨b', hb'⟩, _⟩ := h b (by simp)
    obtain ⟨q, hq⟩ := ih (fun x hx => h x (by simp [hx])) b' v' hb' hv
    have hadj' : (G.comap e).Adj u' b' := by
      simp only [SimpleGraph.comap_adj, hu, hb']; exact hadj
    refine ⟨SimpleGraph.Walk.cons hadj' q, ?_⟩
    intro y hy
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hy
    rcases hy with rfl | hy
    · rw [hu]; exact (h a (by simp)).2
    · exact hq y hy

lemma walk_of_induce {n : ℕ} (G : SimpleGraph (Fin n)) (s : Set (Fin n)) :
    ∀ (a b : s) (q : (G.induce s).Walk a b), ∃ p : G.Walk a.1 b.1, ∀ x ∈ p.support, x ∈ s := by
  intro a b q
  induction q with
  | nil => exact ⟨SimpleGraph.Walk.nil, by simp⟩
  | @cons a c b h q ih =>
    obtain ⟨p, hp⟩ := ih
    have h' : G.Adj a.1 c.1 := h
    refine ⟨SimpleGraph.Walk.cons h' p, ?_⟩
    intro x hx
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact a.2
    · exact hp x hx

lemma reach_of_mem_component {n : ℕ} (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) {v u : Fin n}
    (h : u ∈ component G W v) : ∃ p : G.Walk v u, ∀ x ∈ p.support, x ∈ W := by
  unfold component at h
  simp only [Finset.mem_filter] at h
  obtain ⟨_, hv, hu, ⟨q⟩⟩ := h
  exact walk_of_induce G (W : Set (Fin n)) ⟨v, hv⟩ ⟨u, hu⟩ q

lemma self_mem_component {n : ℕ} (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) {v : Fin n}
    (hv : v ∈ W) : v ∈ component G W v := by
  unfold component
  simp only [Finset.mem_filter]
  exact ⟨hv, hv, hv, SimpleGraph.Reachable.refl _⟩

lemma mapPath {n m : ℕ} {H : SimpleGraph (Fin m)} {G : SimpleGraph (Fin n)} (f : H →g G)
    (hf : Function.Injective f) (P : Path H) :
    ∃ Q : Path G, Q.first = f P.first ∧ Q.last = f P.last ∧ Q.walk.length = P.walk.length ∧
      Q.vertices = P.vertices.image f :=
  ⟨⟨_, _, P.walk.map f, P.isPath.map hf⟩, rfl, rfl, by simp, by
    ext x; simp [Path.vertices, SimpleGraph.Walk.support_map]⟩

/-- Lemma 5.2 for an induced subgraph `G[W]`. -/
lemma terminal_paths_on {n : ℕ} (G : SimpleGraph (Fin n)) (W A : Finset (Fin n)) (t : ℝ)
    (hG : ToughOn G W t) (hAW : A ⊆ W) (hA : 2 ≤ A.card) :
    ∃ r : ℕ, min 1 t * (A.card : ℝ) / 4 ≤ (r : ℝ) ∧
      ∃ P : Fin r → Path G, (∀ i, TerminalPath A (P i)) ∧ DisjointPaths P ∧
        ∀ i, (P i).vertices ⊆ W := by
  by_cases ht : t ≤ 0
  · refine ⟨0, ?_, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    have h1 : min 1 t ≤ 0 := le_trans (min_le_right _ _) ht
    have h2 : (0:ℝ) ≤ A.card := by positivity
    simp only [Nat.cast_zero]; nlinarith
  push Not at ht
  set t' := min 1 t with ht'
  have ht'0 : 0 < t' := lt_min one_pos ht
  have ht't : t' ≤ t := min_le_right _ _
  have ht'1 : t' ≤ 1 := min_le_left _ _
  set m := W.card with hm
  let e : Fin m ↪ Fin n := (W.orderEmbOfFin rfl).toEmbedding
  have he : ∀ x, e x ∈ W := fun x => W.orderEmbOfFin_mem rfl x
  have hrange : ∀ y ∈ W, ∃ x, e x = y := by
    intro y hy
    have : y ∈ Set.range (W.orderEmbOfFin (k := m) rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact hy
    obtain ⟨x, hx⟩ := this
    exact ⟨x, hx⟩
  set A' : Finset (Fin m) := Finset.univ.filter fun x => e x ∈ A with hA'
  have hA'map : A'.map e = A := by
    ext y
    simp only [Finset.mem_map, hA', Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hy
      obtain ⟨x, rfl⟩ := hrange y (hAW hy)
      exact ⟨x, hy, rfl⟩
  set k := ⌈t' * A.card / 4⌉₊ with hk
  rcases gallai_terminal_paths (G.comap e) A' k with hpack | ⟨Z', hZ', hnoP⟩
  · obtain ⟨P', hT, hD⟩ := hpack
    let f := (SimpleGraph.Embedding.comap e G).toHom
    have hfinj : Function.Injective f := e.injective
    choose Q hQ1 hQ2 hQ3 hQ4 using fun i => mapPath f hfinj (P' i)
    refine ⟨k, Nat.le_ceil _, Q, ?_, ?_, ?_⟩
    · intro i
      obtain ⟨h1, h2, h3⟩ := hT i
      refine ⟨?_, ?_, ?_⟩
      · rw [hQ3]; exact h1
      · rw [hQ1]; simp only [hA', Finset.mem_filter] at h2; exact h2.2
      · rw [hQ2]; simp only [hA', Finset.mem_filter] at h3; exact h3.2
    · intro i j hij
      rw [hQ4, hQ4]
      exact (Finset.disjoint_image hfinj).2 (hD i j hij)
    · intro i x hx
      rw [hQ4, Finset.mem_image] at hx
      obtain ⟨y, _, rfl⟩ := hx
      exact he y
  · exfalso
    set Z := Z'.map e with hZdef
    set B := A \ Z with hB
    have hZW : Z ⊆ W := by
      intro z hz
      simp only [hZdef, Finset.mem_map] at hz
      obtain ⟨x, _, rfl⟩ := hz
      exact he x
    have hBW : B ⊆ W \ Z := by
      intro b hb
      simp only [hB, Finset.mem_sdiff] at hb ⊢
      exact ⟨hAW hb.1, hb.2⟩
    have hinj : Set.InjOn (component G (W \ Z)) (B : Set (Fin n)) := by
      intro b hb b' hb' heq
      by_contra hne
      have hmem : b' ∈ component G (W \ Z) b := by
        rw [heq]; exact self_mem_component G _ (hBW hb')
      obtain ⟨p, hp⟩ := reach_of_mem_component G (W \ Z) hmem
      obtain ⟨u', hu'⟩ := hrange b (Finset.mem_sdiff.1 (hBW hb)).1
      obtain ⟨v', hv'⟩ := hrange b' (Finset.mem_sdiff.1 (hBW hb')).1
      obtain ⟨q, hq⟩ := pullback G e Z b b' p (fun x hx => by
        have := Finset.mem_sdiff.1 (hp x hx)
        obtain ⟨y, hy⟩ := hrange x this.1
        exact ⟨⟨y, hy⟩, this.2⟩) u' v' hu' hv'
      apply hnoP ⟨u', v', q.bypass, q.bypass_isPath⟩
      · intro y hy
        unfold Path.vertices at hy
        simp only [List.mem_toFinset] at hy
        have hy2 := SimpleGraph.Walk.support_bypass_subset_support q hy
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
        intro hyZ
        exact hq y hy2 (Finset.mem_map_of_mem e hyZ)
      · refine ⟨?_, ?_, ?_⟩
        · by_contra h0
          push Not at h0
          have h00 : q.bypass.length = 0 := by simpa using h0
          have := SimpleGraph.Walk.eq_of_length_eq_zero h00
          apply hne
          rw [← hu', ← hv', this]
        · simp only [hA', Finset.mem_filter, Finset.mem_univ, true_and, hu']
          exact (Finset.mem_sdiff.1 hb).1
        · simp only [hA', Finset.mem_filter, Finset.mem_univ, true_and, hv']
          exact (Finset.mem_sdiff.1 hb').1
    have hcomp : B.card ≤ (components G (W \ Z)).card := by
      rw [← Finset.card_image_of_injOn hinj]
      apply Finset.card_le_card
      intro C hC
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hC
      unfold components
      exact Finset.mem_image_of_mem _ (hBW hb)
    have hZcard : Z.card = Z'.card := Finset.card_map _
    have hkk : (k : ℝ) < t' * A.card / 4 + 1 := Nat.ceil_lt_add_one (by positivity)
    have hZle : (Z.card : ℝ) ≤ 2 * k - 2 := by
      rw [hZcard]; exact_mod_cast hZ'
    have hBc : (A.card : ℝ) ≤ B.card + Z.card := by
      have h1 := Finset.card_sdiff_add_card_inter A Z
      have h2 : (A ∩ Z).card ≤ Z.card := Finset.card_le_card Finset.inter_subset_right
      have : A.card ≤ B.card + Z.card := by rw [hB]; omega
      exact_mod_cast this
    have hAr : (2 : ℝ) ≤ A.card := by exact_mod_cast hA
    have hBgt : (1 : ℝ) < B.card := by nlinarith
    have hB2 : 2 ≤ B.card := by
      have : (1 : ℕ) < B.card := by exact_mod_cast hBgt
      omega
    have hc2 : 2 ≤ (components G (W \ Z)).card := le_trans hB2 hcomp
    have htough := hG Z hZW hc2
    have hcr : (B.card : ℝ) ≤ (components G (W \ Z)).card := by exact_mod_cast hcomp
    have hc0 : (0 : ℝ) ≤ (components G (W \ Z)).card := by positivity
    nlinarith

end L5

theorem solution {n : ℕ} (G : SimpleGraph (Fin n))
    (t : ℝ) (A : Finset (Fin n)) (hG : Tough G t) (hA : 2 ≤ A.card) :
    ∃ r : ℕ, min 1 t * (A.card : ℝ) / 4 ≤ (r : ℝ) ∧
      HasTerminalPacking G A r := by
  obtain ⟨r, hr, P, hT, hD, -⟩ := L5.terminal_paths_on G Finset.univ A t hG (Finset.subset_univ _) hA
  exact ⟨r, hr, P, hT, hD⟩
