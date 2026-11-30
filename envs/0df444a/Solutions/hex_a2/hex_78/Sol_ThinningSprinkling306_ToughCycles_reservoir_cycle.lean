-- Prove2me | solution 1 for ThinningSprinkling306.ToughCycles.reservoir_cycle
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:08:37.075803+00:00
-- url     : https://prove2.me/submissions/2d3f83b1-c528-44c5-b327-e505ffba3eff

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

namespace L5

open Classical

section Forest

variable {n : ℕ} {G : SimpleGraph (Fin n)}

lemma append_isPath {u v w : Fin n} (p : G.Walk u v) (q : G.Walk v w) (hp : p.IsPath)
    (hq : q.IsPath) (h : ∀ z ∈ p.support, z ∈ q.support → z = v) : (p.append q).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append, List.nodup_append]
  rw [SimpleGraph.Walk.isPath_def] at hp hq
  have hq' := hq
  rw [← SimpleGraph.Walk.cons_tail_support, List.nodup_cons] at hq'
  refine ⟨hp, hq'.2, ?_⟩
  rintro a ha b hb rfl
  have hb' : a ∈ q.support := List.mem_of_mem_tail hb
  have := h a ha hb'
  subst this
  exact hq'.1 hb

lemma first_mem (P : Path G) : P.first ∈ P.vertices := by
  simp [Path.vertices]

lemma last_mem (P : Path G) : P.last ∈ P.vertices := by
  simp [Path.vertices]

lemma mem_vertices (P : Path G) (z : Fin n) : z ∈ P.vertices ↔ z ∈ P.walk.support := by
  simp [Path.vertices]

/-- pairwise disjoint family of paths -/
def PW (s : Finset (Path G)) : Prop :=
  ∀ P ∈ s, ∀ Q ∈ s, P ≠ Q → Disjoint P.vertices Q.vertices

noncomputable def verts (s : Finset (Path G)) : Finset (Fin n) := s.biUnion Path.vertices

noncomputable def endsOf (s : Finset (Path G)) : Finset (Fin n) :=
  s.biUnion fun P => {P.first, P.last}

lemma mem_verts {s : Finset (Path G)} {z : Fin n} : z ∈ verts s ↔ ∃ P ∈ s, z ∈ P.vertices := by
  simp [verts]

lemma mem_endsOf {s : Finset (Path G)} {z : Fin n} :
    z ∈ endsOf s ↔ ∃ P ∈ s, z = P.first ∨ z = P.last := by
  simp [endsOf]

lemma orient_end (P : Path G) (x : Fin n) (hx : x = P.first ∨ x = P.last) :
    ∃ a, ∃ α : G.Walk a x, α.IsPath ∧ (∀ z, z ∈ α.support ↔ z ∈ P.vertices) ∧
      (a = P.first ∨ a = P.last) := by
  rcases hx with rfl | rfl
  · refine ⟨P.last, P.walk.reverse, (SimpleGraph.Walk.isPath_reverse_iff _).2 P.isPath, ?_,
      Or.inr rfl⟩
    intro z; simp [Path.vertices]
  · exact ⟨P.first, P.walk, P.isPath, fun z => (mem_vertices P z).symm, Or.inl rfl⟩

lemma merge (s : Finset (Path G)) (hs : PW s) {Pa Pb : Path G} (ha : Pa ∈ s) (hb : Pb ∈ s)
    (hab : Pa ≠ Pb) (C : Path G) (hx : C.first = Pa.first ∨ C.first = Pa.last)
    (hy : C.last = Pb.first ∨ C.last = Pb.last)
    (hC : ∀ z ∈ C.vertices, z ∈ verts s → z = C.first ∨ z = C.last) :
    ∃ M : Path G, M.vertices = Pa.vertices ∪ C.vertices ∪ Pb.vertices ∧
      (M.first = Pa.first ∨ M.first = Pa.last) ∧ (M.last = Pb.first ∨ M.last = Pb.last) := by
  obtain ⟨a, α, hα, hαs, ha'⟩ := orient_end Pa C.first hx
  obtain ⟨b, β0, hβ0, hβs, hb'⟩ := orient_end Pb C.last hy
  have hdisj := hs Pa ha Pb hb hab
  have hCF : C.first ∈ Pa.vertices := by rcases hx with h | h <;> rw [h] <;> simp [first_mem, last_mem]
  have hCL : C.last ∈ Pb.vertices := by rcases hy with h | h <;> rw [h] <;> simp [first_mem, last_mem]
  have hverts : ∀ z ∈ Pa.vertices, z ∈ verts s := fun z hz => mem_verts.2 ⟨Pa, ha, hz⟩
  have hvertsb : ∀ z ∈ Pb.vertices, z ∈ verts s := fun z hz => mem_verts.2 ⟨Pb, hb, hz⟩
  have hβ : β0.reverse.IsPath := (SimpleGraph.Walk.isPath_reverse_iff _).2 hβ0
  have p1 : (C.walk.append β0.reverse).IsPath := by
    apply append_isPath _ _ C.isPath hβ
    intro z hzC hzβ
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse, hβs] at hzβ
    rcases hC z ((mem_vertices C z).2 hzC) (hvertsb z hzβ) with h | h
    · exfalso; rw [h] at hzβ; exact Finset.disjoint_left.1 hdisj hCF hzβ
    · exact h
  have p2 : (α.append (C.walk.append β0.reverse)).IsPath := by
    apply append_isPath _ _ hα p1
    intro z hzα hz
    rw [hαs] at hzα
    rw [SimpleGraph.Walk.mem_support_append_iff] at hz
    rcases hz with hz | hz
    · rcases hC z ((mem_vertices C z).2 hz) (hverts z hzα) with h | h
      · exact h
      · exfalso; rw [h] at hzα; exact Finset.disjoint_left.1 hdisj hzα hCL
    · exfalso
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse, hβs] at hz
      exact Finset.disjoint_left.1 hdisj hzα hz
  refine ⟨⟨a, b, α.append (C.walk.append β0.reverse), p2⟩, ?_, ha', hb'⟩
  ext z
  simp only [Path.vertices, List.mem_toFinset, SimpleGraph.Walk.mem_support_append_iff,
    SimpleGraph.Walk.support_reverse, List.mem_reverse, Finset.mem_union]
  rw [hαs, hβs]
  simp only [mem_vertices]
  tauto

lemma iterate {r : ℕ} (Cn : Fin r → Path G) : ∀ (T : Finset (Fin r)) (s : Finset (Path G)),
    PW s →
    (∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (Cn i).vertices (Cn j).vertices) →
    (∀ i ∈ T, (Cn i).first ≠ (Cn i).last) →
    (∀ i ∈ T, (∃ P ∈ s, (Cn i).first = P.first ∨ (Cn i).first = P.last) ∧
      (∃ P ∈ s, (Cn i).last = P.first ∨ (Cn i).last = P.last)) →
    (∀ i ∈ T, ∀ z ∈ (Cn i).vertices, z ∈ verts s → z = (Cn i).first ∨ z = (Cn i).last) →
    (∀ P ∈ s, ∀ i ∈ T, ∀ j ∈ T, ∀ z z' : Fin n, (z = (Cn i).first ∨ z = (Cn i).last) →
      (z' = (Cn j).first ∨ z' = (Cn j).last) → z ∈ P.vertices → z' ∈ P.vertices → z = z') →
    ∃ s' : Finset (Path G), PW s' ∧ s'.card + T.card = s.card ∧
      verts s' = verts s ∪ T.biUnion (fun i => (Cn i).vertices) ∧ endsOf s' ⊆ endsOf s := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro s hs _ _ _ _ _
    exact ⟨s, hs, by simp, by simp, subset_rfl⟩
  | insert a T haT ih =>
    intro s hs J1 J5 J2 J3 J4
    have haa : a ∈ insert a T := Finset.mem_insert_self a T
    have hTsub : ∀ i ∈ T, i ∈ insert a T := fun i hi => Finset.mem_insert_of_mem hi
    have hia : ∀ i ∈ T, i ≠ a := fun i hi h => haT (h ▸ hi)
    obtain ⟨⟨Pa, hPa, hx⟩, ⟨Pb, hPb, hy⟩⟩ := J2 a haa
    set Ca := Cn a with hCa
    have hCF : Ca.first ∈ Pa.vertices := by
      rcases hx with h | h <;> rw [h] <;> simp [first_mem, last_mem]
    have hCL : Ca.last ∈ Pb.vertices := by
      rcases hy with h | h <;> rw [h] <;> simp [first_mem, last_mem]
    have hab : Pa ≠ Pb := by
      intro h
      apply J5 a haa
      exact J4 Pa hPa a haa a haa _ _ (Or.inl rfl) (Or.inr rfl) hCF (h ▸ hCL)
    obtain ⟨M, hMv, hMf, hMl⟩ := merge s hs hPa hPb hab Ca hx hy (J3 a haa)
    -- other connectors' endpoints avoid Pa, Pb
    have hendCi : ∀ i ∈ T, ∀ z, (z = (Cn i).first ∨ z = (Cn i).last) → z ∈ (Cn i).vertices := by
      intro i _ z hz; rcases hz with rfl | rfl <;> simp [first_mem, last_mem]
    have hnotPa : ∀ i ∈ T, ∀ z, (z = (Cn i).first ∨ z = (Cn i).last) → z ∉ Pa.vertices := by
      intro i hi z hz hzP
      have := J4 Pa hPa a haa i (hTsub i hi) _ _ (Or.inl rfl) hz hCF hzP
      have hd := J1 a haa i (hTsub i hi) (fun h => hia i hi h.symm)
      exact Finset.disjoint_left.1 hd (first_mem Ca) (this ▸ hendCi i hi z hz)
    have hnotPb : ∀ i ∈ T, ∀ z, (z = (Cn i).first ∨ z = (Cn i).last) → z ∉ Pb.vertices := by
      intro i hi z hz hzP
      have := J4 Pb hPb a haa i (hTsub i hi) _ _ (Or.inr rfl) hz hCL hzP
      have hd := J1 a haa i (hTsub i hi) (fun h => hia i hi h.symm)
      exact Finset.disjoint_left.1 hd (last_mem Ca) (this ▸ hendCi i hi z hz)
    set rest := (s.erase Pa).erase Pb with hrest
    have hrestm : ∀ R, R ∈ rest ↔ R ∈ s ∧ R ≠ Pa ∧ R ≠ Pb := by
      intro R; simp only [hrest, Finset.mem_erase]; tauto
    -- disjointness of M from the rest
    have hMR : ∀ R ∈ rest, Disjoint M.vertices R.vertices := by
      intro R hR
      obtain ⟨hRs, hRa, hRb⟩ := (hrestm R).1 hR
      rw [hMv]
      refine Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨?_, ?_⟩, ?_⟩
      · exact hs Pa hPa R hRs (Ne.symm hRa)
      · rw [Finset.disjoint_left]
        intro z hzC hzR
        rcases J3 a haa z hzC (mem_verts.2 ⟨R, hRs, hzR⟩) with h | h
        · rw [h] at hzR; exact Finset.disjoint_left.1 (hs Pa hPa R hRs (Ne.symm hRa)) hCF hzR
        · rw [h] at hzR; exact Finset.disjoint_left.1 (hs Pb hPb R hRs (Ne.symm hRb)) hCL hzR
      · exact hs Pb hPb R hRs (Ne.symm hRb)
    have hMnot : M ∉ rest := by
      intro hM
      have := hMR M hM
      have hf : Pa.first ∈ M.vertices := by rw [hMv]; simp [first_mem]
      exact Finset.disjoint_left.1 this hf hf
    set s1 := insert M rest with hs1
    have hs1m : ∀ R, R ∈ s1 ↔ R = M ∨ R ∈ rest := by
      intro R; simp [hs1]
    have hPW1 : PW s1 := by
      intro P hP Q hQ hPQ
      rcases (hs1m P).1 hP with rfl | hP'
      · rcases (hs1m Q).1 hQ with rfl | hQ'
        · exact absurd rfl hPQ
        · exact hMR Q hQ'
      · rcases (hs1m Q).1 hQ with rfl | hQ'
        · exact (hMR P hP').symm
        · exact hs P ((hrestm P).1 hP').1 Q ((hrestm Q).1 hQ').1 hPQ
    have hcard1 : s1.card + 1 = s.card := by
      rw [hs1, Finset.card_insert_of_notMem hMnot, hrest,
        Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm hab, hPb⟩),
        Finset.card_erase_of_mem hPa]
      have : 2 ≤ s.card := by
        have : ({Pa, Pb} : Finset (Path G)) ⊆ s := by
          intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
        have h2 := Finset.card_le_card this
        rw [Finset.card_pair hab] at h2; exact h2
      omega
    have hverts1 : verts s1 = verts s ∪ Ca.vertices := by
      ext z
      simp only [mem_verts, Finset.mem_union]
      constructor
      · rintro ⟨P, hP, hz⟩
        rcases (hs1m P).1 hP with rfl | hP'
        · rw [hMv] at hz
          simp only [Finset.mem_union] at hz
          rcases hz with (hz | hz) | hz
          · exact Or.inl ⟨Pa, hPa, hz⟩
          · exact Or.inr hz
          · exact Or.inl ⟨Pb, hPb, hz⟩
        · exact Or.inl ⟨P, ((hrestm P).1 hP').1, hz⟩
      · rintro (⟨P, hP, hz⟩ | hz)
        · by_cases h1 : P = Pa
          · subst h1; exact ⟨M, (hs1m M).2 (Or.inl rfl), by rw [hMv]; simp [hz]⟩
          by_cases h2 : P = Pb
          · subst h2; exact ⟨M, (hs1m M).2 (Or.inl rfl), by rw [hMv]; simp [hz]⟩
          exact ⟨P, (hs1m P).2 (Or.inr ((hrestm P).2 ⟨hP, h1, h2⟩)), hz⟩
        · exact ⟨M, (hs1m M).2 (Or.inl rfl), by rw [hMv]; simp [hz]⟩
    have hends1 : endsOf s1 ⊆ endsOf s := by
      intro z hz
      rw [mem_endsOf] at hz ⊢
      obtain ⟨P, hP, hz⟩ := hz
      rcases (hs1m P).1 hP with rfl | hP'
      · rcases hz with rfl | rfl
        · rcases hMf with h | h
          · exact ⟨Pa, hPa, Or.inl h⟩
          · exact ⟨Pa, hPa, Or.inr h⟩
        · rcases hMl with h | h
          · exact ⟨Pb, hPb, Or.inl h⟩
          · exact ⟨Pb, hPb, Or.inr h⟩
      · exact ⟨P, ((hrestm P).1 hP').1, hz⟩
    -- invariants for T w.r.t. s1
    have J1' : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (Cn i).vertices (Cn j).vertices :=
      fun i hi j hj h => J1 i (hTsub i hi) j (hTsub j hj) h
    have J5' : ∀ i ∈ T, (Cn i).first ≠ (Cn i).last := fun i hi => J5 i (hTsub i hi)
    have hdisjA : ∀ i ∈ T, Disjoint (Cn i).vertices Ca.vertices :=
      fun i hi => J1 i (hTsub i hi) a haa (hia i hi)
    have J2' : ∀ i ∈ T, (∃ P ∈ s1, (Cn i).first = P.first ∨ (Cn i).first = P.last) ∧
        (∃ P ∈ s1, (Cn i).last = P.first ∨ (Cn i).last = P.last) := by
      intro i hi
      obtain ⟨⟨P, hP, hz⟩, ⟨Q, hQ, hz'⟩⟩ := J2 i (hTsub i hi)
      have hzP : (Cn i).first ∈ P.vertices := by
        rcases hz with h | h <;> rw [h] <;> simp [first_mem, last_mem]
      have hzQ : (Cn i).last ∈ Q.vertices := by
        rcases hz' with h | h <;> rw [h] <;> simp [first_mem, last_mem]
      refine ⟨⟨P, (hs1m P).2 (Or.inr ((hrestm P).2 ⟨hP, ?_, ?_⟩)), hz⟩,
        ⟨Q, (hs1m Q).2 (Or.inr ((hrestm Q).2 ⟨hQ, ?_, ?_⟩)), hz'⟩⟩
      · rintro rfl; exact hnotPa i hi _ (Or.inl rfl) hzP
      · rintro rfl; exact hnotPb i hi _ (Or.inl rfl) hzP
      · rintro rfl; exact hnotPa i hi _ (Or.inr rfl) hzQ
      · rintro rfl; exact hnotPb i hi _ (Or.inr rfl) hzQ
    have J3' : ∀ i ∈ T, ∀ z ∈ (Cn i).vertices, z ∈ verts s1 →
        z = (Cn i).first ∨ z = (Cn i).last := by
      intro i hi z hz hz1
      rw [hverts1, Finset.mem_union] at hz1
      rcases hz1 with h | h
      · exact J3 i (hTsub i hi) z hz h
      · exact absurd h (Finset.disjoint_left.1 (hdisjA i hi) hz)
    have J4' : ∀ P ∈ s1, ∀ i ∈ T, ∀ j ∈ T, ∀ z z' : Fin n, (z = (Cn i).first ∨ z = (Cn i).last) →
        (z' = (Cn j).first ∨ z' = (Cn j).last) → z ∈ P.vertices → z' ∈ P.vertices → z = z' := by
      intro P hP i hi j hj z z' hz hz' hzP hz'P
      rcases (hs1m P).1 hP with rfl | hP'
      · exfalso
        rw [hMv] at hzP
        simp only [Finset.mem_union] at hzP
        rcases hzP with (h | h) | h
        · exact hnotPa i hi z hz h
        · exact Finset.disjoint_left.1 (hdisjA i hi) (hendCi i hi z hz) h
        · exact hnotPb i hi z hz h
      · exact J4 P ((hrestm P).1 hP').1 i (hTsub i hi) j (hTsub j hj) z z' hz hz' hzP hz'P
    obtain ⟨s', hPW', hcard', hverts', hends'⟩ := ih s1 hPW1 J1' J5' J2' J3' J4'
    refine ⟨s', hPW', ?_, ?_, ?_⟩
    rotate_left 2
    · intro z hz; exact hends1 (hends' hz)
    · rw [Finset.card_insert_of_notMem haT]; omega
    · rw [hverts', hverts1, Finset.biUnion_insert]
      rw [Finset.union_assoc]

end Forest

end L5

namespace L5

open Classical

section Round

variable {n : ℕ} {G : SimpleGraph (Fin n)}

lemma matching_fun {X R : Finset (Fin n)} (h : MatchingInto G X R) :
    ∃ g : Fin n → Fin n, (∀ x ∈ X, g x ∈ R ∧ G.Adj x (g x)) ∧
      ∀ x ∈ X, ∀ y ∈ X, g x = g y → x = y := by
  obtain ⟨f, hf, hadj⟩ := h
  refine ⟨fun x => if hx : x ∈ X then (f ⟨x, hx⟩).val else x, ?_, ?_⟩
  · intro x hx
    simp only [hx, dite_true]
    exact ⟨(f ⟨x, hx⟩).2, hadj ⟨x, hx⟩⟩
  · intro x hx y hy hxy
    simp only [hx, hy, dite_true] at hxy
    have := hf (Subtype.ext hxy)
    exact congrArg Subtype.val this

lemma path_ne (P : Path G) (h : 1 ≤ P.walk.length) : P.first ≠ P.last := by
  obtain ⟨f, l, w, hw⟩ := P
  simp only at h ⊢
  intro hfl
  subst hfl
  rw [SimpleGraph.Walk.isPath_iff_eq_nil] at hw
  subst hw
  simp at h

lemma round (t : ℝ) (ht1 : t ≤ 1) (E0 R : Finset (Fin n)) (hR : ToughOn G R t)
    (hmatch : MatchingInto G E0 R) (s : Finset (Path G)) (hs : PW s) (hends : endsOf s ⊆ E0)
    (hER : Disjoint E0 R) (hvR : Disjoint (verts s) R) (h2 : 2 ≤ s.card) :
    ∃ s' : Finset (Path G), PW s' ∧ (s'.card : ℝ) ≤ (1 - t / 4) * s.card ∧
      verts s ⊆ verts s' ∧ verts s' ⊆ verts s ∪ R ∧ endsOf s' ⊆ endsOf s := by
  obtain ⟨g, hg, hginj⟩ := matching_fun hmatch
  set W := s.image Path.last with hW
  have hlastE : ∀ P ∈ s, P.last ∈ E0 := fun P hP => hends (mem_endsOf.2 ⟨P, hP, Or.inr rfl⟩)
  have hWE : W ⊆ E0 := by
    intro w hw; obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hw; exact hlastE P hP
  have hWlast : ∀ z ∈ W, ∀ P ∈ s, z ∈ P.vertices → z = P.last := by
    intro z hz P hP hzP
    obtain ⟨P', hP', rfl⟩ := Finset.mem_image.1 hz
    by_cases h : P' = P
    · rw [h]
    · exact absurd hzP (Finset.disjoint_left.1 (hs P' hP' P hP h) (last_mem P'))
  have hWverts : ∀ z ∈ W, z ∈ verts s := by
    intro z hz; obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hz
    exact mem_verts.2 ⟨P, hP, last_mem P⟩
  have hWcard : W.card = s.card := by
    apply Finset.card_image_of_injOn
    intro P hP Q hQ hPQ
    by_contra h
    exact Finset.disjoint_left.1 (hs P hP Q hQ h) (last_mem P) (hPQ ▸ last_mem Q)
  set A := W.image g with hA
  have hAcard : A.card = W.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    exact hginj x (hWE hx) y (hWE hy) hxy
  have hAR : A ⊆ R := by
    intro a ha; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 ha; exact (hg w (hWE hw)).1
  obtain ⟨r, hr, Q, hT, hD, hQR⟩ := terminal_paths_on G R A t hR hAR (by omega)
  have hmin : min 1 t = t := min_eq_right ht1
  rw [hmin, hAcard, hWcard] at hr
  have hQE : ∀ i, ∀ z ∈ (Q i).vertices, z ∉ E0 := fun i z hz hzE =>
    Finset.disjoint_left.1 hER hzE (hQR i hz)
  choose w1 hw1W hw1 using fun i => Finset.mem_image.1 (hT i).2.1
  choose w2 hw2W hw2 using fun i => Finset.mem_image.1 (hT i).2.2
  have adj1 : ∀ i, G.Adj (w1 i) (Q i).first := fun i => (hw1 i) ▸ (hg _ (hWE (hw1W i))).2
  have adj2 : ∀ i, G.Adj (Q i).last (w2 i) := fun i => ((hw2 i) ▸ (hg _ (hWE (hw2W i))).2).symm
  have hne12 : ∀ i, w1 i ≠ w2 i := by
    intro i h
    apply path_ne (Q i) (hT i).1
    rw [← hw1 i, ← hw2 i, h]
  have hw1Q : ∀ i, w1 i ∉ (Q i).walk.support := fun i h =>
    hQE i _ ((mem_vertices _ _).2 h) (hWE (hw1W i))
  have hw2Q : ∀ i, w2 i ∉ (Q i).walk.support := fun i h =>
    hQE i _ ((mem_vertices _ _).2 h) (hWE (hw2W i))
  have hCpath : ∀ i, (SimpleGraph.Walk.cons (adj1 i) ((Q i).walk.append
      (SimpleGraph.Walk.cons (adj2 i) SimpleGraph.Walk.nil))).IsPath := by
    intro i
    rw [SimpleGraph.Walk.cons_isPath_iff]
    constructor
    · apply append_isPath _ _ (Q i).isPath
      · rw [SimpleGraph.Walk.cons_isPath_iff]
        refine ⟨SimpleGraph.Walk.IsPath.nil, ?_⟩
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton]
        intro h; exact hw2Q i (by rw [← h]; exact SimpleGraph.Walk.end_mem_support _)
      · intro z hz hz'
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
          List.mem_singleton, List.not_mem_nil, or_false] at hz'
        rcases hz' with h | h
        · exact h
        · exact absurd (h ▸ hz) (hw2Q i)
    · rw [SimpleGraph.Walk.mem_support_append_iff]
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.mem_singleton, List.not_mem_nil, or_false]
      rintro (h | h | h)
      · exact hw1Q i h
      · exact hw1Q i (by rw [h]; exact SimpleGraph.Walk.end_mem_support _)
      · exact hne12 i h
  let Cn : Fin r → Path G := fun i => ⟨w1 i, w2 i, _, hCpath i⟩
  have hCv : ∀ i z, z ∈ (Cn i).vertices ↔ z = w1 i ∨ z ∈ (Q i).vertices ∨ z = w2 i := by
    intro i z
    rw [mem_vertices, mem_vertices]
    simp only [Cn, SimpleGraph.Walk.support_cons, List.mem_cons,
      SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_nil, List.mem_singleton,
      List.not_mem_nil, or_false]
    constructor
    · rintro (h | h | h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inl (by rw [h]; exact SimpleGraph.Walk.end_mem_support _))
      · exact Or.inr (Or.inr h)
    · rintro (h | h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr h))
  -- endpoints of connectors are in E0 with g-image in Q
  have hsplit : ∀ i z, z ∈ (Cn i).vertices → z ∈ (Q i).vertices ∨ (z ∈ W ∧ g z ∈ (Q i).vertices) := by
    intro i z hz
    rcases (hCv i z).1 hz with rfl | h | rfl
    · exact Or.inr ⟨hw1W i, by rw [hw1 i]; exact first_mem _⟩
    · exact Or.inl h
    · exact Or.inr ⟨hw2W i, by rw [hw2 i]; exact last_mem _⟩
  have J1 : ∀ i ∈ (Finset.univ : Finset (Fin r)), ∀ j ∈ (Finset.univ : Finset (Fin r)), i ≠ j →
      Disjoint (Cn i).vertices (Cn j).vertices := by
    intro i _ j _ hij
    rw [Finset.disjoint_left]
    intro z hzi hzj
    rcases hsplit i z hzi with h | ⟨hW1, hg1⟩ <;> rcases hsplit j z hzj with h' | ⟨hW2, hg2⟩
    · exact Finset.disjoint_left.1 (hD i j hij) h h'
    · exact hQE i z h (hWE hW2)
    · exact hQE j z h' (hWE hW1)
    · exact Finset.disjoint_left.1 (hD i j hij) hg1 hg2
  have J5 : ∀ i ∈ (Finset.univ : Finset (Fin r)), (Cn i).first ≠ (Cn i).last :=
    fun i _ => hne12 i
  have J2 : ∀ i ∈ (Finset.univ : Finset (Fin r)),
      (∃ P ∈ s, (Cn i).first = P.first ∨ (Cn i).first = P.last) ∧
      (∃ P ∈ s, (Cn i).last = P.first ∨ (Cn i).last = P.last) := by
    intro i _
    obtain ⟨P, hP, hPe⟩ := Finset.mem_image.1 (hw1W i)
    obtain ⟨P', hP', hPe'⟩ := Finset.mem_image.1 (hw2W i)
    exact ⟨⟨P, hP, Or.inr hPe.symm⟩, ⟨P', hP', Or.inr hPe'.symm⟩⟩
  have J3 : ∀ i ∈ (Finset.univ : Finset (Fin r)), ∀ z ∈ (Cn i).vertices, z ∈ verts s →
      z = (Cn i).first ∨ z = (Cn i).last := by
    intro i _ z hz hzs
    rcases (hCv i z).1 hz with h | h | h
    · exact Or.inl h
    · exact absurd (hQR i h) (Finset.disjoint_left.1 hvR hzs)
    · exact Or.inr h
  have J4 : ∀ P ∈ s, ∀ i ∈ (Finset.univ : Finset (Fin r)), ∀ j ∈ (Finset.univ : Finset (Fin r)),
      ∀ z z' : Fin n, (z = (Cn i).first ∨ z = (Cn i).last) →
      (z' = (Cn j).first ∨ z' = (Cn j).last) → z ∈ P.vertices → z' ∈ P.vertices → z = z' := by
    intro P hP i _ j _ z z' hz hz' hzP hz'P
    have hzW : z ∈ W := by rcases hz with rfl | rfl; exacts [hw1W i, hw2W i]
    have hz'W : z' ∈ W := by rcases hz' with rfl | rfl; exacts [hw1W j, hw2W j]
    rw [hWlast z hzW P hP hzP, hWlast z' hz'W P hP hz'P]
  obtain ⟨s', hPW', hcard', hverts', hends'⟩ :=
    iterate Cn Finset.univ s hs J1 J5 J2 J3 J4
  refine ⟨s', hPW', ?_, ?_, ?_, hends'⟩
  · rw [Finset.card_univ, Fintype.card_fin] at hcard'
    have : (s'.card : ℝ) + r = s.card := by exact_mod_cast hcard'
    have h4 : t * (s.card : ℝ) / 4 ≤ r := by
      have := hr; linarith
    nlinarith
  · rw [hverts']; exact Finset.subset_union_left
  · rw [hverts']
    intro z hz
    rw [Finset.mem_union] at hz ⊢
    rcases hz with h | h
    · exact Or.inl h
    · obtain ⟨i, _, hzi⟩ := Finset.mem_biUnion.1 h
      rcases (hCv i z).1 hzi with rfl | h' | rfl
      · exact Or.inl (hWverts _ (hw1W i))
      · exact Or.inr (hQR i h')
      · exact Or.inl (hWverts _ (hw2W i))

end Round

end L5

namespace L5

open Classical

lemma singleton_cycle {n k : ℕ} (G : SimpleGraph (Fin n)) (t : ℝ) (ht : 0 < t) (hG : Tough G t)
    (hk : 2 ≤ k) (hstop : (1 - t / 4) ^ (k - 1) * (n : ℝ) < 2)
    (V : Fin (k + 1) → Finset (Fin n)) (hV : ∀ i j, i ≠ j → Disjoint (V i) (V j))
    (v : Fin n) (hnb : ∀ i : Fin (k + 1), i ≠ 0 → ∃ u ∈ V i, G.Adj v u) :
    ∃ c : G.Walk v v, c.IsCycle := by
  choose u hu hadj using fun i : Fin k => hnb i.succ (Fin.succ_ne_zero i)
  have hu_inj : Function.Injective u := by
    intro i j hij
    by_contra h
    have hd := hV i.succ j.succ (fun h' => h (Fin.succ_injective _ h'))
    exact Finset.disjoint_left.1 hd (hu i) (hij ▸ hu j)
  have hu_ne : ∀ i, u i ≠ v := fun i h => (hadj i).ne h.symm
  set Wv : Finset (Fin n) := Finset.univ \ {v} with hWv
  have huW : ∀ i, u i ∈ Wv := fun i => by simp [hWv, hu_ne i]
  by_cases hcase : ∃ i j, i ≠ j ∧ component G Wv (u i) = component G Wv (u j)
  · obtain ⟨i, j, hij, heq⟩ := hcase
    have hmem : u j ∈ component G Wv (u i) := heq ▸ self_mem_component G Wv (huW j)
    obtain ⟨p, hp⟩ := reach_of_mem_component G Wv hmem
    have hqv : ∀ z ∈ p.bypass.support, z ≠ v := by
      intro z hz hzv
      have := hp z (SimpleGraph.Walk.support_bypass_subset_support p hz)
      simp [hWv, hzv] at this
    let pw := p.bypass.append (SimpleGraph.Walk.cons (hadj j).symm SimpleGraph.Walk.nil)
    refine ⟨SimpleGraph.Walk.cons (hadj i) pw, ?_⟩
    rw [SimpleGraph.Walk.cons_isCycle_iff]
    constructor
    · apply append_isPath _ _ p.bypass_isPath
      · rw [SimpleGraph.Walk.cons_isPath_iff]
        refine ⟨SimpleGraph.Walk.IsPath.nil, ?_⟩
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton]
        exact hu_ne j
      · intro z hz hz'
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
          List.mem_singleton, List.not_mem_nil, or_false] at hz'
        rcases hz' with h | h
        · exact h
        · exact absurd h (hqv z hz)
    · simp only [pw, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_cons,
        SimpleGraph.Walk.edges_nil, List.mem_append, List.mem_singleton, List.mem_cons,
        List.not_mem_nil, or_false]
      rintro (h | h)
      · exact hqv v (SimpleGraph.Walk.fst_mem_support_of_mem_edges _ h) rfl
      · rw [Sym2.eq_iff] at h
        rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hu_ne j h1.symm
        · exact hij (hu_inj h2)
  · exfalso
    push Not at hcase
    have hcomp : k ≤ (components G Wv).card := by
      have := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin k)))
        (t := components G Wv) (fun i => component G Wv (u i))
        (fun i _ => by
          unfold components
          exact Finset.mem_image_of_mem _ (huW i))
        (fun i _ j _ h => by by_contra hij; exact hcase i j hij h)
      simpa using this
    have hcomp' : k ≤ (components G (Finset.univ \ {v})).card := hcomp
    have htough := hG {v} (Finset.subset_univ _) (by omega)
    have hck : (k : ℝ) ≤ (components G (Finset.univ \ {v})).card := by exact_mod_cast hcomp'
    simp only [Finset.card_singleton, Nat.cast_one] at htough
    have htk : t * k ≤ 1 := by nlinarith
    have hnk : k + 1 ≤ n := by
      have hvn : v ∉ Finset.univ.image u := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        exact hu_ne
      have h1 := Finset.card_insert_of_notMem hvn
      rw [Finset.card_image_of_injective _ hu_inj, Finset.card_univ, Fintype.card_fin] at h1
      have h2 := Finset.card_le_univ (insert v (Finset.univ.image u))
      rw [Fintype.card_fin] at h2
      omega
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have ht8 : -2 ≤ -(t / 4) := by nlinarith
    have hb := one_add_mul_le_pow ht8 (k - 1)
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [hcast, ← sub_eq_add_neg] at hb
    have hn : ((k : ℝ) + 1) ≤ n := by exact_mod_cast hnk
    have h34 : (3 : ℝ) / 4 ≤ (1 - t / 4) ^ (k - 1) := by nlinarith
    nlinarith

end L5

open ThinningSprinkling306.ToughCycles

theorem solution {n k : ℕ} (G : SimpleGraph (Fin n)) (t : ℝ)
    (ht : 0 < t) (ht1 : t ≤ 1) (hG : Tough G t) (hk : 2 ≤ k)
    (hstop : (1 - t / 4) ^ (k - 1) * (n : ℝ) < 2)
    (V : Fin (k + 1) → Finset (Fin n))
    (hV : ∀ i j, i ≠ j → Disjoint (V i) (V j))
    (hV0 : (V 0).Nonempty) (F : LinearForest G (V 0))
    (hreservoirs : ∀ i : Fin (k + 1), i ≠ 0 → ToughOn G (V i) t)
    (hmatch : ∀ i : Fin (k + 1), i ≠ 0 → MatchingInto G F.endpoints (V i)) :
    CycleContaining G (V 0) := by
  classical
  set E0 := F.endpoints with hE0def
  have hE0 : E0 ⊆ V 0 := by
    intro z hz
    rw [hE0def] at hz
    unfold LinearForest.endpoints at hz
    rw [Finset.mem_biUnion] at hz
    obtain ⟨i, _, hz⟩ := hz
    rw [← F.spanning, Finset.mem_biUnion]
    refine ⟨i, Finset.mem_univ _, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact L5.first_mem _
    · exact L5.last_mem _
  have hEV : ∀ j : Fin (k + 1), j ≠ 0 → Disjoint E0 (V j) := fun j hj =>
    Finset.disjoint_of_subset_left hE0 (hV 0 j (Ne.symm hj))
  have hq0 : 0 ≤ 1 - t / 4 := by linarith
  have key : ∀ i : ℕ, i ≤ k - 1 → ∃ s : Finset (Path G), L5.PW s ∧ L5.endsOf s ⊆ E0 ∧
      V 0 ⊆ L5.verts s ∧ (∀ j : Fin (k + 1), i < j.val → Disjoint (L5.verts s) (V j)) ∧
      (s.card : ℝ) ≤ max 1 ((1 - t / 4) ^ i * n) := by
    intro i
    induction i with
    | zero =>
      intro _
      set s0 := Finset.univ.image F.paths with hs0
      have hverts0 : L5.verts s0 = V 0 := by
        unfold L5.verts; rw [hs0, Finset.image_biUnion]; exact F.spanning
      refine ⟨s0, ?_, ?_, ?_, ?_, ?_⟩
      · intro P hP Q hQ hPQ
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hP
        obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 hQ
        exact F.disjoint a b (fun h => hPQ (h ▸ rfl))
      · intro z hz
        rw [L5.mem_endsOf] at hz
        obtain ⟨P, hP, hz⟩ := hz
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hP
        rw [hE0def]; unfold LinearForest.endpoints
        rw [Finset.mem_biUnion]
        exact ⟨a, Finset.mem_univ _, by rcases hz with rfl | rfl <;> simp⟩
      · rw [hverts0]
      · intro j hj
        rw [hverts0]
        exact hV 0 j (fun h => by subst h; simp at hj)
      · have h1 : s0.card ≤ F.count := by
          have := Finset.card_image_le (s := (Finset.univ : Finset (Fin F.count))) (f := F.paths)
          simpa using this
        have h2 : F.count ≤ n := by
          have := Fintype.card_le_of_injective (fun i : Fin F.count => (F.paths i).first) (by
            intro a b hab
            by_contra h
            have hab' : (F.paths a).first = (F.paths b).first := hab
            exact Finset.disjoint_left.1 (F.disjoint a b h) (L5.first_mem _)
              (by rw [hab']; exact L5.first_mem _))
          simpa using this
        have : (s0.card : ℝ) ≤ n := by exact_mod_cast h1.trans h2
        simp only [pow_zero, one_mul]
        exact le_max_of_le_right this
    | succ i ih =>
      intro hi
      obtain ⟨s, hPW, hends, hcov, havoid, hcard⟩ := ih (by omega)
      let j0 : Fin (k + 1) := ⟨i + 1, by omega⟩
      have hj0 : j0 ≠ 0 := by
        intro h; have := congrArg Fin.val h; simp [j0] at this
      by_cases hc : s.card ≤ 1
      · refine ⟨s, hPW, hends, hcov, fun j hj => havoid j (by omega), ?_⟩
        have : (s.card : ℝ) ≤ 1 := by exact_mod_cast hc
        exact le_max_of_le_left this
      · push Not at hc
        obtain ⟨s', hPW', hcard', hsub, hsub', hends'⟩ :=
          L5.round t ht1 E0 (V j0) (hreservoirs j0 hj0) (hmatch j0 hj0) s hPW hends (hEV j0 hj0)
            (havoid j0 (by simp [j0])) (by omega)
        refine ⟨s', hPW', fun z hz => hends (hends' hz), hcov.trans hsub, ?_, ?_⟩
        · intro j hj
          apply Finset.disjoint_of_subset_left hsub'
          refine Finset.disjoint_union_left.2 ⟨havoid j (by omega), hV j0 j ?_⟩
          intro h; subst h; simp [j0] at hj
        · have hm : (s.card : ℝ) ≤ (1 - t / 4) ^ i * n := by
            by_contra h
            push Not at h
            have h2 : (1 : ℝ) < s.card := by exact_mod_cast hc
            exact absurd hcard (not_le.2 (max_lt h2 h))
          apply le_max_of_le_right
          rw [pow_succ]
          calc (s'.card : ℝ) ≤ (1 - t / 4) * s.card := hcard'
            _ ≤ (1 - t / 4) * ((1 - t / 4) ^ i * n) := mul_le_mul_of_nonneg_left hm hq0
            _ = (1 - t / 4) ^ i * (1 - t / 4) * n := by ring
  obtain ⟨s, hPW, hends, hcov, havoid, hcard⟩ := key (k - 1) le_rfl
  have hlt : (s.card : ℝ) < 2 := lt_of_le_of_lt hcard (max_lt (by norm_num) hstop)
  have hs1 : s.card ≤ 1 := by
    have : s.card < 2 := by exact_mod_cast hlt
    omega
  obtain ⟨v0, hv0⟩ := hV0
  obtain ⟨P0, hP0, _⟩ := L5.mem_verts.1 (hcov hv0)
  have hsc : s.card = 1 := le_antisymm hs1 (Finset.card_pos.2 ⟨P0, hP0⟩)
  obtain ⟨P, rfl⟩ := Finset.card_eq_one.1 hsc
  have hcovP : V 0 ⊆ P.vertices := by
    intro z hz
    obtain ⟨Q, hQ, hzQ⟩ := L5.mem_verts.1 (hcov hz)
    rw [Finset.mem_singleton] at hQ; subst hQ; exact hzQ
  have hfE : P.first ∈ E0 := hends (L5.mem_endsOf.2 ⟨P, Finset.mem_singleton_self _, Or.inl rfl⟩)
  have hlE : P.last ∈ E0 := hends (L5.mem_endsOf.2 ⟨P, Finset.mem_singleton_self _, Or.inr rfl⟩)
  let jk : Fin (k + 1) := Fin.last k
  have hjk : jk ≠ 0 := by
    intro h; have := congrArg Fin.val h; simp [jk] at this; omega
  have hPV : ∀ z ∈ P.walk.support, z ∉ V jk := by
    intro z hz hzV
    have hd := havoid jk (by simp [jk]; omega)
    exact Finset.disjoint_left.1 hd (L5.mem_verts.2 ⟨P, Finset.mem_singleton_self _,
      (L5.mem_vertices P z).2 hz⟩) hzV
  by_cases hfl : P.first = P.last
  · -- singleton forest
    have hsing : P.vertices = {P.first} := by
      obtain ⟨f, l, w, hw⟩ := P
      simp only at hfl ⊢
      subst hfl
      rw [SimpleGraph.Walk.isPath_iff_eq_nil] at hw
      subst hw
      simp [Path.vertices]
    obtain ⟨c, hc⟩ := L5.singleton_cycle G t ht hG hk hstop V hV P.first (by
      intro i hi
      obtain ⟨g, hg, _⟩ := L5.matching_fun (hmatch i hi)
      exact ⟨g P.first, (hg _ hfE).1, (hg _ hfE).2⟩)
    refine ⟨P.first, c, hc, ?_⟩
    intro w hw
    have := hcovP hw
    rw [hsing, Finset.mem_singleton] at this
    subst this
    exact SimpleGraph.Walk.start_mem_support _
  · obtain ⟨g, hg, hginj⟩ := L5.matching_fun (hmatch jk hjk)
    have haV := (hg _ hfE).1
    have hbV := (hg _ hlE).1
    have hab : g P.first ≠ g P.last := fun h => hfl (hginj _ hfE _ hlE h)
    have hR := hreservoirs jk hjk
    have hc1 : (components G (V jk)).card ≤ 1 := by
      by_contra h
      push Not at h
      have := hR ∅ (Finset.empty_subset _) (by rw [Finset.sdiff_empty]; omega)
      rw [Finset.sdiff_empty, Finset.card_empty, Nat.cast_zero] at this
      have h2 : (2 : ℝ) ≤ (components G (V jk)).card := by exact_mod_cast h
      nlinarith
    have hca : component G (V jk) (g P.first) ∈ components G (V jk) := by
      unfold components; exact Finset.mem_image_of_mem _ haV
    have hcb : component G (V jk) (g P.last) ∈ components G (V jk) := by
      unfold components; exact Finset.mem_image_of_mem _ hbV
    have heq := Finset.card_le_one.1 hc1 _ hca _ hcb
    have hmem : g P.last ∈ component G (V jk) (g P.first) :=
      heq ▸ L5.self_mem_component G _ hbV
    obtain ⟨p, hp⟩ := L5.reach_of_mem_component G (V jk) hmem
    have hqV : ∀ z ∈ p.bypass.support, z ∈ V jk := fun z hz =>
      hp z (SimpleGraph.Walk.support_bypass_subset_support p hz)
    have hfa : G.Adj P.first (g P.first) := (hg _ hfE).2
    have hbl : G.Adj (g P.last) P.last := (hg _ hlE).2.symm
    let pw := p.bypass.append (SimpleGraph.Walk.cons hbl P.walk.reverse)
    refine ⟨P.first, SimpleGraph.Walk.cons hfa pw, ?_, ?_⟩
    · rw [SimpleGraph.Walk.cons_isCycle_iff]
      constructor
      · apply L5.append_isPath _ _ p.bypass_isPath
        · rw [SimpleGraph.Walk.cons_isPath_iff]
          refine ⟨(SimpleGraph.Walk.isPath_reverse_iff _).2 P.isPath, ?_⟩
          rw [SimpleGraph.Walk.support_reverse, List.mem_reverse]
          intro h; exact hPV _ h hbV
        · intro z hz hz'
          rw [SimpleGraph.Walk.support_cons, List.mem_cons, SimpleGraph.Walk.support_reverse,
            List.mem_reverse] at hz'
          rcases hz' with h | h
          · exact h
          · exact absurd (hqV z hz) (hPV z h)
      · simp only [pw, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_cons,
          List.mem_append, List.mem_cons]
        rintro (h | h | h)
        · exact hPV _ (SimpleGraph.Walk.start_mem_support _)
            (hqV _ (SimpleGraph.Walk.fst_mem_support_of_mem_edges _ h))
        · rw [Sym2.eq_iff] at h
          rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hPV _ (SimpleGraph.Walk.start_mem_support _) (h1 ▸ hbV)
          · exact hfl h1
        · have := SimpleGraph.Walk.snd_mem_support_of_mem_edges _ h
          rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
          exact hPV _ this haV
    · intro w hw
      have hwP := (L5.mem_vertices P w).1 (hcovP hw)
      rw [SimpleGraph.Walk.support_cons, List.mem_cons]
      right
      simp only [pw, SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_cons,
        List.mem_cons, SimpleGraph.Walk.support_reverse, List.mem_reverse]
      exact Or.inr (Or.inr hwP)
