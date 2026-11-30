-- Prove2me | solution 1 for SelfCorrect3D.Memory.connected_subgraph_count
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:16:59.524235+00:00
-- url     : https://prove2.me/submissions/6ff9471a-87e0-45d9-9d99-a0e2793a106b

import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

namespace SelfCorrect3D.Memory

open Classical in
/-- **Lemma 5.9 (counting witness subgraphs).** Balasubramanian, Davydova, Lin, *A passive self-correcting quantum memory in three dimensions*, arXiv:2605.10943, Lemma 5.9,
p. 64: "The number of witness subgraphs with m nodes is ≤ |V₂|(∆ + 1)^{2m}."

For every finite simple graph `G` of maximum degree at most `Δ`, every vertex set `V₂` and every
`m`, the number of `m`-element vertex sets `S` that meet `V₂` and induce a connected subgraph is at
most `|V₂| (Δ + 1)^{2m}`.

**Formalization Note (generalization).** A witness subgraph is a connected induced subgraph of the
decoding graph `G` (maximum degree `Δ`, p. 62) containing a node of `G₂` with vertex set `V₂`
(proof of Lemma 5.9: "it is sufficient for it to contain any v⁽²⁾ ∈ G₂"); the statement counts all
such sets, for any graph. `Δ = 0` is allowed. -/
theorem _root_.solution {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (Δ : ℕ) (hΔ : ∀ v, G.degree v ≤ Δ) (V₂ : Finset V) (m : ℕ) :
    (Finset.univ.filter fun S : Finset V =>
        S.card = m ∧ (S ∩ V₂).Nonempty ∧ (G.induce (S : Set V)).Connected).card ≤
      V₂.card * (Δ + 1) ^ (2 * m)  := by
  classical
  have walkAll : ∀ (n : ℕ) (S : Finset V), S.card = n → (G.induce (S : Set V)).Connected → ∀ v ∈ S,
      ∃ l : List V, l.head? = some v ∧ l.length + 1 = 2 * n ∧ l.IsChain (fun a b => a = b ∨ G.Adj a b)
        ∧ l.toFinset = S := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro S hn hc v hv
      by_cases h1 : n = 1
      · have e : S = {v} := by
          obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (hn.trans h1)
          rw [ha] at hv ⊢
          rw [Finset.mem_singleton.1 hv]
        refine ⟨[v], rfl, by simp [h1], List.isChain_singleton _, by simp [e]⟩
      have n2 : 2 ≤ n := by
        have : 0 < S.card := Finset.card_pos.2 ⟨v, hv⟩
        omega
      have cardT : Fintype.card (S : Set V) = n := by
        rw [← hn]; simp
      have step : ∃ w ∈ S, w ≠ v ∧ (G.induce ((S.erase w : Finset V) : Set V)).Connected ∧ ∃ u ∈ S.erase w, G.Adj u w := by
        set H := G.induce (S : Set V) with hH
        obtain ⟨T, hT, htree⟩ := hc.exists_isTree_le
        have nt : Nontrivial (S : Set V) := by
          rw [← Fintype.one_lt_card_iff_nontrivial, cardT]; omega
        obtain ⟨w, hwv, hdeg⟩ : ∃ w : (S : Set V), w.1 ≠ v ∧ T.degree w = 1 := by
          obtain ⟨a, b, hab, ha, hb⟩ : ∃ a b : (S : Set V), a ≠ b ∧ T.degree a = 1 ∧ T.degree b = 1 := by
            exact htree.exists_ne_and_degree_eq_one
          by_cases hav : a.1 = v
          · exact ⟨b, fun h => hab (Subtype.ext (hav.trans h.symm)), hb⟩
          · exact ⟨a, hav, ha⟩
        have delT : (T.induce {w}ᶜ).Connected := htree.isConnected.induce_compl_singleton_of_degree_eq_one hdeg
        obtain ⟨u, hu⟩ := (T.degree_pos_iff_exists_adj w).1 (by omega)
        have adjG : G.Adj u.1 w.1 := (hT hu).symm
        refine ⟨w.1, w.2, hwv, ?_, u.1, Finset.mem_erase.2 ⟨fun h => ?_, u.2⟩, adjG⟩
        · let φ : T.induce {w}ᶜ →g G.induce ((S.erase w.1 : Finset V) : Set V) :=
            { toFun := fun x => ⟨x.1.1, by
                refine Finset.mem_coe.2 (Finset.mem_erase.2 ⟨fun h => x.2 ?_, x.1.2⟩)
                exact Subtype.ext h⟩
              map_rel' := fun {a b} h => hT h }
          refine delT.map φ ?_
          rintro ⟨y, hy⟩
          have hy' := Finset.mem_erase.1 (Finset.mem_coe.1 hy)
          refine ⟨⟨⟨y, hy'.2⟩, fun h => hy'.1 (congrArg Subtype.val h)⟩, rfl⟩
        · exact hu.ne (Subtype.ext h.symm)
      obtain ⟨w, hw, hwv, hcon, u, hu, huw⟩ := step
      have cE : (S.erase w).card = n - 1 := by rw [Finset.card_erase_of_mem hw, hn]
      obtain ⟨l, hh, hl, hch, hset⟩ := ih (n-1) (by omega) (S.erase w) cE hcon v (Finset.mem_erase.2 ⟨hwv.symm, hv⟩)
      have ul : u ∈ l := by rw [← List.mem_toFinset, hset]; exact hu
      obtain ⟨p, q, rfl⟩ := List.append_of_mem ul
      refine ⟨p ++ u :: w :: u :: q, ?_, ?_, ?_, ?_⟩
      · cases p with
        | nil => simpa using hh
        | cons a p => simpa using hh
      · simp only [List.length_append, List.length_cons] at hl ⊢; omega
      · rw [List.isChain_split] at hch ⊢
        refine ⟨hch.1, ?_⟩
        refine List.IsChain.cons_cons (Or.inr huw) (List.IsChain.cons_cons (Or.inr huw.symm) hch.2)
      · have : (p ++ u :: w :: u :: q).toFinset = insert w (p ++ u :: q).toFinset := by
          ext x
          simp only [List.mem_toFinset, Finset.mem_insert, List.mem_append, List.mem_cons]
          tauto
        rw [this, hset, Finset.insert_erase hw]
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    have : (Finset.univ.filter fun S : Finset V => S.card = 0 ∧ (S ∩ V₂).Nonempty ∧ (G.induce (S : Set V)).Connected) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro S _ ⟨h0, hne, _⟩
      rw [Finset.card_eq_zero.1 h0, Finset.empty_inter] at hne
      exact Finset.not_nonempty_empty hne
    rw [this]; simp
  let nb : V → List V := fun a => a :: (G.neighborFinset a).toList
  let stepf : V → Fin (Δ+1) → V := fun a i => (nb a).getD i.1 a
  have stepsurj : ∀ a b, (a = b ∨ G.Adj a b) → ∃ i : Fin (Δ+1), stepf a i = b := by
    intro a b h
    have mem : b ∈ nb a := by
      rcases h with h | h
      · subst h; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (Finset.mem_toList.2 ((G.mem_neighborFinset a b).2 h))
    obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 mem
    have len : (nb a).length ≤ Δ + 1 := by
      simp only [nb, List.length_cons, Finset.length_toList, SimpleGraph.card_neighborFinset_eq_degree]
      exact Nat.succ_le_succ (hΔ a)
    refine ⟨⟨i, by omega⟩, ?_⟩
    show (nb a).getD i a = b
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    exact e
  let run : V → List (Fin (Δ+1)) → List V := fun v c => c.scanl stepf v
  have code : ∀ (l : List V) (a : V), (a :: l).IsChain (fun a b => a = b ∨ G.Adj a b) →
      ∃ c : List (Fin (Δ+1)), c.length = l.length ∧ run a c = a :: l := by
    intro l
    induction l with
    | nil => intro a _; exact ⟨[], rfl, rfl⟩
    | cons b l ih =>
      intro a h
      rw [List.isChain_cons_cons] at h
      obtain ⟨i, hi⟩ := stepsurj a b h.1
      obtain ⟨c, hc1, hc2⟩ := ih b h.2
      refine ⟨i :: c, by simp [hc1], ?_⟩
      show (i :: c).scanl stepf a = a :: b :: l
      rw [List.scanl_cons, hi]
      exact congrArg (a :: ·) hc2
  let dec : V × (Fin (2*m) → Fin (Δ+1)) → Finset V := fun x => ((run x.1 (List.ofFn x.2)).take (2*m-1)).toFinset
  have sub : (Finset.univ.filter fun S : Finset V => S.card = m ∧ (S ∩ V₂).Nonempty ∧ (G.induce (S : Set V)).Connected)
      ⊆ (V₂ ×ˢ Finset.univ).image dec := by
    intro S hS
    obtain ⟨_, hcard, hne, hcon⟩ := Finset.mem_filter.1 hS
    obtain ⟨v, hv⟩ := hne
    rw [Finset.mem_inter] at hv
    obtain ⟨l, hh, hl, hch, hset⟩ := walkAll m S hcard hcon v hv.1
    cases l with
    | nil => simp at hh
    | cons a t =>
      have av : a = v := by simpa using hh
      subst av
      obtain ⟨c, hc1, hc2⟩ := code t a hch
      have tl : t.length + 2 = 2 * m := by simp only [List.length_cons] at hl; omega
      set c' : List (Fin (Δ+1)) := c ++ List.replicate (2*m - c.length) 0 with hc'
      have c'len : (c'.take (2*m)).length = 2*m := by
        rw [hc', List.length_take, List.length_append, List.length_replicate]; omega
      set f : Fin (2*m) → Fin (Δ+1) := fun i => (c'.take (2*m)).get ⟨i.1, by rw [c'len]; exact i.2⟩ with hf
      have ofn : List.ofFn f = c'.take (2*m) := by
        apply List.ext_getElem
        · rw [List.length_ofFn, c'len]
        · intro i h1 h2
          rw [List.getElem_ofFn]
          rfl
      refine Finset.mem_image.2 ⟨(a, f), Finset.mem_product.2 ⟨hv.2, Finset.mem_univ _⟩, ?_⟩
      show ((run a (List.ofFn f)).take (2*m-1)).toFinset = S
      have pre : (run a (List.ofFn f)).take (2*m-1) = a :: t := by
        rw [ofn]
        have e1 : c'.take (2*m) = c ++ (List.replicate (2*m - c.length) (0 : Fin (Δ+1))).take (2*m - c.length) := by
          rw [hc', List.take_append, List.take_of_length_le (by omega : c.length ≤ 2*m)]
        rw [e1]
        show ((c ++ _).scanl stepf a).take (2*m-1) = a :: t
        rw [List.scanl_append]
        have len : (c.scanl stepf a).length = 2*m-1 := by rw [List.length_scanl]; omega
        rw [List.take_left' len]
        exact hc2
      rw [pre]
      exact hset
  refine (Finset.card_le_card sub).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]


end SelfCorrect3D.Memory

