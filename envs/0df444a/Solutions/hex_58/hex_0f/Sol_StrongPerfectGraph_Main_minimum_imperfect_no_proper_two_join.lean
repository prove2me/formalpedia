-- Prove2me | solution 1 for StrongPerfectGraph.Main.minimum_imperfect_no_proper_two_join
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:30:02.777296+00:00
-- url     : https://prove2.me/submissions/953fecf8-3216-4d79-b3f9-edf279524e1d

import Mathlib
import Definitions.hex_87.hex_da.Def_StrongPerfectGraph_Main_IsMinimumImperfect
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_33.hex_51.Def_StrongPerfectGraph_Main_IsInducedPath
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_34.hex_b0.Def_StrongPerfectGraph_Main_IsPerfect
open StrongPerfectGraph.Main
namespace MI1
variable {V W : Type*}
theorem cliqueNum_le_of_emb [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) : G.cliqueNum ≤ H.cliqueNum := by
  classical
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  have hc : H.IsClique ((s.map f.toEmbedding : Finset W) : Set W) := by
    intro a ha b hb hab
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at ha hb
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', hb', rfl⟩ := hb
    have : a' ≠ b' := fun h => hab (by rw [h])
    exact (f.map_adj_iff).2 (hs.1 ha' hb' this)
  have := hc.card_le_cliqueNum
  simpa [hs.2] using this
theorem chromaticNumber_eq_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.chromaticNumber = H.chromaticNumber :=
  le_antisymm (SimpleGraph.chromaticNumber_mono_of_hom e.toHom)
    (SimpleGraph.chromaticNumber_mono_of_hom e.symm.toHom)
theorem cliqueNum_eq_of_iso [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.cliqueNum = H.cliqueNum :=
  le_antisymm (cliqueNum_le_of_emb e.toEmbedding) (cliqueNum_le_of_emb e.symm.toEmbedding)
def complEmb {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) : Gᶜ ↪g Hᶜ :=
  ⟨f.toEmbedding, by
    intro a b
    simp only [SimpleGraph.compl_adj, RelEmbedding.coe_toEmbedding]
    rw [f.map_adj_iff, f.injective.ne_iff]⟩
theorem isHole_map {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) {l : List V}
    (h : IsHole G l) : IsHole H (l.map f) := by
  obtain ⟨h4, hnd, hadj⟩ := h
  refine ⟨by simpa using h4, hnd.map f.injective, ?_⟩
  intro i j
  have hi : i.val < l.length := by simpa using i.2
  have hj : j.val < l.length := by simpa using j.2
  have := hadj ⟨i.val, hi⟩ ⟨j.val, hj⟩
  simp only [List.get_eq_getElem, List.getElem_map, List.length_map] at this ⊢
  rw [f.map_adj_iff]
  exact this
theorem isBerge_of_emb {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) (hH : IsBerge H) :
    IsBerge G := by
  refine ⟨fun c hc => ?_, fun c hc => ?_⟩
  · simpa using hH.1 _ (isHole_map f hc)
  · simpa using hH.2 _ (isHole_map (complEmb f) hc)
theorem chi_eq_of_small [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : IsMinimumImperfect G) [Fintype W] (H : SimpleGraph W) (hW : Fintype.card W < Fintype.card V)
    (hH : IsBerge H) : H.chromaticNumber = (H.cliqueNum : ℕ∞) := by
  classical
  let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let i1 : H ≃g H.map e.toEmbedding := SimpleGraph.Iso.map e H
  have hB : IsBerge (H.map e.toEmbedding) := isBerge_of_emb i1.symm.toEmbedding hH
  have hP := hG.2.2 _ hW _ hB Set.univ
  let i2 := SimpleGraph.induceUnivIso (H.map e.toEmbedding)
  rw [chromaticNumber_eq_of_iso i2, cliqueNum_eq_of_iso i2] at hP
  rw [chromaticNumber_eq_of_iso i1, cliqueNum_eq_of_iso i1]
  exact hP
theorem minimum_imperfect_chi' [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsMinimumImperfect G) :
    (∀ X : Set V, X ≠ Set.univ →
      (G.induce X).chromaticNumber = ((G.induce X).cliqueNum : ℕ∞)) ∧
    G.chromaticNumber ≠ (G.cliqueNum : ℕ∞) := by
  classical
  have key : ∀ X : Set V, X ≠ Set.univ →
      (G.induce X).chromaticNumber = ((G.induce X).cliqueNum : ℕ∞) := by
    intro X hX
    obtain ⟨v, hv⟩ : ∃ v, v ∉ X := by
      by_contra h; push Not at h; exact hX (Set.eq_univ_iff_forall.2 h)
    have hlt : Fintype.card X < Fintype.card V := Fintype.card_subtype_lt hv
    exact chi_eq_of_small hG (G.induce X) hlt (isBerge_of_emb (SimpleGraph.Embedding.induce X) hG.1)
  refine ⟨key, fun h => hG.2.1 ?_⟩
  intro X
  by_cases hX : X = Set.univ
  · subst hX
    let i := SimpleGraph.induceUnivIso G
    rw [chromaticNumber_eq_of_iso i, cliqueNum_eq_of_iso i]; exact h
  · exact key X hX
end MI1
namespace MI3
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
def ColHyp (G : SimpleGraph V) (T : Set V) : Prop :=
  ∀ U : Finset V, (↑U ⊆ T) → ∀ S : Finset ℕ,
    (∀ K : Finset V, K ⊆ U → G.IsClique (K : Set V) → K.card ≤ S.card) →
    ∃ f : V → ℕ, (∀ v ∈ U, f v ∈ S) ∧ ∀ u ∈ U, ∀ v ∈ U, G.Adj u v → f u ≠ f v
omit [Fintype V] [DecidableEq V] in
theorem colHyp_mono {G : SimpleGraph V} {T T' : Set V} (h : ColHyp G T) (hT : T' ⊆ T) :
    ColHyp G T' := fun U hU S hS => h U (hU.trans hT) S hS
theorem lemmaW (G : SimpleGraph V) (T : Set V) (hT : ColHyp G T) :
    ∀ (n : ℕ) (w : V → ℕ), ∑ v, w v = n → (∀ v, v ∉ T → w v = 0) → ∀ S : Finset ℕ,
      (∀ K : Finset V, G.IsClique (K : Set V) → ∑ v ∈ K, w v ≤ S.card) →
      ∃ c : V → Finset ℕ, (∀ v, c v ⊆ S) ∧ (∀ v, (c v).card = w v) ∧
        ∀ u v, G.Adj u v → Disjoint (c u) (c v) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro w hwn hwT S hK
  by_cases hsmall : ∀ v, w v ≤ 1
  · 
    set U : Finset V := univ.filter (fun v => w v = 1) with hU
    have hUT : (↑U : Set V) ⊆ T := by
      intro v hv
      have hv' : w v = 1 := by simpa [hU] using hv
      by_contra h
      have := hwT v h
      omega
    obtain ⟨f, hfS, hf⟩ := hT U hUT S (by
      intro K hKU hcl
      have := hK K hcl
      have h1 : ∑ v ∈ K, w v = K.card := by
        rw [card_eq_sum_ones]
        apply sum_congr rfl
        intro v hv
        have := hKU hv
        simp [hU] at this
        exact this
      omega)
    refine ⟨fun v => if w v = 1 then {f v} else ∅, ?_, ?_, ?_⟩
    · intro v
      dsimp only
      split_ifs with h
      · simp only [singleton_subset_iff]
        exact hfS v (by simp [hU, h])
      · exact empty_subset _
    · intro v
      dsimp only
      split_ifs with h
      · simp [h]
      · have := hsmall v
        simp only [card_empty]
        omega
    · intro u v huv
      dsimp only
      split_ifs with h1 h2
      · rw [disjoint_singleton]
        exact hf u (by simp [hU, h1]) v (by simp [hU, h2]) huv
      · exact disjoint_empty_right _
      · exact disjoint_empty_left _
      · exact disjoint_empty_left _
  · push Not at hsmall
    obtain ⟨x, hx⟩ := hsmall
    have hxT : x ∈ T := by
      by_contra h
      have := hwT x h
      omega
    set w0 : V → ℕ := Function.update w x (w x - 1) with hw0
    have hw0x : w0 x = w x - 1 := by simp [hw0]
    have hw0o : ∀ v, v ≠ x → w0 v = w v := fun v hv => by simp [hw0, hv]
    have hw0le : ∀ v, w0 v ≤ w v := by
      intro v
      by_cases h : v = x
      · subst h; omega
      · rw [hw0o v h]
    have hlt0 : ∑ v, w0 v < n := by
      rw [← hwn]
      apply sum_lt_sum (fun v _ => hw0le v) ⟨x, mem_univ _, by omega⟩
    obtain ⟨c0, hc0S, hc0card, hc0dis⟩ := ih _ hlt0 w0 rfl (by
      intro v hv
      have hvx : v ≠ x := fun h => hv (h ▸ hxT)
      rw [hw0o v hvx]; exact hwT v hv) S (by
      intro K hcl
      exact (sum_le_sum (fun v _ => hw0le v)).trans (hK K hcl))
    have hx0 : (c0 x).Nonempty := by
      rw [← card_pos, hc0card x]; omega
    obtain ⟨γ, hγ⟩ := hx0
    have hγS : γ ∈ S := hc0S x hγ
    set D : Finset V := univ.filter (fun y => y ≠ x ∧ γ ∈ c0 y) with hD
    have hxD : x ∉ D := by simp [hD]
    have hDpos : ∀ y ∈ D, 1 ≤ w0 y := by
      intro y hy
      simp only [hD, mem_filter, mem_univ, true_and] at hy
      rw [← hc0card y]
      exact card_pos.2 ⟨γ, hy.2⟩
    set w1 : V → ℕ := fun v => if v ∈ D then w0 v - 1 else w0 v with hw1
    have hw1le : ∀ v, w1 v ≤ w0 v := by
      intro v; simp only [hw1]; split_ifs <;> omega
    have hlt1 : ∑ v, w1 v < n := lt_of_le_of_lt (sum_le_sum (fun v _ => hw1le v)) hlt0
    have hK1 : ∀ K : Finset V, G.IsClique (K : Set V) → ∑ v ∈ K, w1 v ≤ (S.erase γ).card := by
      intro K hcl
      rw [card_erase_of_mem hγS]
      by_contra hcon
      have h1 : ∑ v ∈ K, w1 v ≤ ∑ v ∈ K, w0 v := sum_le_sum (fun v _ => hw1le v)
      have h0 : ∑ v ∈ K, w0 v ≤ S.card :=
        (sum_le_sum (fun v _ => hw0le v)).trans (hK K hcl)
      have hKD : ∀ y ∈ K, y ∉ D := by
        intro y hyK hyD
        have : ∑ v ∈ K, w1 v < ∑ v ∈ K, w0 v := by
          apply sum_lt_sum (fun v _ => hw1le v)
          refine ⟨y, hyK, ?_⟩
          have := hDpos y hyD
          simp only [hw1, hyD, if_true]
          omega
        omega
      have heq : ∑ v ∈ K, w0 v = S.card := by omega
      have hcov : K.biUnion c0 = S := by
        apply eq_of_subset_of_card_le
        · intro z hz
          simp only [mem_biUnion] at hz
          obtain ⟨y, _, hy⟩ := hz
          exact hc0S y hy
        · rw [card_biUnion]
          · rw [← heq]
            exact le_of_eq (sum_congr rfl (fun v _ => (hc0card v).symm))
          · intro y hy y' hy' hne
            exact hc0dis y y' (hcl hy hy' hne)
      rw [← hcov] at hγS
      simp only [mem_biUnion] at hγS
      obtain ⟨y, hyK, hyγ⟩ := hγS
      have hyx : y = x := by
        by_contra hne
        exact hKD y hyK (by simp [hD, hne, hyγ])
      subst hyx
      have hw := hK K hcl
      have e1 : ∑ v ∈ K, w v = w y + ∑ v ∈ K.erase y, w v := (add_sum_erase K w hyK).symm
      have e2 : ∑ v ∈ K, w0 v = w0 y + ∑ v ∈ K.erase y, w0 v := (add_sum_erase K w0 hyK).symm
      have e3 : ∑ v ∈ K.erase y, w0 v = ∑ v ∈ K.erase y, w v :=
        sum_congr rfl (fun v hv => hw0o v (ne_of_mem_erase hv))
      omega
    obtain ⟨c1, hc1S, hc1card, hc1dis⟩ := ih _ hlt1 w1 rfl (by
      intro v hv
      have := hwT v hv
      have := hw1le v
      have := hw0le v
      omega) (S.erase γ) hK1
    have hγc1 : ∀ v, γ ∉ c1 v := fun v h => by
      have := hc1S v h; simp at this
    refine ⟨fun v => c1 v ∪ (if v = x ∨ v ∈ D then {γ} else ∅), ?_, ?_, ?_⟩
    · intro v
      dsimp only
      apply union_subset ((hc1S v).trans (erase_subset _ _))
      split_ifs
      · simpa using hγS
      · exact empty_subset _
    · intro v
      dsimp only
      rw [card_union_of_disjoint]
      · rw [hc1card v]
        by_cases hvx : v = x
        · subst hvx
          simp only [hw1, hxD, if_false, true_or, if_true, card_singleton]
          omega
        · by_cases hvD : v ∈ D
          · have := hDpos v hvD
            simp only [hw1, hvD, if_true, or_true, card_singleton]
            rw [← hw0o v hvx]; omega
          · simp only [hw1, hvD, if_false, hvx, or_false, card_empty]
            rw [hw0o v hvx]; rfl
      · split_ifs
        · rw [disjoint_singleton_right]; exact hγc1 v
        · exact disjoint_empty_right _
    · intro u v huv
      dsimp only
      rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
      refine ⟨⟨hc1dis u v huv, ?_⟩, ?_, ?_⟩
      · split_ifs
        · rw [disjoint_singleton_right]; exact hγc1 u
        · exact disjoint_empty_right _
      · split_ifs
        · rw [disjoint_singleton_left]; exact hγc1 v
        · exact disjoint_empty_left _
      · split_ifs with h1 h2
        · exfalso
          have hu : γ ∈ c0 u := by
            rcases h1 with h | h
            · rw [h]; exact hγ
            · simp only [hD, mem_filter, mem_univ, true_and] at h; exact h.2
          have hv : γ ∈ c0 v := by
            rcases h2 with h | h
            · rw [h]; exact hγ
            · simp only [hD, mem_filter, mem_univ, true_and] at h; exact h.2
          exact disjoint_left.1 (hc0dis u v huv) hu hv
        · exact disjoint_empty_right _
        · exact disjoint_empty_left _
        · exact disjoint_empty_left _
end MI3
namespace MI3
open Finset
theorem fib_tt {α : Type*} [Fintype α] [DecidableEq α] (U W : Finset α) :
    Fintype.card {x // (decide (x ∈ U), decide (x ∈ W)) = (true, true)} = (U ∩ W).card := by
  rw [Fintype.card_subtype]; congr 1; ext x; simp [Prod.ext_iff]
theorem fib_tf {α : Type*} [Fintype α] [DecidableEq α] (U W : Finset α) :
    Fintype.card {x // (decide (x ∈ U), decide (x ∈ W)) = (true, false)} =
      U.card - (U ∩ W).card := by
  rw [Fintype.card_subtype]
  have : univ.filter (fun x => (decide (x ∈ U), decide (x ∈ W)) = (true, false)) = U \ W := by
    ext x; simp [Prod.ext_iff]
  rw [this]
  have := card_sdiff_add_card_inter U W
  omega
theorem fib_ft {α : Type*} [Fintype α] [DecidableEq α] (U W : Finset α) :
    Fintype.card {x // (decide (x ∈ U), decide (x ∈ W)) = (false, true)} =
      W.card - (U ∩ W).card := by
  rw [Fintype.card_subtype]
  have : univ.filter (fun x => (decide (x ∈ U), decide (x ∈ W)) = (false, true)) = W \ U := by
    ext x; simp [Prod.ext_iff, and_comm]
  rw [this, inter_comm]
  have := card_sdiff_add_card_inter W U
  omega
theorem fib_ff {α : Type*} [Fintype α] [DecidableEq α] (U W : Finset α) :
    Fintype.card {x // (decide (x ∈ U), decide (x ∈ W)) = (false, false)} =
      Fintype.card α - (U.card + W.card - (U ∩ W).card) := by
  rw [Fintype.card_subtype]
  have : univ.filter (fun x => (decide (x ∈ U), decide (x ∈ W)) = (false, false)) = (U ∪ W)ᶜ := by
    ext x; simp [Prod.ext_iff]
  rw [this, card_compl]
  have := card_union_add_card_inter U W
  congr 1
  omega
theorem venn_fintype {α : Type*} [Fintype α] [DecidableEq α] (U W I J : Finset α)
    (h1 : U.card = I.card) (h2 : W.card = J.card) (h3 : (U ∩ W).card = (I ∩ J).card) :
    ∃ e : α ≃ α, ∀ x, (x ∈ U ↔ e x ∈ I) ∧ (x ∈ W ↔ e x ∈ J) := by
  have hc : ∀ p : Bool × Bool,
      Fintype.card {x // (decide (x ∈ U), decide (x ∈ W)) = p} =
        Fintype.card {x // (decide (x ∈ I), decide (x ∈ J)) = p} := by
    rintro ⟨b1, b2⟩
    cases b1 <;> cases b2
    · rw [fib_ff, fib_ff, h1, h2, h3]
    · rw [fib_ft, fib_ft, h2, h3]
    · rw [fib_tf, fib_tf, h1, h3]
    · rw [fib_tt, fib_tt, h3]
  let e := Equiv.ofFiberEquiv (fun p => Fintype.equivOfCardEq (hc p))
  refine ⟨e, fun x => ?_⟩
  have := Equiv.ofFiberEquiv_map (fun p => Fintype.equivOfCardEq (hc p)) x
  simp only [Prod.ext_iff, decide_eq_decide] at this
  exact ⟨this.1.symm, this.2.symm⟩
theorem card_fin_filter {n : ℕ} (S : Finset ℕ) (hS : S ⊆ range n) :
    (univ.filter (fun x : Fin n => x.val ∈ S)).card = S.card := by
  have : (univ.filter (fun x : Fin n => x.val ∈ S)).image Fin.val = S := by
    ext s
    simp only [mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hs
      exact ⟨⟨s, by simpa using hS hs⟩, hs, rfl⟩
  rw [← card_image_of_injective _ Fin.val_injective, this]
theorem venn_nat (n : ℕ) (U W I J : Finset ℕ) (hU : U ⊆ range n) (hW : W ⊆ range n)
    (hI : I ⊆ range n) (hJ : J ⊆ range n)
    (h1 : U.card = I.card) (h2 : W.card = J.card) (h3 : (U ∩ W).card = (I ∩ J).card) :
    ∃ π : ℕ → ℕ, (∀ x < n, π x < n) ∧ (∀ x < n, ∀ y < n, π x = π y → x = y) ∧
      (∀ x < n, x ∈ U → π x ∈ I) ∧ (∀ x < n, x ∈ W → π x ∈ J) := by
  set U' := univ.filter (fun x : Fin n => x.val ∈ U)
  set W' := univ.filter (fun x : Fin n => x.val ∈ W)
  set I' := univ.filter (fun x : Fin n => x.val ∈ I)
  set J' := univ.filter (fun x : Fin n => x.val ∈ J)
  have hUW : U' ∩ W' = univ.filter (fun x : Fin n => x.val ∈ U ∩ W) := by
    ext x; simp [U', W']
  have hIJ : I' ∩ J' = univ.filter (fun x : Fin n => x.val ∈ I ∩ J) := by
    ext x; simp [I', J']
  obtain ⟨e, he⟩ := venn_fintype U' W' I' J'
    (by rw [card_fin_filter U hU, card_fin_filter I hI, h1])
    (by rw [card_fin_filter W hW, card_fin_filter J hJ, h2])
    (by rw [hUW, hIJ, card_fin_filter _ ((inter_subset_left).trans hU),
      card_fin_filter _ ((inter_subset_left).trans hI), h3])
  refine ⟨fun x => if h : x < n then (e ⟨x, h⟩).val else x, ?_, ?_, ?_, ?_⟩
  · intro x hx; simp [hx]
  · intro x hx y hy hxy
    simp only [hx, hy, dif_pos] at hxy
    have := e.injective (Fin.ext hxy)
    simpa using this
  · intro x hx hxU
    simp only [hx, dif_pos]
    have := ((he ⟨x, hx⟩).1).1 (by simp [U', hxU])
    simpa [I'] using this
  · intro x hx hxW
    simp only [hx, dif_pos]
    have := ((he ⟨x, hx⟩).2).1 (by simp [W', hxW])
    simpa [J'] using this
end MI3
open StrongPerfectGraph.Main Finset
namespace MI3
variable {V : Type*} [Fintype V] [DecidableEq V]
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
theorem ip_adj {G : SimpleGraph V} {p : List V} (hp : IsInducedPath G p) (i j : ℕ)
    (hi : i < p.length) (hj : j < p.length) :
    G.Adj p[i] p[j] ↔ (i + 1 = j ∨ j + 1 = i) := by
  have := hp.2.2 ⟨i, hi⟩ ⟨j, hj⟩
  simpa using this
theorem ip_idx {p : List V} (hnd : p.Nodup) (i : ℕ) (hi : i < p.length) :
    p.idxOf p[i] = i := by
  have h1 : p.idxOf p[i] < p.length := List.idxOf_lt_length_of_mem (List.getElem_mem hi)
  have h2 := List.getElem_idxOf h1
  exact (hnd.getElem_inj_iff).1 h2
structure Side (G : SimpleGraph V) (X : Finset V) (A B : Set V) (p : List V) : Prop where
  path : IsInducedPath G p
  len : 2 ≤ p.length
  pX : ∀ v ∈ p, v ∉ X
  adj : ∀ v ∈ X, ∀ i (hi : i < p.length),
    G.Adj v p[i] ↔ (i = 0 ∧ v ∈ A) ∨ (i = p.length - 1 ∧ v ∈ B)
  AX : A ⊆ ↑X
  BX : B ⊆ ↑X
  AB : Disjoint A B
  col : ColHyp G (↑X ∪ {v | v ∈ p})
def wfun (X : Finset V) (p : List V) (wt : ℕ → ℕ) (v : V) : ℕ :=
  if v ∈ X then 1 else if v ∈ p then wt (p.idxOf v) else 0
theorem pair_indices (KI : Finset ℕ) (len : ℕ) (hlen : 2 ≤ len) (hlt : ∀ i ∈ KI, i < len)
    (hpair : ∀ i ∈ KI, ∀ j ∈ KI, i ≠ j → (i + 1 = j ∨ j + 1 = i)) :
    ∃ j, j + 1 < len ∧ KI ⊆ {j, j + 1} := by
  by_cases hne : KI.Nonempty
  · set m := KI.min' hne
    have hm : m ∈ KI := min'_mem _ _
    have hall : ∀ i ∈ KI, i = m ∨ i = m + 1 := by
      intro i hi
      by_cases him : i = m
      · exact Or.inl him
      · have hle : m ≤ i := min'_le _ _ hi
        rcases hpair i hi m hm him with h | h
        · omega
        · exact Or.inr h.symm
    by_cases hm1 : m + 1 < len
    · refine ⟨m, hm1, ?_⟩
      intro i hi
      rcases hall i hi with h | h <;> simp [h]
    · have hml := hlt m hm
      refine ⟨m - 1, by omega, ?_⟩
      intro i hi
      have := hlt i hi
      rcases hall i hi with h | h
      · simp only [mem_insert, mem_singleton]; right; omega
      · omega
  · rw [not_nonempty_iff_eq_empty] at hne
    exact ⟨0, by omega, by simp [hne]⟩
theorem clique_sum_le {G : SimpleGraph V} {X : Finset V} {A B : Set V} {p : List V}
    (hS : Side G X A B p) (wt : ℕ → ℕ) (ω a b : ℕ)
    (hω : ∀ K : Finset V, ↑K ⊆ (↑X : Set V) → G.IsClique (K : Set V) → K.card ≤ ω)
    (ha : ∀ K : Finset V, ↑K ⊆ A → G.IsClique (K : Set V) → K.card ≤ a)
    (hb : ∀ K : Finset V, ↑K ⊆ B → G.IsClique (K : Set V) → K.card ≤ b)
    (h0 : wt 0 + a ≤ ω) (hL : wt (p.length - 1) + b ≤ ω)
    (hpair : ∀ i, i + 1 < p.length → wt i + wt (i + 1) ≤ ω)
    (K : Finset V) (hK : G.IsClique (K : Set V)) :
    ∑ v ∈ K, wfun X p wt v ≤ ω := by
  have hnd : p.Nodup := hS.path.2.1
  have hlen := hS.len
  set KX := K.filter (· ∈ X) with hKX
  set KP := K.filter (· ∈ p) with hKP
  have hsplit : ∑ v ∈ K, wfun X p wt v = KX.card + ∑ v ∈ KP, wt (p.idxOf v) := by
    rw [← sum_filter_add_sum_filter_not K (· ∈ X)]
    congr 1
    · rw [card_eq_sum_ones]
      apply sum_congr rfl
      intro v hv
      simp only [hKX, mem_filter] at hv
      simp [wfun, hv.2]
    · rw [hKP, sum_filter]
      have : K.filter (fun v => ¬ v ∈ X) = K.filter (fun v => ¬ v ∈ X) := rfl
      rw [sum_filter]
      apply sum_congr rfl
      intro v _
      by_cases hvX : v ∈ X
      · have : v ∉ p := fun h => hS.pX v h hvX
        simp [hvX, this]
      · simp [wfun, hvX]
  rw [hsplit]
  set KI := KP.image (fun v => p.idxOf v) with hKI
  have hinj : Set.InjOn (fun v => p.idxOf v) ↑KP := by
    intro v hv v' hv' h
    simp only [hKP, coe_filter, Set.mem_setOf_eq] at hv hv'
    have e1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hv.2)
    have e2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hv'.2)
    simp only at h
    rw [← e1, ← e2]
    simp only [h]
  have hsumI : ∑ v ∈ KP, wt (p.idxOf v) = ∑ i ∈ KI, wt i := by
    rw [hKI, sum_image (fun x hx y hy h => hinj hx hy h)]
  rw [hsumI]
  have hKIlt : ∀ i ∈ KI, i < p.length := by
    intro i hi
    simp only [hKI, mem_image, hKP, mem_filter] at hi
    obtain ⟨v, ⟨_, hv⟩, rfl⟩ := hi
    exact List.idxOf_lt_length_of_mem hv
  have hKImem : ∀ i (hi : i ∈ KI), p[i]'(hKIlt i hi) ∈ K := by
    intro i hi
    simp only [hKI, mem_image, hKP, mem_filter] at hi
    obtain ⟨v, ⟨hvK, hv⟩, rfl⟩ := hi
    simpa [List.getElem_idxOf] using hvK
  have hKIpair : ∀ i ∈ KI, ∀ j ∈ KI, i ≠ j → (i + 1 = j ∨ j + 1 = i) := by
    intro i hi j hj hij
    have hne : p[i]'(hKIlt i hi) ≠ p[j]'(hKIlt j hj) := by
      intro h; exact hij ((hnd.getElem_inj_iff).1 h)
    have := hK (hKImem i hi) (hKImem j hj) hne
    exact (ip_adj hS.path i j _ _).1 this
  obtain ⟨j, hj, hsub⟩ := pair_indices KI p.length hlen hKIlt hKIpair
  have hbound2 : ∑ i ∈ KI, wt i ≤ wt j + wt (j + 1) := by
    calc ∑ i ∈ KI, wt i ≤ ∑ i ∈ ({j, j + 1} : Finset ℕ), wt i :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
      _ = wt j + wt (j + 1) := by rw [sum_pair (by omega)]
  by_cases hKXe : KX = ∅
  · rw [hKXe, card_empty, zero_add]
    exact hbound2.trans (hpair j hj)
  · obtain ⟨u, hu⟩ := nonempty_iff_ne_empty.2 hKXe
    have hKXcl : G.IsClique (KX : Set V) := hK.subset (by rw [hKX, coe_filter]; intro x hx; exact hx.1)
    have hKXsub : ∀ u' ∈ KX, u' ∈ K ∧ u' ∈ X := by
      intro u' hu'; simpa [hKX] using hu'
    have hadjI : ∀ u' ∈ KX, ∀ i (hi : i ∈ KI),
        (i = 0 ∧ u' ∈ A) ∨ (i = p.length - 1 ∧ u' ∈ B) := by
      intro u' hu' i hi
      obtain ⟨hu'K, hu'X⟩ := hKXsub u' hu'
      have hne : u' ≠ p[i]'(hKIlt i hi) := by
        intro h
        exact hS.pX _ (List.getElem_mem _) (h ▸ hu'X)
      exact (hS.adj u' hu'X i (hKIlt i hi)).1 (hK hu'K (hKImem i hi) hne)
    have hL1 : p.length - 1 ≠ 0 := by omega
    by_cases h0I : 0 ∈ KI
    · have hKXA : ∀ u' ∈ KX, u' ∈ A := by
        intro u' hu'
        rcases hadjI u' hu' 0 h0I with h | h
        · exact h.2
        · omega
      by_cases hLI : p.length - 1 ∈ KI
      · exfalso
        have huA := hKXA u hu
        have huB : u ∈ B := by
          rcases hadjI u hu _ hLI with h | h
          · omega
          · exact h.2
        exact Set.disjoint_left.1 hS.AB huA huB
      · have hKI0 : KI ⊆ {0} := by
          intro i hi
          rcases hadjI u hu i hi with h | h
          · simp [h.1]
          · exact absurd (h.1 ▸ hi) hLI
        have : ∑ i ∈ KI, wt i ≤ wt 0 := by
          calc ∑ i ∈ KI, wt i ≤ ∑ i ∈ ({0} : Finset ℕ), wt i :=
                sum_le_sum_of_subset_of_nonneg hKI0 (fun _ _ _ => Nat.zero_le _)
            _ = wt 0 := by simp
        have hca := ha KX (fun x hx => hKXA x hx) hKXcl
        omega
    · by_cases hLI : p.length - 1 ∈ KI
      · have hKXB : ∀ u' ∈ KX, u' ∈ B := by
          intro u' hu'
          rcases hadjI u' hu' _ hLI with h | h
          · omega
          · exact h.2
        have hKIL : KI ⊆ {p.length - 1} := by
          intro i hi
          rcases hadjI u hu i hi with h | h
          · exact absurd (h.1 ▸ hi) h0I
          · simp [h.1]
        have : ∑ i ∈ KI, wt i ≤ wt (p.length - 1) := by
          calc ∑ i ∈ KI, wt i ≤ ∑ i ∈ ({p.length - 1} : Finset ℕ), wt i :=
                sum_le_sum_of_subset_of_nonneg hKIL (fun _ _ _ => Nat.zero_le _)
            _ = wt (p.length - 1) := by simp
        have hcb := hb KX (fun x hx => hKXB x hx) hKXcl
        omega
      · have hKIe : KI = ∅ := by
          apply eq_empty_of_forall_notMem
          intro i hi
          rcases hadjI u hu i hi with h | h
          · exact h0I (h.1 ▸ hi)
          · exact hLI (h.1 ▸ hi)
        rw [hKIe, sum_empty, add_zero]
        exact hω KX (fun x hx => (hKXsub x hx).2) hKXcl
theorem compl_of_tight {n : ℕ} {C D : Finset ℕ} (hC : C ⊆ range n) (hD : D ⊆ range n)
    (hdis : Disjoint C D) (hcard : C.card + D.card = n) : D = range n \ C := by
  apply eq_of_subset_of_card_le
  · intro x hx
    rw [mem_sdiff]
    exact ⟨hD hx, fun h => disjoint_left.1 hdis h hx⟩
  · rw [card_sdiff_of_subset hC, card_range]; omega
theorem single_of_card_one {C : Finset ℕ} (h : C.card = 1) :
    (if hc : C.Nonempty then C.min' hc else 0) ∈ C := by
  have hc : C.Nonempty := card_pos.1 (by omega)
  rw [dif_pos hc]; exact min'_mem _ _
theorem gadget {G : SimpleGraph V} {X : Finset V} {A B : Set V} {p : List V}
    (hS : Side G X A B p) (ω a b : ℕ)
    (hω : ∀ K : Finset V, ↑K ⊆ (↑X : Set V) → G.IsClique (K : Set V) → K.card ≤ ω)
    (ha : ∀ K : Finset V, ↑K ⊆ A → G.IsClique (K : Set V) → K.card ≤ a)
    (hb : ∀ K : Finset V, ↑K ⊆ B → G.IsClique (K : Set V) → K.card ≤ b)
    (α wL : ℕ) (hαω : α ≤ ω) (hα : α + a ≤ ω) (hwL : wL + b ≤ ω)
    (hodd : Odd (p.length - 1) → α + wL ≤ ω) (heven : Even (p.length - 1) → wL ≤ α) :
    ∃ f : V → ℕ, (∀ v ∈ X, f v < ω) ∧ (∀ u ∈ X, ∀ v ∈ X, G.Adj u v → f u ≠ f v) ∧
      ∃ C0 CL : Finset ℕ, C0 ⊆ range ω ∧ CL ⊆ range ω ∧ C0.card = α ∧ CL.card = wL ∧
        (∀ v ∈ A, f v ∉ C0) ∧ (∀ v ∈ B, f v ∉ CL) ∧
        (Odd (p.length - 1) → Disjoint C0 CL) ∧ (Even (p.length - 1) → CL ⊆ C0) := by
  have hnd : p.Nodup := hS.path.2.1
  have hlen := hS.len
  set L := p.length - 1 with hLdef
  set wt : ℕ → ℕ := fun i => if i = L then wL else if Even i then α else ω - α with hwt
  have hwt0 : wt 0 = α := by simp [hwt]; omega
  have hwtL : wt L = wL := by simp [hwt]
  have hwtE : ∀ i, i < L → Even i → wt i = α := by
    intro i hi he; simp [hwt, he]; omega
  have hwtO : ∀ i, i < L → ¬ Even i → wt i = ω - α := by
    intro i hi he; simp [hwt, he]; omega
  have hpair : ∀ i, i + 1 < p.length → wt i + wt (i + 1) ≤ ω := by
    intro i hi
    by_cases hiL : i + 1 = L
    · rw [hiL, hwtL]
      by_cases he : Even i
      · rw [hwtE i (by omega) he]
        apply hodd
        rw [← hiL]; exact he.add_one
      · rw [hwtO i (by omega) he]
        have : Even L := by
          rw [← hiL]; exact (Nat.not_even_iff_odd.1 he).add_one
        have := heven this
        omega
    · have hi1 : i + 1 < L := by omega
      by_cases he : Even i
      · rw [hwtE i (by omega) he, hwtO (i + 1) hi1 (by simpa [Nat.even_add_one] using he)]
        omega
      · rw [hwtO i (by omega) he, hwtE (i + 1) hi1 (by simpa [Nat.even_add_one] using he)]
        omega
  set w := wfun X p wt with hw
  have hcl : ∀ K : Finset V, G.IsClique (K : Set V) → ∑ v ∈ K, w v ≤ (range ω).card := by
    intro K hK
    rw [card_range]
    exact clique_sum_le hS wt ω a b hω ha hb (by rw [hwt0]; omega) (by rw [hwtL]; omega)
      hpair K hK
  obtain ⟨c, hcS, hccard, hcdis⟩ := lemmaW G _ hS.col _ w rfl (by
    intro v hv
    simp only [Set.mem_union, Finset.mem_coe, Set.mem_setOf_eq, not_or] at hv
    simp [hw, wfun, hv.1, hv.2]) (range ω) hcl
  have hwX : ∀ v ∈ X, w v = 1 := by intro v hv; simp [hw, wfun, hv]
  have hwP : ∀ i (hi : i < p.length), w (p[i]) = wt i := by
    intro i hi
    have h1 : p[i] ∉ X := hS.pX _ (List.getElem_mem hi)
    simp [hw, wfun, h1, ip_idx hnd i hi]
  set f : V → ℕ := fun v => if hc : (c v).Nonempty then (c v).min' hc else 0 with hf
  have hfX : ∀ v ∈ X, f v ∈ c v := by
    intro v hv
    exact single_of_card_one (by rw [hccard v, hwX v hv])
  refine ⟨f, fun v hv => by simpa using hcS v (hfX v hv), ?_, ?_⟩
  · intro u hu v hv huv h
    exact disjoint_left.1 (hcdis u v huv) (hfX u hu) (h ▸ hfX v hv)
  have h0lt : 0 < p.length := by omega
  have hLlt : L < p.length := by omega
  set C0 := c (p[0]) with hC0
  have halt : ∀ i (hi : i < L), c (p[i]'(by omega)) = if Even i then C0 else range ω \ C0 := by
    intro i
    induction i with
    | zero => intro _; simp [hC0]
    | succ k ih =>
      intro hk
      have hk' := ih (by omega)
      have hadj : G.Adj (p[k]'(by omega)) (p[k + 1]'(by omega)) :=
        (ip_adj hS.path k (k + 1) _ _).2 (Or.inl rfl)
      have htight : (c (p[k]'(by omega))).card + (c (p[k + 1]'(by omega))).card = ω := by
        rw [hccard, hccard, hwP, hwP]
        by_cases he : Even k
        · rw [hwtE k (by omega) he, hwtO (k + 1) hk (by simpa [Nat.even_add_one] using he)]
          omega
        · rw [hwtO k (by omega) he, hwtE (k + 1) hk (by simpa [Nat.even_add_one] using he)]
          omega
      have hc := compl_of_tight (hcS _) (hcS _) (hcdis _ _ hadj) htight
      rw [hc, hk']
      by_cases he : Even k
      · have : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using he
        simp [he, this]
      · have : Even (k + 1) := by simpa [Nat.even_add_one] using he
        simp only [he, this, if_true, if_false]
        rw [Finset.sdiff_sdiff_eq_self (hcS _)]
  refine ⟨C0, c (p[L]), hcS _, hcS _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hC0, hccard, hwP, hwt0]
  · rw [hccard, hwP, hwtL]
  · intro v hv hvC
    have hvX := hS.AX hv
    have hadj : G.Adj v (p[0]) := (hS.adj v hvX 0 h0lt).2 (Or.inl ⟨rfl, hv⟩)
    exact disjoint_left.1 (hcdis _ _ hadj) (hfX v hvX) hvC
  · intro v hv hvC
    have hvX := hS.BX hv
    have hadj : G.Adj v (p[L]) := (hS.adj v hvX L hLlt).2 (Or.inr ⟨rfl, hv⟩)
    exact disjoint_left.1 (hcdis _ _ hadj) (hfX v hvX) hvC
  · intro hodd'
    have hL1 : L - 1 < L := by omega
    have hev : Even (L - 1) := by
      obtain ⟨k, hk⟩ := hodd'; exact ⟨k, by omega⟩
    have h1 := halt (L - 1) hL1
    rw [if_pos hev] at h1
    have hadj : G.Adj (p[L - 1]'(by omega)) (p[L]) :=
      (ip_adj hS.path (L - 1) L _ _).2 (Or.inl (by omega))
    have := hcdis _ _ hadj
    rw [h1] at this
    exact this
  · intro hev'
    have hL1 : L - 1 < L := by omega
    have hod : ¬ Even (L - 1) := by
      obtain ⟨k, hk⟩ := hev'
      rw [Nat.not_even_iff_odd]; exact ⟨k - 1, by omega⟩
    have h1 := halt (L - 1) hL1
    rw [if_neg hod] at h1
    have hadj : G.Adj (p[L - 1]'(by omega)) (p[L]) :=
      (ip_adj hS.path (L - 1) L _ _).2 (Or.inl (by omega))
    have hd := hcdis _ _ hadj
    rw [h1] at hd
    intro x hx
    by_contra hx0
    have : x ∈ range ω \ C0 := mem_sdiff.2 ⟨hcS _ hx, hx0⟩
    exact disjoint_left.1 hd this hx
end MI3
open StrongPerfectGraph.Main Finset
namespace MI3
variable {V : Type*} [Fintype V] [DecidableEq V]
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
theorem ip_reverse {G : SimpleGraph V} {p : List V} (hp : IsInducedPath G p) :
    IsInducedPath G p.reverse := by
  refine ⟨by simpa using hp.1, List.nodup_reverse.2 hp.2.1, ?_⟩
  intro i j
  have hi : i.val < p.length := by simpa using i.2
  have hj : j.val < p.length := by simpa using j.2
  simp only [List.get_eq_getElem, List.getElem_reverse]
  rw [ip_adj hp _ _ (by omega) (by omega)]
  omega
theorem side_reverse {G : SimpleGraph V} {X : Finset V} {A B : Set V} {p : List V}
    (hS : Side G X A B p) : Side G X B A p.reverse := by
  refine ⟨ip_reverse hS.path, by simpa using hS.len, fun v hv => hS.pX v (List.mem_reverse.1 hv),
    ?_, hS.BX, hS.AX, hS.AB.symm, ?_⟩
  · intro v hv i hi
    have hi' : i < p.length := by simpa using hi
    simp only [List.getElem_reverse, List.length_reverse]
    rw [hS.adj v hv _ (by omega)]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · right; exact ⟨by omega, h2⟩
      · left; exact ⟨by omega, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · right; exact ⟨by omega, h2⟩
      · left; exact ⟨by omega, h2⟩
  · have : {v | v ∈ p.reverse} = {v | v ∈ p} := by ext v; simp
    rw [this]; exact hS.col
theorem perm_col {G : SimpleGraph V} {X : Finset V} {ω : ℕ} {f : V → ℕ}
    (hf : ∀ v ∈ X, f v < ω) (hfp : ∀ u ∈ X, ∀ v ∈ X, G.Adj u v → f u ≠ f v)
    (π : ℕ → ℕ) (hπ1 : ∀ x < ω, π x < ω) (hπ2 : ∀ x < ω, ∀ y < ω, π x = π y → x = y) :
    (∀ v ∈ X, π (f v) < ω) ∧ (∀ u ∈ X, ∀ v ∈ X, G.Adj u v → π (f u) ≠ π (f v)) :=
  ⟨fun v hv => hπ1 _ (hf v hv), fun u hu v hv huv h =>
    hfp u hu v hv huv (hπ2 _ (hf u hu) _ (hf v hv) h)⟩
theorem relabel {G : SimpleGraph V} {X : Finset V} {A B : Set V} {ω : ℕ} {f : V → ℕ}
    (hAX : A ⊆ ↑X) (hBX : B ⊆ ↑X)
    (hf : ∀ v ∈ X, f v < ω) (hfp : ∀ u ∈ X, ∀ v ∈ X, G.Adj u v → f u ≠ f v)
    (U W I J : Finset ℕ) (hU : U ⊆ range ω) (hW : W ⊆ range ω) (hI : I ⊆ range ω)
    (hJ : J ⊆ range ω) (h1 : U.card = I.card) (h2 : W.card = J.card)
    (h3 : (U ∩ W).card = (I ∩ J).card) (hfA : ∀ v ∈ A, f v ∈ U) (hfB : ∀ v ∈ B, f v ∈ W) :
    ∃ g : V → ℕ, (∀ v ∈ X, g v < ω) ∧ (∀ u ∈ X, ∀ v ∈ X, G.Adj u v → g u ≠ g v) ∧
      (∀ v ∈ A, g v ∈ I) ∧ (∀ v ∈ B, g v ∈ J) := by
  obtain ⟨π, hπ1, hπ2, hπU, hπW⟩ := venn_nat ω U W I J hU hW hI hJ h1 h2 h3
  obtain ⟨g1, g2⟩ := perm_col hf hfp π hπ1 hπ2
  exact ⟨fun v => π (f v), g1, g2, fun v hv => hπU _ (hf v (hAX hv)) (hfA v hv),
    fun v hv => hπW _ (hf v (hBX hv)) (hfB v hv)⟩
theorem card_compl_range {ω : ℕ} {C : Finset ℕ} (hC : C ⊆ range ω) :
    (range ω \ C).card = ω - C.card := by
  rw [card_sdiff_of_subset hC, card_range]
theorem side_odd {G : SimpleGraph V} {X : Finset V} {A B : Set V} {p : List V}
    (hS : Side G X A B p) (ω a b : ℕ)
    (hω : ∀ K : Finset V, ↑K ⊆ (↑X : Set V) → G.IsClique (K : Set V) → K.card ≤ ω)
    (ha : ∀ K : Finset V, ↑K ⊆ A → G.IsClique (K : Set V) → K.card ≤ a)
    (hb : ∀ K : Finset V, ↑K ⊆ B → G.IsClique (K : Set V) → K.card ≤ b)
    (haω : a ≤ ω) (hbω : b ≤ ω) (hodd : Odd (p.length - 1)) :
    ∃ g : V → ℕ, (∀ v ∈ X, g v < ω) ∧ (∀ u ∈ X, ∀ v ∈ X, G.Adj u v → g u ≠ g v) ∧
      (∀ v ∈ A, g v < a) ∧ (∀ v ∈ B, ω - b ≤ g v) := by
  have hnotev : ¬ Even (p.length - 1) := Nat.not_even_iff_odd.2 hodd
  have hIJ : ∀ g : V → ℕ, (∀ v ∈ A, g v ∈ range a) → (∀ v ∈ B, g v ∈ Ico (ω - b) ω) →
      (∀ v ∈ A, g v < a) ∧ (∀ v ∈ B, ω - b ≤ g v) := by
    intro g hA hB
    exact ⟨fun v hv => by simpa using hA v hv, fun v hv => (mem_Ico.1 (hB v hv)).1⟩
  have hIr : range a ⊆ range ω := range_subset_range.2 haω
  have hJr : Ico (ω - b) ω ⊆ range ω := by intro x hx; simp at hx ⊢; omega
  have hJc : (Ico (ω - b) ω).card = b := by rw [Nat.card_Ico]; omega
  by_cases hab : ω ≤ a + b
  · obtain ⟨f, hf, hfp, C0, CL, hC0, hCL, hC0c, hCLc, hfA, hfB, hdis, -⟩ :=
      gadget hS ω a b hω ha hb (ω - a) (ω - b) (by omega) (by omega) (by omega)
        (fun _ => by omega) (fun h => absurd h hnotev)
    have hdis := hdis hodd
    have hUW : (range ω \ C0) ∩ (range ω \ CL) = range ω \ (C0 ∪ CL) := by
      ext x; simp; tauto
    have hIJc : range a ∩ Ico (ω - b) ω = Ico (ω - b) a := by
      ext x; simp; omega
    obtain ⟨g, hg, hgp, hgA, hgB⟩ := relabel hS.AX hS.BX hf hfp (range ω \ C0) (range ω \ CL)
      (range a) (Ico (ω - b) ω) sdiff_subset sdiff_subset hIr hJr
      (by rw [card_compl_range hC0, card_range]; omega)
      (by rw [card_compl_range hCL, hJc]; omega)
      (by
        rw [hUW, hIJc, card_compl_range (union_subset hC0 hCL), card_union_of_disjoint hdis,
          Nat.card_Ico]
        omega)
      (fun v hv => mem_sdiff.2 ⟨by simpa using hf v (hS.AX hv), hfA v hv⟩)
      (fun v hv => mem_sdiff.2 ⟨by simpa using hf v (hS.BX hv), hfB v hv⟩)
    exact ⟨g, hg, hgp, hIJ g hgA hgB⟩
  · push Not at hab
    obtain ⟨f, hf, hfp, C0, CL, hC0, hCL, hC0c, hCLc, hfA, hfB, hdis, -⟩ :=
      gadget hS ω a b hω ha hb (ω - a) a (by omega) (by omega) (by omega)
        (fun _ => by omega) (fun h => absurd h hnotev)
    have hdis := hdis hodd
    have hCLeq : CL = range ω \ C0 := compl_of_tight hC0 hCL hdis (by omega)
    have hlen := hS.len
    set L := p.length - 1 with hL
    have hLlt : L < p.length := by omega
    set xL := p[L] with hxL
    have hxLX : xL ∉ X := hS.pX _ (List.getElem_mem _)
    set Z := X.filter (fun v => f v ∈ C0) with hZ
    have hxLZ : xL ∉ Z := fun h => hxLX (mem_filter.1 h).1
    have hcolZ : ColHyp G (↑Z ∪ {xL}) := colHyp_mono hS.col (by
      intro v hv
      rcases hv with hv | hv
      · left; exact (mem_filter.1 hv).1
      · right; rw [Set.mem_singleton_iff] at hv; rw [hv]; exact List.getElem_mem _)
    set w' : V → ℕ := fun v => if v ∈ Z then 1 else if v = xL then ω - a - b else 0 with hw'
    have hcl : ∀ K : Finset V, G.IsClique (K : Set V) → ∑ v ∈ K, w' v ≤ C0.card := by
      intro K hK
      rw [hC0c]
      have hsplit : ∑ v ∈ K, w' v = (K.filter (· ∈ Z)).card +
          (if xL ∈ K then ω - a - b else 0) := by
        rw [← sum_filter_add_sum_filter_not K (· ∈ Z)]
        congr 1
        · rw [card_eq_sum_ones]
          apply sum_congr rfl
          intro v hv
          simp only [mem_filter] at hv
          simp [hw', hv.2]
        · rw [sum_filter]
          split_ifs with hxK
          · rw [← sum_erase_add _ _ hxK]
            simp only [hxLZ, not_false_eq_true, if_true, hw', if_false]
            have : ∑ x ∈ K.erase xL, (if ¬ x ∈ Z then
                (if x ∈ Z then 1 else if x = xL then ω - a - b else 0) else 0) = 0 := by
              apply sum_eq_zero
              intro x hx
              have := ne_of_mem_erase hx
              split_ifs <;> simp_all
            rw [this, zero_add]
          · apply sum_eq_zero
            intro x hx
            have : x ≠ xL := fun h => hxK (h ▸ hx)
            simp [hw', this]
      rw [hsplit]
      split_ifs with hxK
      · have hsubB : ∀ u ∈ K.filter (· ∈ Z), u ∈ B := by
          intro u hu
          simp only [mem_filter] at hu
          have huX := (mem_filter.1 hu.2).1
          have hne : u ≠ xL := fun h => hxLX (h ▸ huX)
          rcases (hS.adj u huX L hLlt).1 (hK hu.1 hxK hne) with h | h
          · omega
          · exact h.2
        have := hb _ (fun u hu => hsubB u hu) (hK.subset (by intro x hx; simp at hx; exact hx.1))
        omega
      · rw [add_zero, ← hC0c]
        apply card_le_card_of_injOn f
        · intro v hv
          simp only [coe_filter, Set.mem_setOf_eq, hZ, mem_filter] at hv
          exact hv.2.2
        · intro u hu v hv huv
          simp only [coe_filter, Set.mem_setOf_eq, hZ, mem_filter] at hu hv
          by_contra hne
          exact hfp u hu.2.1 v hv.2.1 (hK hu.1 hv.1 hne) huv
    obtain ⟨c, hcS, hccard, hcdis⟩ := lemmaW G _ hcolZ _ w' rfl (by
      intro v hv
      simp only [Set.mem_union, Finset.mem_coe, Set.mem_singleton_iff, not_or] at hv
      simp [hw', hv.1, hv.2]) C0 hcl
    have hcZ : ∀ v ∈ Z, (if hc : (c v).Nonempty then (c v).min' hc else 0) ∈ c v := by
      intro v hv
      exact single_of_card_one (by rw [hccard v]; simp [hw', hv])
    set f2 : V → ℕ := fun v => if v ∈ Z then
      (if hc : (c v).Nonempty then (c v).min' hc else 0) else f v with hf2
    have hf2Z : ∀ v ∈ Z, f2 v ∈ c v := fun v hv => by simp only [hf2, hv, if_true]; exact hcZ v hv
    have hf2nZ : ∀ v, v ∉ Z → f2 v = f v := fun v hv => by simp [hf2, hv]
    have hf2lt : ∀ v ∈ X, f2 v < ω := by
      intro v hv
      by_cases hvZ : v ∈ Z
      · have := hC0 (hcS v (hf2Z v hvZ)); simpa using this
      · rw [hf2nZ v hvZ]; exact hf v hv
    have hf2p : ∀ u ∈ X, ∀ v ∈ X, G.Adj u v → f2 u ≠ f2 v := by
      intro u hu v hv huv h
      by_cases huZ : u ∈ Z <;> by_cases hvZ : v ∈ Z
      · exact disjoint_left.1 (hcdis u v huv) (hf2Z u huZ) (h ▸ hf2Z v hvZ)
      · have h1 := hcS u (hf2Z u huZ)
        rw [h, hf2nZ v hvZ] at h1
        exact hvZ (mem_filter.2 ⟨hv, h1⟩)
      · have h1 := hcS v (hf2Z v hvZ)
        rw [← h, hf2nZ u huZ] at h1
        exact huZ (mem_filter.2 ⟨hu, h1⟩)
      · rw [hf2nZ u huZ, hf2nZ v hvZ] at h
        exact hfp u hu v hv huv h
    have hcxL : c xL ⊆ C0 := hcS xL
    have hcxLc : (c xL).card = ω - a - b := by rw [hccard]; simp [hw', hxLZ]
    obtain ⟨g, hg, hgp, hgA, hgB⟩ := relabel hS.AX hS.BX hf2lt hf2p (range ω \ C0)
      (C0 \ c xL) (range a) (Ico (ω - b) ω) sdiff_subset (sdiff_subset.trans hC0) hIr hJr
      (by rw [card_compl_range hC0, card_range]; omega)
      (by rw [card_sdiff_of_subset hcxL, hJc]; omega)
      (by
        have e1 : (range ω \ C0) ∩ (C0 \ c xL) = ∅ := by
          ext x; simp; tauto
        have e2 : range a ∩ Ico (ω - b) ω = ∅ := by
          ext x; simp; omega
        rw [e1, e2])
      (by
        intro v hv
        have hvX := hS.AX hv
        have hvZ : v ∉ Z := fun h => hfA v hv (mem_filter.1 h).2
        rw [hf2nZ v hvZ]
        exact mem_sdiff.2 ⟨by simpa using hf v hvX, hfA v hv⟩)
      (by
        intro v hv
        have hvX := hS.BX hv
        have hvC0 : f v ∈ C0 := by
          by_contra h
          apply hfB v hv
          rw [hCLeq]
          exact mem_sdiff.2 ⟨by simpa using hf v hvX, h⟩
        have hvZ : v ∈ Z := mem_filter.2 ⟨hvX, hvC0⟩
        have hadj : G.Adj v xL := (hS.adj v hvX L hLlt).2 (Or.inr ⟨rfl, hv⟩)
        exact mem_sdiff.2 ⟨hcS v (hf2Z v hvZ),
          fun h => disjoint_left.1 (hcdis v xL hadj) (hf2Z v hvZ) h⟩)
    exact ⟨g, hg, hgp, hIJ g hgA hgB⟩
theorem side_even_le {G : SimpleGraph V} {X : Finset V} {A B : Set V} {p : List V}
    (hS : Side G X A B p) (ω a b : ℕ)
    (hω : ∀ K : Finset V, ↑K ⊆ (↑X : Set V) → G.IsClique (K : Set V) → K.card ≤ ω)
    (ha : ∀ K : Finset V, ↑K ⊆ A → G.IsClique (K : Set V) → K.card ≤ a)
    (hb : ∀ K : Finset V, ↑K ⊆ B → G.IsClique (K : Set V) → K.card ≤ b)
    (haω : a ≤ ω) (hbω : b ≤ ω) (hev : Even (p.length - 1)) (hab : a ≤ b) :
    ∃ g : V → ℕ, (∀ v ∈ X, g v < ω) ∧ (∀ u ∈ X, ∀ v ∈ X, G.Adj u v → g u ≠ g v) ∧
      (∀ v ∈ A, g v < a) ∧ (∀ v ∈ B, g v < b) := by
  have hnotodd : ¬ Odd (p.length - 1) := Nat.not_odd_iff_even.2 hev
  obtain ⟨f, hf, hfp, C0, CL, hC0, hCL, hC0c, hCLc, hfA, hfB, -, hsub⟩ :=
    gadget hS ω a b hω ha hb (ω - a) (ω - b) (by omega) (by omega) (by omega)
      (fun h => absurd h hnotodd) (fun _ => by omega)
  have hsub := hsub hev
  have hUW : (range ω \ C0) ∩ (range ω \ CL) = range ω \ C0 := by
    ext x; simp only [mem_inter, mem_sdiff]
    constructor
    · rintro ⟨h, -⟩; exact h
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2⟩, h1, fun h => h2 (hsub h)⟩
  have hIJ : range a ∩ range b = range a := by
    ext x; simp; omega
  obtain ⟨g, hg, hgp, hgA, hgB⟩ := relabel hS.AX hS.BX hf hfp (range ω \ C0) (range ω \ CL)
    (range a) (range b) sdiff_subset sdiff_subset (range_subset_range.2 haω)
    (range_subset_range.2 hbω)
    (by rw [card_compl_range hC0, card_range]; omega)
    (by rw [card_compl_range hCL, card_range]; omega)
    (by rw [hUW, hIJ, card_compl_range hC0, card_range]; omega)
    (fun v hv => mem_sdiff.2 ⟨by simpa using hf v (hS.AX hv), hfA v hv⟩)
    (fun v hv => mem_sdiff.2 ⟨by simpa using hf v (hS.BX hv), hfB v hv⟩)
  exact ⟨g, hg, hgp, fun v hv => by simpa using hgA v hv, fun v hv => by simpa using hgB v hv⟩
theorem side_even {G : SimpleGraph V} {X : Finset V} {A B : Set V} {p : List V}
    (hS : Side G X A B p) (ω a b : ℕ)
    (hω : ∀ K : Finset V, ↑K ⊆ (↑X : Set V) → G.IsClique (K : Set V) → K.card ≤ ω)
    (ha : ∀ K : Finset V, ↑K ⊆ A → G.IsClique (K : Set V) → K.card ≤ a)
    (hb : ∀ K : Finset V, ↑K ⊆ B → G.IsClique (K : Set V) → K.card ≤ b)
    (haω : a ≤ ω) (hbω : b ≤ ω) (hev : Even (p.length - 1)) :
    ∃ g : V → ℕ, (∀ v ∈ X, g v < ω) ∧ (∀ u ∈ X, ∀ v ∈ X, G.Adj u v → g u ≠ g v) ∧
      (∀ v ∈ A, g v < a) ∧ (∀ v ∈ B, g v < b) := by
  by_cases hab : a ≤ b
  · exact side_even_le hS ω a b hω ha hb haω hbω hev hab
  · have hS' := side_reverse hS
    obtain ⟨g, hg, hgp, hgB, hgA⟩ := side_even_le hS' ω b a hω hb ha hbω haω
      (by simpa using hev) (by omega)
    exact ⟨g, hg, hgp, hgA, hgB⟩
end MI3
open StrongPerfectGraph.Main Finset
namespace MI3
variable {V : Type*} [Fintype V] [DecidableEq V]
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
def Good (G : SimpleGraph V) (X A B : Set V) (l : List V) : Prop :=
  ∃ h : 0 < l.length, (∀ i (hi : i + 1 < l.length), G.Adj l[i] l[i + 1]) ∧
    (∀ v ∈ l, v ∈ X) ∧ l[0] ∈ A ∧ l[l.length - 1] ∈ B
theorem walk_list (G : SimpleGraph V) (X : Set V) (x y : X) (w : (G.induce X).Walk x y) :
    ∃ l : List V, ∃ h : 0 < l.length, (∀ i (hi : i + 1 < l.length), G.Adj l[i] l[i + 1]) ∧
      (∀ v ∈ l, v ∈ X) ∧ l[0] = x.val ∧ l[l.length - 1] = y.val := by
  induction w with
  | @nil u => exact ⟨[u.val], by simp, by simp, by simp, by simp, by simp⟩
  | @cons x z y h w' ih =>
    obtain ⟨l, hl, hc, hX, h0, hL⟩ := ih
    obtain ⟨n, hn⟩ : ∃ n, l.length = n + 1 := ⟨l.length - 1, by omega⟩
    refine ⟨x.val :: l, by simp, ?_, ?_, by simp, ?_⟩
    · intro i hi
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        rw [h0]
        simpa using h
      | succ k =>
        simp only [List.getElem_cons_succ]
        exact hc k (by simp at hi; omega)
    · intro v hv
      simp only [List.mem_cons] at hv
      rcases hv with rfl | hv
      · exact x.2
      · exact hX v hv
    · have : (x.val :: l).length - 1 = n + 1 := by simp [hn]
      simp only [this, List.getElem_cons_succ]
      have e : n = l.length - 1 := by omega
      simp only [e]
      exact hL
theorem reach_in_C (G : SimpleGraph V) (X C : Set V) (a : V) (haC : a ∈ C) (haX : a ∈ X)
    (hC : ∀ v, v ∈ C ↔ ∃ h : v ∈ X, (G.induce X).Reachable ⟨a, haX⟩ ⟨v, h⟩)
    (x y : X) (w : (G.induce X).Walk x y) :
    ∀ (hy : y.val ∈ C), (G.induce C).Reachable ⟨y.val, hy⟩ ⟨a, haC⟩ →
      ∃ hx : x.val ∈ C, (G.induce C).Reachable ⟨x.val, hx⟩ ⟨a, haC⟩ := by
  induction w with
  | nil => intro hy hyR; exact ⟨hy, hyR⟩
  | @cons x z y h w' ih =>
    intro hy hyR
    obtain ⟨hz, hzR⟩ := ih hy hyR
    have hx : x.val ∈ C := by
      rw [hC]
      obtain ⟨hzX, hzr⟩ := (hC z.val).1 hz
      refine ⟨x.2, ?_⟩
      exact hzr.trans (SimpleGraph.Adj.reachable h.symm)
    refine ⟨hx, ?_⟩
    have hadj : (G.induce C).Adj ⟨x.val, hx⟩ ⟨z.val, hz⟩ := by
      simpa using h
    exact (SimpleGraph.Adj.reachable hadj).trans hzR
theorem exists_good (G : SimpleGraph V) (X A B : Set V) (hA : A.Nonempty) (hAX : A ⊆ X)
    (hcomp : ∀ C : Set V, IsComponentOf G X C → (C ∩ A).Nonempty ∧ (C ∩ B).Nonempty) :
    ∃ l, Good G X A B l := by
  obtain ⟨a, ha⟩ := hA
  have haX := hAX ha
  set C : Set V := {v | ∃ h : v ∈ X, (G.induce X).Reachable ⟨a, haX⟩ ⟨v, h⟩} with hCdef
  have hCiff : ∀ v, v ∈ C ↔ ∃ h : v ∈ X, (G.induce X).Reachable ⟨a, haX⟩ ⟨v, h⟩ :=
    fun v => Iff.rfl
  have haC : a ∈ C := ⟨haX, SimpleGraph.Reachable.refl _⟩
  have hreachC : ∀ u (hu : u ∈ C), (G.induce C).Reachable ⟨u, hu⟩ ⟨a, haC⟩ := by
    intro u hu
    obtain ⟨huX, hr⟩ := hu
    obtain ⟨w⟩ := hr
    obtain ⟨hx, hxr⟩ := reach_in_C G X C a haC haX hCiff ⟨u, huX⟩ ⟨a, haX⟩ w.reverse haC
      (SimpleGraph.Reachable.refl _)
    exact hxr
  have hcompC : IsComponentOf G X C := by
    refine ⟨⟨a, haC⟩, fun v hv => hv.1, ?_, ?_⟩
    · intro u hu v hv
      exact (hreachC u hu).trans (hreachC v hv).symm
    · intro D hCD hDX hD d hd
      have had : (G.induce D).Reachable ⟨a, hCD haC⟩ ⟨d, hd⟩ := hD a (hCD haC) d hd
      have := had.map (SimpleGraph.induceHomOfLE G hDX).toHom
      exact ⟨hDX hd, this⟩
  obtain ⟨-, b, hbC, hbB⟩ := hcomp C hcompC
  obtain ⟨hbX, hr⟩ := hbC
  obtain ⟨w⟩ := hr
  obtain ⟨l, hl, hc, hX, h0, hL⟩ := walk_list G X _ _ w
  exact ⟨l, hl, hc, hX, by rw [h0]; exact ha, by rw [hL]; exact hbB⟩
theorem getElem_idx_eq (l : List V) (i j : ℕ) (hi : i < l.length) (hj : j < l.length)
    (h : i = j) : l[i] = l[j] := by subst h; rfl
theorem splice_length (l : List V) (m j : ℕ) (hm : m ≤ j) (hj : j ≤ l.length) :
    (l.take m ++ l.drop j).length = m + (l.length - j) := by
  simp [List.length_take, List.length_drop]; omega
theorem splice_get (l : List V) (m j : ℕ) (hm : m ≤ j) (hj : j ≤ l.length) (k : ℕ)
    (hk : k < (l.take m ++ l.drop j).length) :
    (l.take m ++ l.drop j)[k] =
      if h : k < m then l[k]'(by omega) else
        l[k - m + j]'(by rw [splice_length l m j hm hj] at hk; omega) := by
  have hlen := splice_length l m j hm hj
  by_cases h : k < m
  · rw [dif_pos h, List.getElem_append_left (by simp; omega)]
    simp
  · rw [dif_neg h, List.getElem_append_right (by simp; omega)]
    simp only [List.getElem_drop, List.length_take]
    congr 1
    have : min m l.length = m := by omega
    rw [this]; omega
theorem good_splice {G : SimpleGraph V} {X A B : Set V} {l : List V} (hl : Good G X A B l)
    (m j : ℕ) (hm : m ≤ j) (hj : j < l.length)
    (hjunc : ∀ h1 : 0 < m, G.Adj (l[m - 1]'(by omega)) (l[j]))
    (hhead : m = 0 → l[j] ∈ A) : Good G X A B (l.take m ++ l.drop j) := by
  obtain ⟨hl0, hc, hX, h0, hL⟩ := hl
  have hlen := splice_length l m j hm (le_of_lt hj)
  refine ⟨by omega, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [splice_get l m j hm (le_of_lt hj), splice_get l m j hm (le_of_lt hj)]
    by_cases h1 : i + 1 < m
    · rw [dif_pos (by omega), dif_pos h1]; exact hc i (by omega)
    · by_cases h2 : i + 1 = m
      · rw [dif_pos (by omega), dif_neg (by omega)]
        have := hjunc (by omega)
        rw [getElem_idx_eq l i (m - 1) _ _ (by omega), getElem_idx_eq l (i + 1 - m + j) j _ _ (by omega)]
        exact this
      · rw [dif_neg (by omega), dif_neg (by omega)]
        have := hc (i - m + j) (by omega)
        rw [getElem_idx_eq l (i + 1 - m + j) (i - m + j + 1) _ _ (by omega)]
        exact this
  · intro v hv
    rcases List.mem_append.1 hv with h | h
    · exact hX v (List.mem_of_mem_take h)
    · exact hX v (List.mem_of_mem_drop h)
  · rw [splice_get l m j hm (le_of_lt hj)]
    by_cases h : 0 < m
    · rw [dif_pos h]; exact h0
    · rw [dif_neg h]
      have := hhead (by omega)
      simpa using this
  · rw [splice_get l m j hm (le_of_lt hj)]
    rw [dif_neg (by omega)]
    have e : (l.take m ++ l.drop j).length - 1 - m + j = l.length - 1 := by omega
    simp only [e]
    exact hL
theorem good_take {G : SimpleGraph V} {X A B : Set V} {l : List V} (hl : Good G X A B l)
    (i : ℕ) (hi : i < l.length) (hB : l[i] ∈ B) : Good G X A B (l.take (i + 1)) := by
  obtain ⟨hl0, hc, hX, h0, hL⟩ := hl
  refine ⟨by simp; omega, ?_, ?_, ?_, ?_⟩
  · intro k hk
    simp only [List.getElem_take]
    exact hc k (by simp at hk; omega)
  · intro v hv; exact hX v (List.mem_of_mem_take hv)
  · simpa using h0
  · have e : (l.take (i + 1)).length - 1 = i := by simp; omega
    simp only [List.getElem_take, e]
    exact hB
structure ABPath (G : SimpleGraph V) (X A B : Set V) (p : List V) : Prop where
  path : IsInducedPath G p
  len : 2 ≤ p.length
  mem : ∀ v ∈ p, v ∈ X
  first : ∀ h : 0 < p.length, p[0] ∈ A
  last : ∀ h : 0 < p.length, p[p.length - 1] ∈ B
  inner : ∀ i (hi : i < p.length), 0 < i → i < p.length - 1 → p[i] ∉ A ∧ p[i] ∉ B
theorem exists_abpath {G : SimpleGraph V} {X A B : Set V} (hAB : Disjoint A B)
    (hg : ∃ l, Good G X A B l) : ∃ p, ABPath G X A B p := by
  classical
  have hex : ∃ n, ∃ l, Good G X A B l ∧ l.length = n := by
    obtain ⟨l, hl⟩ := hg; exact ⟨_, l, hl, rfl⟩
  obtain ⟨l, hl, hln⟩ := Nat.find_spec hex
  have hmin : ∀ l', Good G X A B l' → l.length ≤ l'.length := by
    intro l' hl'
    rw [hln]
    exact Nat.find_min' hex ⟨l', hl', rfl⟩
  obtain ⟨hl0, hc, hX, h0, hL⟩ := hl
  have hlen2 : 2 ≤ l.length := by
    by_contra h
    have e : l.length - 1 = 0 := by omega
    have := hL
    simp only [e] at this
    exact Set.disjoint_left.1 hAB h0 this
  have P1 : ∀ i j (hi : i < l.length) (hj : j < l.length), i + 2 ≤ j → ¬ G.Adj l[i] l[j] := by
    intro i j hi hj hij hadj
    have hg' := good_splice ⟨hl0, hc, hX, h0, hL⟩ (i + 1) j (by omega) hj
      (fun _ => by simpa using hadj) (fun h => by omega)
    have := hmin _ hg'
    rw [splice_length l (i + 1) j (by omega) (by omega)] at this
    omega
  have P2 : ∀ i j (hi : i < l.length) (hj : j < l.length), i < j → l[i] ≠ l[j] := by
    intro i j hi hj hij heq
    have hg' := good_splice ⟨hl0, hc, hX, h0, hL⟩ i j (by omega) hj
      (fun h1 => by
        have := hc (i - 1) (by omega)
        have e : i - 1 + 1 = i := by omega
        simp only [e] at this
        rw [← heq]; exact this)
      (fun h => by
        subst h
        rw [← heq]; exact h0)
    have := hmin _ hg'
    rw [splice_length l i j (by omega) (by omega)] at this
    omega
  have P3 : ∀ i (hi : i < l.length), 0 < i → l[i] ∉ A := by
    intro i hi hi0 hA
    have hg' := good_splice ⟨hl0, hc, hX, h0, hL⟩ 0 i (by omega) hi
      (fun h => by omega) (fun _ => hA)
    have := hmin _ hg'
    rw [splice_length l 0 i (by omega) (by omega)] at this
    omega
  have P4 : ∀ i (hi : i < l.length), i < l.length - 1 → l[i] ∉ B := by
    intro i hi hil hB
    have hg' := good_take ⟨hl0, hc, hX, h0, hL⟩ i hi hB
    have := hmin _ hg'
    simp at this
    omega
  refine ⟨l, ⟨?_, ?_, ?_⟩, hlen2, hX, fun _ => h0, fun _ => hL,
    fun i hi h1 h2 => ⟨P3 i hi h1, P4 i hi h2⟩⟩
  · intro h; rw [h] at hl0; simp at hl0
  · rw [List.nodup_iff_injective_get]
    intro a b hab
    simp only [List.get_eq_getElem] at hab
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
    · exact P2 _ _ a.2 b.2 h hab
    · exact P2 _ _ b.2 a.2 h hab.symm
  · intro a b
    simp only [List.get_eq_getElem]
    constructor
    · intro hadj
      by_contra hne
      push Not at hne
      rcases lt_trichotomy a.val b.val with h | h | h
      · exact P1 _ _ a.2 b.2 (by omega) hadj
      · have : a = b := Fin.ext h
        subst this
        exact G.irrefl hadj
      · exact P1 _ _ b.2 a.2 (by omega) hadj.symm
    · rintro (h | h)
      · have := hc a.val (by omega)
        simp only [h] at this
        exact this
      · have := hc b.val (by omega)
        simp only [h] at this
        exact this.symm
theorem abpath_memA {G : SimpleGraph V} {X A B : Set V} {p : List V} (hp : ABPath G X A B p)
    (hAB : Disjoint A B) (i : ℕ) (hi : i < p.length) : p[i] ∈ A ↔ i = 0 := by
  constructor
  · intro h
    by_contra h0
    by_cases hL : i < p.length - 1
    · exact (hp.inner i hi (by omega) hL).1 h
    · have e : i = p.length - 1 := by omega
      have hB := hp.last (by omega)
      simp only [← e] at hB
      exact Set.disjoint_left.1 hAB h hB
  · rintro rfl; exact hp.first hi
theorem abpath_memB {G : SimpleGraph V} {X A B : Set V} {p : List V} (hp : ABPath G X A B p)
    (hAB : Disjoint A B) (i : ℕ) (hi : i < p.length) : p[i] ∈ B ↔ i = p.length - 1 := by
  constructor
  · intro h
    by_contra hL
    by_cases h0 : 0 < i
    · exact (hp.inner i hi h0 (by omega)).2 h
    · have e : i = 0 := by omega
      have hA := hp.first (by omega)
      simp only [← e] at hA
      exact Set.disjoint_left.1 hAB hA h
  · rintro rfl; exact hp.last (by omega)
end MI3
open StrongPerfectGraph.Main Finset
namespace MI3
variable {V : Type*} [Fintype V] [DecidableEq V]
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
theorem succ_mod_iff (n i j : ℕ) (hi : i < n) (hj : j < n) :
    (i + 1) % n = j ↔ (i + 1 = j ∨ (i + 1 = n ∧ j = 0)) := by
  by_cases h : i + 1 < n
  · rw [Nat.mod_eq_of_lt h]; omega
  · have e : i + 1 = n := by omega
    rw [e, Nat.mod_self]; omega
theorem cross_path_adj {G : SimpleGraph V} {X1 X2 A1 B1 A2 B2 : Set V}
    (hAB1 : Disjoint A1 B1) (hAB2 : Disjoint A2 B2)
    (cross : ∀ u ∈ X1, ∀ v ∈ X2, G.Adj u v ↔ (u ∈ A1 ∧ v ∈ A2) ∨ (u ∈ B1 ∧ v ∈ B2))
    {Q P : List V} (hQ : ABPath G X1 A1 B1 Q) (hP : ABPath G X2 A2 B2 P)
    (t s : ℕ) (ht : t < Q.length) (hs : s < P.length) :
    G.Adj Q[t] P[s] ↔ (t = 0 ∧ s = 0) ∨ (t = Q.length - 1 ∧ s = P.length - 1) := by
  rw [cross _ (hQ.mem _ (List.getElem_mem _)) _ (hP.mem _ (List.getElem_mem _)),
    abpath_memA hQ hAB1, abpath_memA hP hAB2, abpath_memB hQ hAB1, abpath_memB hP hAB2]
theorem hole_of_paths {G : SimpleGraph V} {X1 X2 A1 B1 A2 B2 : Set V}
    (hdisj : Disjoint X1 X2) (hAB1 : Disjoint A1 B1) (hAB2 : Disjoint A2 B2)
    (cross : ∀ u ∈ X1, ∀ v ∈ X2, G.Adj u v ↔ (u ∈ A1 ∧ v ∈ A2) ∨ (u ∈ B1 ∧ v ∈ B2))
    {Q P : List V} (hQ : ABPath G X1 A1 B1 Q) (hP : ABPath G X2 A2 B2 P) :
    IsHole G (Q ++ P.reverse) := by
  have hm := hQ.len
  have hk := hP.len
  set m := Q.length with hmdef
  set k := P.length with hkdef
  have hlen : (Q ++ P.reverse).length = m + k := by simp [hmdef, hkdef]
  have hget : ∀ t (ht : t < (Q ++ P.reverse).length),
      (Q ++ P.reverse)[t] = if h : t < m then Q[t] else P[k - 1 - (t - m)]'(by omega) := by
    intro t ht
    by_cases h : t < m
    · rw [dif_pos h, List.getElem_append_left]
    · rw [dif_neg h, List.getElem_append_right (by omega)]
      simp only [List.getElem_reverse]
      apply getElem_idx_eq; simp [hmdef, hkdef]
  refine ⟨by rw [hlen]; omega, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨hQ.path.2.1, List.nodup_reverse.2 hP.path.2.1, ?_⟩
    intro a ha b hb hab
    subst hab
    exact Set.disjoint_left.1 hdisj (hQ.mem a ha) (hP.mem a (List.mem_reverse.1 hb))
  · intro i j
    have hi : i.val < m + k := by have := i.2; omega
    have hj : j.val < m + k := by have := j.2; omega
    simp only [List.get_eq_getElem]
    rw [hget i.val i.2, hget j.val j.2, succ_mod_iff _ _ _ i.2 j.2,
      succ_mod_iff _ _ _ j.2 i.2]
    by_cases hi1 : i.val < m <;> by_cases hj1 : j.val < m
    · rw [dif_pos hi1, dif_pos hj1, ip_adj hQ.path _ _ hi1 hj1]
      constructor <;> intro h <;> omega
    · rw [dif_pos hi1, dif_neg hj1, cross_path_adj hAB1 hAB2 cross hQ hP _ _ hi1 (by omega)]
      constructor <;> intro h <;> omega
    · rw [dif_neg hi1, dif_pos hj1, G.adj_comm,
        cross_path_adj hAB1 hAB2 cross hQ hP _ _ hj1 (by omega)]
      constructor <;> intro h <;> omega
    · rw [dif_neg hi1, dif_neg hj1, ip_adj hP.path _ _ (by omega) (by omega)]
      constructor <;> intro h <;> omega
theorem paths_parity {G : SimpleGraph V} {X1 X2 A1 B1 A2 B2 : Set V} (hB : IsBerge G)
    (hdisj : Disjoint X1 X2) (hAB1 : Disjoint A1 B1) (hAB2 : Disjoint A2 B2)
    (cross : ∀ u ∈ X1, ∀ v ∈ X2, G.Adj u v ↔ (u ∈ A1 ∧ v ∈ A2) ∨ (u ∈ B1 ∧ v ∈ B2))
    {Q P : List V} (hQ : ABPath G X1 A1 B1 Q) (hP : ABPath G X2 A2 B2 P) :
    Even (Q.length + P.length) := by
  have := hB.1 _ (hole_of_paths hdisj hAB1 hAB2 cross hQ hP)
  simpa using this
end MI3
open StrongPerfectGraph.Main Finset
namespace MI3
variable {V : Type*} [Fintype V] [DecidableEq V]
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
structure TJ (G : SimpleGraph V) (X1 X2 A1 B1 A2 B2 : Set V) : Prop where
  disj : Disjoint X1 X2
  cover : X1 ∪ X2 = Set.univ
  hA1 : A1.Nonempty
  hB1 : B1.Nonempty
  hA2 : A2.Nonempty
  hB2 : B2.Nonempty
  AB1 : Disjoint A1 B1
  AB2 : Disjoint A2 B2
  A1X : A1 ⊆ X1
  B1X : B1 ⊆ X1
  A2X : A2 ⊆ X2
  B2X : B2 ⊆ X2
  cross : ∀ u ∈ X1, ∀ v ∈ X2, G.Adj u v ↔ (u ∈ A1 ∧ v ∈ A2) ∨ (u ∈ B1 ∧ v ∈ B2)
  comp1 : ∀ C : Set V, IsComponentOf G X1 C → (C ∩ A1).Nonempty ∧ (C ∩ B1).Nonempty
  comp2 : ∀ C : Set V, IsComponentOf G X2 C → (C ∩ A2).Nonempty ∧ (C ∩ B2).Nonempty
  path1 : ∀ (p : List V) (a b : V), A1 = {a} → B1 = {b} → IsInducedPath G p →
      {v | v ∈ p} = X1 → p.head? = some a → p.getLast? = some b →
      3 ≤ p.length - 1 ∧ Odd (p.length - 1)
  path2 : ∀ (p : List V) (a b : V), A2 = {a} → B2 = {b} → IsInducedPath G p →
      {v | v ∈ p} = X2 → p.head? = some a → p.getLast? = some b →
      3 ≤ p.length - 1 ∧ Odd (p.length - 1)
theorem TJ.swap {G : SimpleGraph V} {X1 X2 A1 B1 A2 B2 : Set V} (t : TJ G X1 X2 A1 B1 A2 B2) :
    TJ G X2 X1 A2 B2 A1 B1 :=
  ⟨t.disj.symm, by rw [Set.union_comm]; exact t.cover, t.hA2, t.hB2, t.hA1, t.hB1, t.AB2, t.AB1,
    t.A2X, t.B2X, t.A1X, t.B1X,
    fun u hu v hv => by rw [G.adj_comm, t.cross v hv u hu]; tauto,
    t.comp2, t.comp1, t.path2, t.path1⟩
noncomputable def cn (G : SimpleGraph V) (S : Set V) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Finset V)).filter
    (fun K : Finset V => (K : Set V) ⊆ S ∧ G.IsClique (K : Set V))).sup Finset.card
theorem cn_le (G : SimpleGraph V) (S : Set V) (K : Finset V) (hK : ↑K ⊆ S)
    (hc : G.IsClique (K : Set V)) : K.card ≤ cn G S := by
  classical
  unfold cn
  exact le_sup (f := card) (mem_filter.2 ⟨mem_univ _, hK, hc⟩)
theorem cn_spec (G : SimpleGraph V) (S : Set V) :
    ∃ K : Finset V, ↑K ⊆ S ∧ G.IsClique (K : Set V) ∧ K.card = cn G S := by
  classical
  unfold cn
  obtain ⟨K, hK, he⟩ := exists_mem_eq_sup
    ((Finset.univ : Finset (Finset V)).filter
      (fun K : Finset V => (K : Set V) ⊆ S ∧ G.IsClique (K : Set V)))
    ⟨∅, mem_filter.2 ⟨mem_univ _, by simp, by simp⟩⟩ Finset.card
  obtain ⟨-, h1, h2⟩ := mem_filter.1 hK
  exact ⟨K, h1, h2, he.symm⟩
theorem colHyp_of {G : SimpleGraph V}
    (hsub : ∀ X : Set V, X ≠ Set.univ →
      (G.induce X).chromaticNumber = ((G.induce X).cliqueNum : ℕ∞))
    (T : Set V) (z : V) (hz : z ∉ T) : ColHyp G T := by
  intro U hU S hS
  have hUne : (↑U : Set V) ≠ Set.univ := by
    intro h
    have : z ∈ (↑U : Set V) := by rw [h]; trivial
    exact hz (hU this)
  have hχ := hsub _ hUne
  have hcn : (G.induce (↑U : Set V)).cliqueNum ≤ S.card := by
    obtain ⟨s, hs⟩ := (G.induce (↑U : Set V)).exists_isNClique_cliqueNum
    have hK : G.IsClique ((s.map (Function.Embedding.subtype _) : Finset V) : Set V) := by
      intro a ha b hb hab
      simp only [coe_map, Set.mem_image, mem_coe, Function.Embedding.subtype_apply] at ha hb
      obtain ⟨a', ha', rfl⟩ := ha
      obtain ⟨b', hb', rfl⟩ := hb
      have hne : a' ≠ b' := fun h => hab (by rw [h])
      have := hs.1 ha' hb' hne
      simpa using this
    have := hS _ (by
      intro x hx
      simp only [mem_map, Function.Embedding.subtype_apply] at hx
      obtain ⟨x', _, rfl⟩ := hx
      simpa using x'.2) hK
    rw [card_map, hs.2] at this
    exact this
  have hcol : (G.induce (↑U : Set V)).Colorable S.card := by
    rw [← SimpleGraph.chromaticNumber_le_iff_colorable, hχ]
    exact_mod_cast hcn
  obtain ⟨C⟩ := hcol
  refine ⟨fun v => if h : v ∈ U then S.orderEmbOfFin rfl (C ⟨v, by simpa using h⟩) else 0,
    ?_, ?_⟩
  · intro v hv
    simp only [hv, dif_pos]
    exact orderEmbOfFin_mem _ _ _
  · intro u hu v hv huv h
    simp only [hu, hv, dif_pos] at h
    have h2 := (S.orderEmbOfFin rfl).injective h
    have hadj : (G.induce (↑U : Set V)).Adj ⟨u, by simpa using hu⟩ ⟨v, by simpa using hv⟩ := by
      simpa using huv
    exact C.valid hadj h2
theorem col_contra {G : SimpleGraph V} (hne : G.chromaticNumber ≠ (G.cliqueNum : ℕ∞))
    (f : V → ℕ) (hf : ∀ v, f v < G.cliqueNum) (hp : ∀ u v, G.Adj u v → f u ≠ f v) : False := by
  apply hne
  apply le_antisymm _ SimpleGraph.cliqueNum_le_chromaticNumber
  rw [SimpleGraph.chromaticNumber_le_iff_colorable]
  exact ⟨SimpleGraph.Coloring.mk (fun v => ⟨f v, hf v⟩) (fun {u v} h heq => by
    simp only [Fin.mk.injEq] at heq
    exact hp u v h heq)⟩
theorem clique_le_cn {G : SimpleGraph V} (K : Finset V) (hK : G.IsClique (K : Set V)) :
    K.card ≤ G.cliqueNum := by
  exact SimpleGraph.IsClique.card_le_cliqueNum (tc := hK)
theorem abpath_head {G : SimpleGraph V} {X A B : Set V} {p : List V}
    (hp : ABPath G X A B p) : p.head? = some (p[0]'(by have := hp.len; omega)) := by
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem]
theorem abpath_getLast {G : SimpleGraph V} {X A B : Set V} {p : List V}
    (hp : ABPath G X A B p) :
    p.getLast? = some (p[p.length - 1]'(by have := hp.len; omega)) := by
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem]
theorem caseII {G : SimpleGraph V} {X1 X2 A1 B1 A2 B2 : Set V}
    (hsub : ∀ X : Set V, X ≠ Set.univ →
      (G.induce X).chromaticNumber = ((G.induce X).cliqueNum : ℕ∞))
    (hne : G.chromaticNumber ≠ (G.cliqueNum : ℕ∞))
    (t : TJ G X1 X2 A1 B1 A2 B2) {P1 P2 : List V}
    (hP1 : ABPath G X2 A2 B2 P1) (hP2 : ABPath G X1 A1 B1 P2)
    (hpar : Even (P2.length + P1.length)) (hX2 : {v | v ∈ P1} = X2) : False := by
  classical
  have hl1 := hP1.len
  have hl2 := hP2.len
  set L := P1.length - 1 with hL
  have hLlt : L < P1.length := by omega
  set x0 := P1[0] with hx0
  set xL := P1[L] with hxL
  have hA2 : A2 = {x0} := by
    ext v
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hv
      have hvX := t.A2X hv
      rw [← hX2] at hvX
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hvX
      have := (abpath_memA hP1 t.AB2 i hi).1 hv
      subst this; rfl
    · rintro rfl; exact hP1.first (by omega)
  have hB2 : B2 = {xL} := by
    ext v
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hv
      have hvX := t.B2X hv
      rw [← hX2] at hvX
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hvX
      have := (abpath_memB hP1 t.AB2 i hi).1 hv
      subst this; rfl
    · rintro rfl; exact hP1.last (by omega)
  obtain ⟨hL3, hLodd⟩ := t.path2 P1 x0 xL hA2 hB2 hP1.path hX2 (abpath_head hP1)
    (abpath_getLast hP1)
  set ω := G.cliqueNum with hω
  set x1 := P1[1] with hx1
  have hx1X2 : x1 ∈ X2 := hP1.mem _ (List.getElem_mem _)
  have hx1X1 : x1 ∉ X1 := fun h => Set.disjoint_left.1 t.disj h hx1X2
  have hnb : ∀ v, G.Adj x1 v → v = x0 ∨ v = P1[2]'(by omega) := by
    intro v hv
    by_cases hvX1 : v ∈ X1
    · exfalso
      have := (t.cross v hvX1 x1 hx1X2).1 hv.symm
      rcases this with ⟨-, h⟩ | ⟨-, h⟩
      · have := (abpath_memA hP1 t.AB2 1 (by omega)).1 h; omega
      · have := (abpath_memB hP1 t.AB2 1 (by omega)).1 h; omega
    · have hvX2 : v ∈ X2 := by
        have : v ∈ X1 ∪ X2 := by rw [t.cover]; trivial
        rcases this with h | h
        · exact absurd h hvX1
        · exact h
      rw [← hX2] at hvX2
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hvX2
      have := (ip_adj hP1.path 1 j (by omega) hj).1 hv
      rcases this with h | h
      · right; exact getElem_idx_eq _ _ _ _ _ h.symm
      · left; exact getElem_idx_eq _ _ _ _ _ (by omega)
  have hT : ColHyp G ({x1}ᶜ) := colHyp_of hsub _ x1 (by simp)
  obtain ⟨f, hfS, hfp⟩ := hT (univ.erase x1) (by intro v hv; simpa using hv) (range ω)
    (by intro K _ hK; rw [card_range]; exact clique_le_cn K hK)
  have hfU : ∀ v, v ≠ x1 → f v < ω := fun v hv => by
    have := hfS v (by simp [hv]); simpa using this
  have hfpU : ∀ u v, u ≠ x1 → v ≠ x1 → G.Adj u v → f u ≠ f v :=
    fun u v hu hv huv => hfp u (by simp [hu]) v (by simp [hv]) huv
  have hx0ne : x0 ≠ x1 := by
    intro h; have := (hP1.path.2.1.getElem_inj_iff).1 h; omega
  have hxLne : xL ≠ x1 := by
    intro h; have := (hP1.path.2.1.getElem_inj_iff).1 h; omega
  have hx2ne : P1[2]'(by omega) ≠ x1 := by
    intro h; have := (hP1.path.2.1.getElem_inj_iff).1 h; omega
  have hω2 : 2 ≤ ω := by
    obtain ⟨a1, ha1⟩ := t.hA1
    have hadj : G.Adj a1 x0 := (t.cross a1 (t.A1X ha1) x0 (hP1.mem _ (List.getElem_mem _))).2
      (Or.inl ⟨ha1, hP1.first (by omega)⟩)
    have hK : G.IsClique (({a1, x0} : Finset V) : Set V) := by
      rw [coe_pair]; exact SimpleGraph.isClique_pair.2 (fun _ => hadj)
    have := clique_le_cn _ hK
    rw [card_pair hadj.ne] at this
    exact this
  by_cases h3 : 3 ≤ ω
  · 
    set γ : ℕ := if 0 ≠ f x0 ∧ 0 ≠ f (P1[2]'(by omega)) then 0 else
      if 1 ≠ f x0 ∧ 1 ≠ f (P1[2]'(by omega)) then 1 else 2 with hγ
    have hγ1 : γ ≠ f x0 ∧ γ ≠ f (P1[2]'(by omega)) := by
      simp only [hγ]; split_ifs <;> omega
    have hγ2 : γ < 3 := by simp only [hγ]; split_ifs <;> omega
    apply col_contra hne (Function.update f x1 γ)
    · intro v
      by_cases hv : v = x1
      · rw [hv]; simp; omega
      · rw [Function.update_of_ne hv]; exact hfU v hv
    · intro u v huv
      by_cases hu : u = x1
      · rw [hu] at huv ⊢
        have hv : v ≠ x1 := (G.ne_of_adj huv).symm
        rw [Function.update_self, Function.update_of_ne hv]
        rcases hnb v huv with h | h <;> rw [h]
        · exact hγ1.1
        · exact hγ1.2
      · by_cases hv : v = x1
        · rw [hv] at huv ⊢
          rw [Function.update_self, Function.update_of_ne hu]
          rcases hnb u huv.symm with h | h <;> rw [h]
          · exact hγ1.1.symm
          · exact hγ1.2.symm
        · rw [Function.update_of_ne hu, Function.update_of_ne hv]
          exact hfpU u v hu hv huv
  · 
    have hω2' : ω = 2 := by omega
    have hf2 : ∀ v, v ≠ x1 → f v < 2 := fun v hv => by have := hfU v hv; omega
    set M := P2.length - 1 with hM
    have hModd : Odd M := by
      obtain ⟨k, hk⟩ := hpar
      obtain ⟨r, hr⟩ := hLodd
      exact ⟨k - r - 2, by omega⟩
    have hP2ne : ∀ i (hi : i < P2.length), P2[i] ≠ x1 := by
      intro i hi h
      exact hx1X1 (h ▸ hP2.mem _ (List.getElem_mem _))
    have halt : ∀ i (hi : i < P2.length),
        f (P2[i]) = if Even i then f (P2[0]'(by omega)) else 1 - f (P2[0]'(by omega)) := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have hadj : G.Adj (P2[k]'(by omega)) (P2[k + 1]) :=
          (ip_adj hP2.path k (k + 1) _ _).2 (Or.inl rfl)
        have hne := hfpU _ _ (hP2ne _ _) (hP2ne _ _) hadj
        have b1 := hf2 _ (hP2ne k (by omega))
        have b2 := hf2 _ (hP2ne (k + 1) hk)
        have b0 := hf2 _ (hP2ne 0 (by omega))
        rw [h1] at hne
        by_cases he : Even k
        · have : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using he
          rw [if_pos he] at hne
          rw [if_neg this]; omega
        · have : Even (k + 1) := by simpa [Nat.even_add_one] using he
          rw [if_neg he] at hne
          rw [if_pos this]; omega
    have hq0 := hP2.first (by omega)
    have hqM := hP2.last (by omega)
    have hadj0 : G.Adj (P2[0]'(by omega)) x0 :=
      (t.cross _ (hP2.mem _ (List.getElem_mem _)) x0 (hP1.mem _ (List.getElem_mem _))).2
        (Or.inl ⟨hq0, hP1.first (by omega)⟩)
    have hadjM : G.Adj (P2[M]'(by omega)) xL :=
      (t.cross _ (hP2.mem _ (List.getElem_mem _)) xL (hP1.mem _ (List.getElem_mem _))).2
        (Or.inr ⟨hqM, hP1.last (by omega)⟩)
    have e1 := hfpU _ _ (hP2ne 0 (by omega)) hx0ne hadj0
    have e2 := hfpU _ _ (hP2ne M (by omega)) hxLne hadjM
    have e3 := halt M (by omega)
    rw [if_neg (Nat.not_even_iff_odd.2 hModd)] at e3
    have b0 := hf2 _ (hP2ne 0 (by omega))
    have bx0 := hf2 x0 hx0ne
    have bxL := hf2 xL hxLne
    have hfx0 : f x0 = 1 - f (P2[0]'(by omega)) := by omega
    have hfxL : f xL = 1 - f x0 := by rw [e3] at e2; omega
    set F : V → ℕ := fun v => if v ∈ X2 then
      (if Even (P1.idxOf v) then f x0 else 1 - f x0) else f v with hF
    have hFi : ∀ i (hi : i < P1.length),
        F (P1[i]) = if Even i then f x0 else 1 - f x0 := by
      intro i hi
      simp only [hF, hP1.mem _ (List.getElem_mem hi), if_true, ip_idx hP1.path.2.1 i hi]
    have hFX1 : ∀ v ∈ X1, F v = f v := by
      intro v hv
      have : v ∉ X2 := fun h => Set.disjoint_left.1 t.disj hv h
      simp [hF, this]
    have hFx0 : F x0 = f x0 := by rw [hFi 0 (by omega)]; simp
    have hFxL : F xL = f xL := by
      rw [hFi L hLlt, if_neg (Nat.not_even_iff_odd.2 hLodd), hfxL]
    have hmem : ∀ v, v ∈ X1 ∨ v ∈ X2 := by
      intro v
      have : v ∈ X1 ∪ X2 := by rw [t.cover]; trivial
      exact this
    have hX2el : ∀ v ∈ X2, ∃ i, ∃ hi : i < P1.length, P1[i] = v := by
      intro v hv; rw [← hX2] at hv; exact List.mem_iff_getElem.1 hv
    have hcrossv : ∀ u ∈ X1, ∀ v ∈ X2, G.Adj u v → (v = x0 ∨ v = xL) := by
      intro u hu v hv huv
      rcases (t.cross u hu v hv).1 huv with ⟨-, h⟩ | ⟨-, h⟩
      · left; rw [hA2] at h; exact h
      · right; rw [hB2] at h; exact h
    have hFlt : ∀ v, F v < 2 := by
      intro v
      rcases hmem v with h | h
      · rw [hFX1 v h]; exact hf2 v (fun e => hx1X1 (e ▸ h))
      · simp only [hF, h, if_true]; split_ifs <;> omega
    apply col_contra hne F (fun v => by rw [← hω, hω2']; exact hFlt v)
    intro u v huv
    rcases hmem u with hu | hu <;> rcases hmem v with hv | hv
    · rw [hFX1 u hu, hFX1 v hv]
      exact hfpU u v (fun e => hx1X1 (e ▸ hu)) (fun e => hx1X1 (e ▸ hv)) huv
    · rw [hFX1 u hu]
      rcases hcrossv u hu v hv huv with h | h <;> rw [h]
      · rw [hFx0]; exact hfpU u x0 (fun e => hx1X1 (e ▸ hu)) hx0ne (h ▸ huv)
      · rw [hFxL]; exact hfpU u xL (fun e => hx1X1 (e ▸ hu)) hxLne (h ▸ huv)
    · rw [hFX1 v hv]
      rcases hcrossv v hv u hu huv.symm with h | h <;> rw [h]
      · rw [hFx0]; exact hfpU x0 v hx0ne (fun e => hx1X1 (e ▸ hv)) (h ▸ huv)
      · rw [hFxL]; exact hfpU xL v hxLne (fun e => hx1X1 (e ▸ hv)) (h ▸ huv)
    · obtain ⟨i, hi, rfl⟩ := hX2el u hu
      obtain ⟨j, hj, rfl⟩ := hX2el v hv
      rw [hFi i hi, hFi j hj]
      have hij := (ip_adj hP1.path i j hi hj).1 huv
      have bx0' := bx0
      rcases hij with h | h
      · subst h
        by_cases he : Even i
        · have : ¬ Even (i + 1) := by simpa [Nat.even_add_one] using he
          rw [if_pos he, if_neg this]; omega
        · have : Even (i + 1) := by simpa [Nat.even_add_one] using he
          rw [if_neg he, if_pos this]; omega
      · subst h
        by_cases he : Even j
        · have : ¬ Even (j + 1) := by simpa [Nat.even_add_one] using he
          rw [if_pos he, if_neg this]; omega
        · have : Even (j + 1) := by simpa [Nat.even_add_one] using he
          rw [if_neg he, if_pos this]; omega
end MI3
open StrongPerfectGraph.Main Finset
namespace MI3
variable {V : Type*} [Fintype V] [DecidableEq V]
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
theorem side_of {G : SimpleGraph V} {X1 X2 A1 B1 A2 B2 : Set V}
    (hsub : ∀ X : Set V, X ≠ Set.univ →
      (G.induce X).chromaticNumber = ((G.induce X).cliqueNum : ℕ∞))
    (t : TJ G X1 X2 A1 B1 A2 B2) [DecidablePred (· ∈ X1)] {P1 : List V}
    (hP1 : ABPath G X2 A2 B2 P1) (hz : ∃ z ∈ X2, z ∉ P1) :
    Side G (univ.filter (· ∈ X1)) A1 B1 P1 := by
  have hX1 : ∀ v, v ∈ univ.filter (· ∈ X1) ↔ v ∈ X1 := by simp
  refine ⟨hP1.path, hP1.len, ?_, ?_, ?_, ?_, t.AB1, ?_⟩
  · intro v hv h
    rw [hX1] at h
    exact Set.disjoint_left.1 t.disj h (hP1.mem v hv)
  · intro v hv i hi
    rw [hX1] at hv
    rw [t.cross v hv _ (hP1.mem _ (List.getElem_mem _)), abpath_memA hP1 t.AB2,
      abpath_memB hP1 t.AB2]
    tauto
  · intro v hv; simpa using t.A1X hv
  · intro v hv; simpa using t.B1X hv
  · obtain ⟨z, hzX, hzP⟩ := hz
    apply colHyp_of hsub _ z
    rintro (h | h)
    · have : z ∈ X1 := by simpa using h
      exact Set.disjoint_left.1 t.disj this hzX
    · exact hzP h
theorem cn_add_le {G : SimpleGraph V} {X1 X2 S1 S2 : Set V} (hdisj : Disjoint X1 X2)
    (h1 : S1 ⊆ X1) (h2 : S2 ⊆ X2) (hc : ∀ u ∈ S1, ∀ v ∈ S2, G.Adj u v) :
    cn G S1 + cn G S2 ≤ G.cliqueNum := by
  obtain ⟨K1, hK1, hc1, he1⟩ := cn_spec G S1
  obtain ⟨K2, hK2, hc2, he2⟩ := cn_spec G S2
  have hd : Disjoint K1 K2 := by
    rw [disjoint_left]
    intro x hx1 hx2
    exact Set.disjoint_left.1 hdisj (h1 (hK1 hx1)) (h2 (hK2 hx2))
  have hcl : G.IsClique ((K1 ∪ K2 : Finset V) : Set V) := by
    intro x hx y hy hxy
    simp only [coe_union, Set.mem_union, mem_coe] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact hc1 hx hy hxy
    · exact hc x (hK1 hx) y (hK2 hy)
    · exact (hc y (hK1 hy) x (hK2 hx)).symm
    · exact hc2 hx hy hxy
  have := clique_le_cn _ hcl
  rw [card_union_of_disjoint hd, he1, he2] at this
  exact this
theorem cn_le_omega (G : SimpleGraph V) (S : Set V) : cn G S ≤ G.cliqueNum := by
  obtain ⟨K, -, hc, he⟩ := cn_spec G S
  rw [← he]; exact clique_le_cn K hc
theorem merge {G : SimpleGraph V} {X1 X2 A1 B1 A2 B2 : Set V}
    (hne : G.chromaticNumber ≠ (G.cliqueNum : ℕ∞))
    (t : TJ G X1 X2 A1 B1 A2 B2) [DecidablePred (· ∈ X1)] (g1 g2 : V → ℕ)
    (hg1 : ∀ v ∈ X1, g1 v < G.cliqueNum) (hg1p : ∀ u ∈ X1, ∀ v ∈ X1, G.Adj u v → g1 u ≠ g1 v)
    (hg2 : ∀ v ∈ X2, g2 v < G.cliqueNum) (hg2p : ∀ u ∈ X2, ∀ v ∈ X2, G.Adj u v → g2 u ≠ g2 v)
    (hA : ∀ u ∈ A1, ∀ v ∈ A2, g1 u ≠ G.cliqueNum - 1 - g2 v)
    (hB : ∀ u ∈ B1, ∀ v ∈ B2, g1 u ≠ G.cliqueNum - 1 - g2 v) : False := by
  have hmem : ∀ v, v ∈ X1 ∨ v ∈ X2 := by
    intro v
    have : v ∈ X1 ∪ X2 := by rw [t.cover]; trivial
    exact this
  have hn2 : ∀ v ∈ X1, v ∉ X2 := fun v h1 h2 => Set.disjoint_left.1 t.disj h1 h2
  apply col_contra hne (fun v => if v ∈ X1 then g1 v else G.cliqueNum - 1 - g2 v)
  · intro v
    rcases hmem v with h | h
    · simp only [h, if_true]; exact hg1 v h
    · have : v ∉ X1 := fun h1 => hn2 v h1 h
      simp only [this, if_false]
      have := hg2 v h; omega
  · intro u v huv
    rcases hmem u with hu | hu <;> rcases hmem v with hv | hv
    · simp only [hu, hv, if_true]; exact hg1p u hu v hv huv
    · have hv1 : v ∉ X1 := fun h1 => hn2 v h1 hv
      simp only [hu, hv1, if_true, if_false]
      rcases (t.cross u hu v hv).1 huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hA u h1 v h2
      · exact hB u h1 v h2
    · have hu1 : u ∉ X1 := fun h1 => hn2 u h1 hu
      simp only [hv, hu1, if_true, if_false]
      rcases (t.cross v hv u hu).1 huv.symm with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact (hA v h1 u h2).symm
      · exact (hB v h1 u h2).symm
    · have hu1 : u ∉ X1 := fun h1 => hn2 u h1 hu
      have hv1 : v ∉ X1 := fun h1 => hn2 v h1 hv
      simp only [hu1, hv1, if_false]
      have := hg2p u hu v hv huv
      have := hg2 u hu
      have := hg2 v hv
      omega
theorem caseI {G : SimpleGraph V} {X1 X2 A1 B1 A2 B2 : Set V}
    (hsub : ∀ X : Set V, X ≠ Set.univ →
      (G.induce X).chromaticNumber = ((G.induce X).cliqueNum : ℕ∞))
    (hne : G.chromaticNumber ≠ (G.cliqueNum : ℕ∞))
    (t : TJ G X1 X2 A1 B1 A2 B2) {P1 P2 : List V}
    (hP1 : ABPath G X2 A2 B2 P1) (hP2 : ABPath G X1 A1 B1 P2)
    (hpar : Even (P2.length + P1.length))
    (hz1 : ∃ z ∈ X2, z ∉ P1) (hz2 : ∃ z ∈ X1, z ∉ P2) : False := by
  classical
  have s1 := side_of hsub t hP1 hz1
  have s2 := side_of hsub t.swap hP2 hz2
  set ω := G.cliqueNum with hω
  have hX1 : ∀ v, v ∈ univ.filter (· ∈ X1) ↔ v ∈ X1 := by simp
  have hX2 : ∀ v, v ∈ univ.filter (· ∈ X2) ↔ v ∈ X2 := by simp
  have hωX : ∀ (S : Set V) (K : Finset V), ↑K ⊆ S → G.IsClique (K : Set V) → K.card ≤ ω :=
    fun _ K _ hK => clique_le_cn K hK
  have hA := cn_add_le t.disj t.A1X t.A2X (G := G)
    (fun u hu v hv => (t.cross u (t.A1X hu) v (t.A2X hv)).2 (Or.inl ⟨hu, hv⟩))
  have hB := cn_add_le t.disj t.B1X t.B2X (G := G)
    (fun u hu v hv => (t.cross u (t.B1X hu) v (t.B2X hv)).2 (Or.inr ⟨hu, hv⟩))
  have l1 := cn_le_omega G A1
  have l2 := cn_le_omega G B1
  have l3 := cn_le_omega G A2
  have l4 := cn_le_omega G B2
  have hl1 := hP1.len
  have hl2 := hP2.len
  by_cases hodd : Odd (P1.length - 1)
  · have hodd2 : Odd (P2.length - 1) := by
      obtain ⟨k, hk⟩ := hpar
      obtain ⟨r, hr⟩ := hodd
      exact ⟨k - r - 2, by omega⟩
    obtain ⟨g1, hg1, hg1p, hg1A, hg1B⟩ := side_odd s1 ω (cn G A1) (cn G B1) (hωX _)
      (cn_le G A1) (cn_le G B1) l1 l2 hodd
    obtain ⟨g2, hg2, hg2p, hg2A, hg2B⟩ := side_odd s2 ω (cn G A2) (cn G B2) (hωX _)
      (cn_le G A2) (cn_le G B2) l3 l4 hodd2
    apply merge hne t g1 g2 (fun v hv => hg1 v ((hX1 v).2 hv))
      (fun u hu v hv => hg1p u ((hX1 u).2 hu) v ((hX1 v).2 hv))
      (fun v hv => hg2 v ((hX2 v).2 hv))
      (fun u hu v hv => hg2p u ((hX2 u).2 hu) v ((hX2 v).2 hv))
    · intro u hu v hv
      have := hg1A u hu
      have := hg2A v hv
      omega
    · intro u hu v hv
      have := hg1B u hu
      have := hg2B v hv
      have := hg2 v ((hX2 v).2 (t.B2X hv))
      omega
  · have hev1 : Even (P1.length - 1) := Nat.not_odd_iff_even.1 hodd
    have hev2 : Even (P2.length - 1) := by
      obtain ⟨k, hk⟩ := hpar
      obtain ⟨r, hr⟩ := hev1
      exact ⟨k - r - 1, by omega⟩
    obtain ⟨g1, hg1, hg1p, hg1A, hg1B⟩ := side_even s1 ω (cn G A1) (cn G B1) (hωX _)
      (cn_le G A1) (cn_le G B1) l1 l2 hev1
    obtain ⟨g2, hg2, hg2p, hg2A, hg2B⟩ := side_even s2 ω (cn G A2) (cn G B2) (hωX _)
      (cn_le G A2) (cn_le G B2) l3 l4 hev2
    apply merge hne t g1 g2 (fun v hv => hg1 v ((hX1 v).2 hv))
      (fun u hu v hv => hg1p u ((hX1 u).2 hu) v ((hX1 v).2 hv))
      (fun v hv => hg2 v ((hX2 v).2 hv))
      (fun u hu v hv => hg2p u ((hX2 u).2 hu) v ((hX2 v).2 hv))
    · intro u hu v hv
      have := hg1A u hu
      have := hg2A v hv
      omega
    · intro u hu v hv
      have := hg1B u hu
      have := hg2B v hv
      omega
theorem no_two_join {G : SimpleGraph V}
    (hsub : ∀ X : Set V, X ≠ Set.univ →
      (G.induce X).chromaticNumber = ((G.induce X).cliqueNum : ℕ∞))
    (hne : G.chromaticNumber ≠ (G.cliqueNum : ℕ∞)) (hB : IsBerge G)
    {X1 X2 A1 B1 A2 B2 : Set V} (t : TJ G X1 X2 A1 B1 A2 B2) : False := by
  obtain ⟨P1, hP1⟩ := exists_abpath t.AB2 (exists_good G X2 A2 B2 t.hA2 t.A2X t.comp2)
  obtain ⟨P2, hP2⟩ := exists_abpath t.AB1 (exists_good G X1 A1 B1 t.hA1 t.A1X t.comp1)
  have hpar := paths_parity hB t.disj t.AB1 t.AB2 t.cross hP2 hP1
  by_cases h1 : {v | v ∈ P1} = X2
  · exact caseII hsub hne t hP1 hP2 hpar h1
  by_cases h2 : {v | v ∈ P2} = X1
  · exact caseII hsub hne t.swap hP2 hP1 (by rw [add_comm]; exact hpar) h2
  have hz1 : ∃ z ∈ X2, z ∉ P1 := by
    by_contra h
    push Not at h
    apply h1
    ext v
    exact ⟨fun hv => hP1.mem v hv, fun hv => h v hv⟩
  have hz2 : ∃ z ∈ X1, z ∉ P2 := by
    by_contra h
    push Not at h
    apply h2
    ext v
    exact ⟨fun hv => hP2.mem v hv, fun hv => h v hv⟩
  exact caseI hsub hne t hP1 hP2 hpar hz1 hz2
theorem main_thm (G : SimpleGraph V) (hG : IsMinimumImperfect G) : ¬ IsProperTwoJoin G := by
  obtain ⟨hsub, hne⟩ := MI1.minimum_imperfect_chi' G hG
  rintro ⟨X1, X2, A1, B1, A2, B2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    h15, h16, h17⟩
  exact no_two_join hsub hne hG.1
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩
end MI3
open MI3 in
theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : StrongPerfectGraph.Main.IsMinimumImperfect G) :
    ¬ StrongPerfectGraph.Main.IsProperTwoJoin G :=
  MI3.main_thm G hG
