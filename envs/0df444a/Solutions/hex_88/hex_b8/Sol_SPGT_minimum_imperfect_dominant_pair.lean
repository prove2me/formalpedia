-- Prove2me | solution 1 for SPGT.minimum_imperfect_dominant_pair
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:37:28.42814+00:00
-- url     : https://prove2.me/submissions/677d7b27-d9e0-460c-82e6-b0c0e2f3e927

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_34.hex_b0.Def_StrongPerfectGraph_Main_IsPerfect
import Definitions.hex_44.hex_1a.Def_StrongPerfectGraph_Main_IsBasic
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_87.hex_da.Def_StrongPerfectGraph_Main_IsMinimumImperfect
import Definitions.hex_33.hex_51.Def_StrongPerfectGraph_Main_IsInducedPath
import Definitions.hex_c3.hex_6e.Def_PerfectLib_Gasparian
import Theorems.hex_1a.hex_cc.Thm_PerfectGraph_gasparian
import Theorems.hex_33.hex_94.Thm_PerfectGraph_card_le_of_isColOn
import Theorems.hex_e3.hex_52.Thm_PerfectGraph_chromaticNumber_eq_iff_isColOn
import Theorems.hex_ee.hex_e6.Thm_PerfectGraph_card_le_cliqueNum_induce
import Theorems.hex_1c.hex_4f.Thm_PerfectGraph_cliqueNum_induce_mono
import Theorems.hex_5e.hex_b9.Thm_PerfectGraph_exists_clique_card_eq_cliqueNum_induce
import Theorems.hex_55.hex_55.Thm_PerfectGraph_indepNum_induce_eq
import Theorems.hex_de.hex_e7.Thm_StrongPerfectGraph_Main_complement_perfect

open StrongPerfectGraph.Main PerfectGraph SPGT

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

/-- Berge graphs with fewer vertices than a minimum imperfect graph are `χ = ω`. -/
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

namespace MI1

theorem walk_shortcut {W : Type*} (B : SimpleGraph W) {u v : W} (w : B.Walk u v)
    (hw : w.length = B.dist u v) (i j : ℕ) (hij : i + 2 ≤ j) (hj : j ≤ w.length) :
    ¬ B.Adj (w.getVert i) (w.getVert j) := by
  intro h
  have := B.dist_le ((w.take i).append (SimpleGraph.Walk.cons h (w.drop j)))
  simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
    SimpleGraph.Walk.take_length, SimpleGraph.Walk.drop_length] at this
  omega

theorem path_of_reach {V : Type*} (H : SimpleGraph V) (X : Set V) {u v : V} (hu : u ∈ X)
    (hv : v ∈ X) (hr : (H.induce X).Reachable ⟨u, hu⟩ ⟨v, hv⟩) :
    ∃ p : List V, IsInducedPath H p ∧ p.head? = some u ∧ p.getLast? = some v ∧
      ∀ z ∈ p, z ∈ X := by
  obtain ⟨w, hw⟩ := hr.exists_walk_length_eq_dist
  have hlen : (w.support.map Subtype.val).length = w.length + 1 := by simp
  have hget : ∀ (i : ℕ) (hi : i < (w.support.map Subtype.val).length),
      (w.support.map Subtype.val)[i] = (w.getVert i).val := by
    intro i hi
    rw [List.getElem_map, SimpleGraph.Walk.getVert_eq_support_getElem w (by omega)]
  refine ⟨w.support.map Subtype.val, ⟨List.ne_nil_of_length_pos (by rw [hlen]; omega), ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact List.Nodup.map Subtype.val_injective (w.isPath_of_length_eq_dist hw).support_nodup
  · intro i j
    simp only [List.get_eq_getElem]
    rw [hget i.1 i.2, hget j.1 j.2]
    have hi : i.1 < w.length + 1 := hlen ▸ i.2
    have hj : j.1 < w.length + 1 := hlen ▸ j.2
    constructor
    · intro hadj
      have hadj' : (H.induce X).Adj (w.getVert i.1) (w.getVert j.1) := hadj
      by_contra hne
      push Not at hne
      rcases lt_trichotomy i.1 j.1 with h | h | h
      · exact walk_shortcut _ w hw i.1 j.1 (by omega) (by omega) hadj'
      · rw [h] at hadj'; exact (H.induce X).irrefl hadj'
      · exact walk_shortcut _ w hw j.1 i.1 (by omega) (by omega) hadj'.symm
    · rintro (h | h)
      · have := w.adj_getVert_succ (i := i.1) (by omega)
        rw [h] at this; exact this
      · have := w.adj_getVert_succ (i := j.1) (by omega)
        rw [h] at this; exact this.symm
  · cases w <;> simp
  · rw [List.getLast?_eq_getElem?, hlen]
    simp only [Nat.add_sub_cancel]
    rw [List.getElem?_eq_getElem (by omega), hget _ (by omega)]
    simp
  · intro z hz
    simp only [List.mem_map] at hz
    obtain ⟨a, _, rfl⟩ := hz
    exact a.2

/-- Along an induced path whose vertices are properly 2-coloured with colours in `{a, b}`,
colours alternate. -/
theorem alternate {V : Type*} (H : SimpleGraph V) (col : V → ℕ) (a b : ℕ)
    (p : List V) (hp : IsInducedPath H p)
    (hab : ∀ z ∈ p, col z = a ∨ col z = b)
    (hcol : ∀ u ∈ p, ∀ v ∈ p, H.Adj u v → col u ≠ col v) :
    ∀ (i : ℕ) (hi : i < p.length), (col p[i] = col (p[0]'(by omega)) ↔ Even i) := by
  intro i
  induction i with
  | zero => intro hi; simp
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    have hadj : H.Adj p[i] p[i+1] := by
      have := (hp.2.2 ⟨i, by omega⟩ ⟨i+1, by omega⟩).2 (Or.inl rfl)
      simpa using this
    have hne := hcol _ (List.getElem_mem _) _ (List.getElem_mem _) hadj
    have m0 := hab _ (List.getElem_mem (h := (by omega : 0 < p.length)))
    have mi := hab _ (List.getElem_mem (h := (by omega : i < p.length)))
    have mi1 := hab _ (List.getElem_mem (h := hi))
    rw [Nat.even_add_one, ← h1]
    omega

theorem kempe {V : Type*} (H : SimpleGraph V) (S : Set V) (col : V → ℕ)
    (hcol : ∀ u ∈ S, ∀ v ∈ S, H.Adj u v → col u ≠ col v) (a b : ℕ) (hab : a ≠ b)
    (x y : V) (hx : x ∈ S) (hy : y ∈ S) (hcx : col x = a) (hcy : col y = a ∨ col y = b) :
    (∃ p : List V, IsInducedPath H p ∧ p.head? = some x ∧ p.getLast? = some y ∧
        (Even (p.length - 1) ↔ col y = a)) ∨
    (∃ col' : V → ℕ, (∀ u ∈ S, ∀ v ∈ S, H.Adj u v → col' u ≠ col' v) ∧
        (∀ v, col' v = col v ∨ col' v = a ∨ col' v = b) ∧ col' x = b ∧ col' y = col y) := by
  classical
  set X : Set V := {z | z ∈ S ∧ (col z = a ∨ col z = b)} with hXdef
  have hxX : x ∈ X := ⟨hx, Or.inl hcx⟩
  have hyX : y ∈ X := ⟨hy, hcy⟩
  by_cases hr : (H.induce X).Reachable ⟨x, hxX⟩ ⟨y, hyX⟩
  · left
    obtain ⟨p, hp, hh, hl, hmem⟩ := path_of_reach H X hxX hyX hr
    refine ⟨p, hp, hh, hl, ?_⟩
    have hne : p ≠ [] := hp.1
    have hpos : 0 < p.length := List.length_pos_iff.mpr hne
    have h0 : p[0] = x := by
      rw [List.head?_eq_getElem?] at hh
      rw [List.getElem?_eq_getElem hpos] at hh
      exact Option.some.inj hh
    have hL : p[p.length - 1] = y := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hl
      exact Option.some.inj hl
    have := alternate H col a b p hp (fun z hz => (hmem z hz).2)
      (fun u hu v hv h => hcol u (hmem u hu).1 v (hmem v hv).1 h) (p.length - 1) (by omega)
    rw [hL, h0, hcx] at this
    exact this.symm
  · right
    let comp : V → Prop := fun z => ∃ hz : z ∈ X, (H.induce X).Reachable ⟨x, hxX⟩ ⟨z, hz⟩
    let col' : V → ℕ := fun z => if comp z then (if col z = a then b else a) else col z
    have hcx' : comp x := ⟨hxX, SimpleGraph.Reachable.refl _⟩
    have hcy' : ¬ comp y := fun ⟨_, h⟩ => hr h
    have hext : ∀ u v, comp u → v ∈ S → H.Adj u v → (col v = a ∨ col v = b) → comp v := by
      rintro u v ⟨hu, hru⟩ hv huv hcv
      exact ⟨⟨hv, hcv⟩, hru.trans (SimpleGraph.Adj.reachable (by exact huv))⟩
    refine ⟨col', ?_, ?_, ?_, ?_⟩
    · intro u hu v hv huv
      have hne := hcol u hu v hv huv
      by_cases cu : comp u <;> by_cases cv : comp v
      · have mu := cu.1.2; have mv := cv.1.2
        simp only [col', cu, cv, if_true]
        split_ifs <;> omega
      · have mu := cu.1.2
        have : ¬ (col v = a ∨ col v = b) := fun h => cv (hext u v cu hv huv h)
        simp only [col', cu, cv, if_true, if_false]
        split_ifs <;> omega
      · have mv := cv.1.2
        have : ¬ (col u = a ∨ col u = b) := fun h => cu (hext v u cv hu huv.symm h)
        simp only [col', cu, cv, if_true, if_false]
        split_ifs <;> omega
      · simp only [col', cu, cv, if_false]; exact hne
    · intro v
      simp only [col']
      split_ifs <;> simp
    · simp only [col', hcx', if_true, hcx]
    · simp only [col', hcy', if_false]

end MI1

namespace MI1

theorem minimp_col {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsMinimumImperfect G) :
    (∀ S : Finset V, S ≠ Finset.univ → IsColOn G S (G.induce (S : Set V)).cliqueNum) ∧
    ¬ IsColOn G Finset.univ (G.induce ((Finset.univ : Finset V) : Set V)).cliqueNum := by
  obtain ⟨h1, h2⟩ := minimum_imperfect_chi' G hG
  refine ⟨fun S hS => (chromaticNumber_eq_iff_isColOn G S).1 (h1 _ ?_), fun h => h2 ?_⟩
  · intro h; apply hS; ext z; simp only [Finset.mem_univ, iff_true]
    have : z ∈ (S : Set V) := by rw [h]; trivial
    exact this
  · have := (chromaticNumber_eq_iff_isColOn G Finset.univ).2 h
    rw [show ((Finset.univ : Finset V) : Set V) = Set.univ from Finset.coe_univ] at this
    let i := SimpleGraph.induceUnivIso G
    rw [chromaticNumber_eq_of_iso i, cliqueNum_eq_of_iso i] at this
    exact this

theorem clique_hits {V : Type*} [DecidableEq V] (G : SimpleGraph V) (S K : Finset V)
    (hKS : K ⊆ S) (hK : G.IsClique (K : Set V)) (col : V → ℕ)
    (hcol : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → col u ≠ col v) (k : ℕ)
    (hlt : ∀ u ∈ S, col u < k) (hk : k ≤ K.card) (c0 : ℕ) (hc0 : c0 < k) :
    ∃ z ∈ K, col z = c0 := by
  by_contra h
  push Not at h
  have hinj : Set.InjOn col (K : Set V) := by
    intro u hu w hw huw
    by_contra hne
    exact hcol u (hKS hu) w (hKS hw) (hK hu hw hne) huw
  have hsub : K.image col ⊆ (Finset.range k).erase c0 := by
    intro t ht
    simp only [Finset.mem_image] at ht
    obtain ⟨z, hz, rfl⟩ := ht
    simp only [Finset.mem_erase, Finset.mem_range]
    exact ⟨h z hz, hlt z (hKS hz)⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem (by simpa using hc0),
    Finset.card_range] at this
  omega

end MI1

namespace MI1

theorem mod_cases' (a m : ℕ) (h : a < 2 * m) :
    (a < m ∧ a % m = a) ∨ (m ≤ a ∧ a % m = a - m) := by
  by_cases h' : a < m
  · exact Or.inl ⟨h', Nat.mod_eq_of_lt h'⟩
  · right; refine ⟨by omega, ?_⟩
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem hole_adj {V : Type*} {H : SimpleGraph V} {C : List V} (hC : IsHole H C) (i j : ℕ)
    (hi : i < C.length) (hj : j < C.length) :
    H.Adj C[i] C[j] ↔ ((i + 1) % C.length = j ∨ (j + 1) % C.length = i) := by
  have := hC.2.2 ⟨i, hi⟩ ⟨j, hj⟩
  simpa using this

theorem path_adj {V : Type*} {H : SimpleGraph V} {p : List V} (hp : IsInducedPath H p)
    (i j : ℕ) (hi : i < p.length) (hj : j < p.length) :
    H.Adj p[i] p[j] ↔ (i + 1 = j ∨ j + 1 = i) := by
  have := hp.2.2 ⟨i, hi⟩ ⟨j, hj⟩
  simpa using this

theorem hole_transfer {V : Type*} {H1 H2 : SimpleGraph V} {C : List V} (hC : IsHole H1 C)
    (h : ∀ u ∈ C, ∀ v ∈ C, (H1.Adj u v ↔ H2.Adj u v)) : IsHole H2 C :=
  ⟨hC.1, hC.2.1, fun i j => (h _ (List.get_mem _ _) _ (List.get_mem _ _)).symm.trans (hC.2.2 i j)⟩

theorem arc_path {V : Type*} {H : SimpleGraph V} {C : List V} (hC : IsHole H C) (i0 d : ℕ)
    (hi0 : i0 < C.length) (hd : d + 2 ≤ C.length) :
    ∃ L : List V, IsInducedPath H L ∧ L.length = d + 1 ∧ L.head? = some C[i0] ∧
      L.getLast? = some (C[(i0 + d) % C.length]'(Nat.mod_lt _ (by omega))) := by
  have hm0 : 0 < C.length := by omega
  let f : ℕ → V := fun k => C[(i0 + k) % C.length]'(Nat.mod_lt _ hm0)
  have hf : ∀ k l, k ≤ d → l ≤ d → (H.Adj (f k) (f l) ↔ (k + 1 = l ∨ l + 1 = k)) := by
    intro k l hk hl
    simp only [f]
    rw [hole_adj hC]
    have hA := mod_cases' (i0 + k) C.length (by omega)
    have hB := mod_cases' (i0 + l) C.length (by omega)
    have hA' := mod_cases' ((i0 + k) % C.length + 1) C.length
      (by have := Nat.mod_lt (i0 + k) hm0; omega)
    have hB' := mod_cases' ((i0 + l) % C.length + 1) C.length
      (by have := Nat.mod_lt (i0 + l) hm0; omega)
    constructor <;> intro h <;>
      rcases hA with ⟨_, hA⟩ | ⟨_, hA⟩ <;> rcases hB with ⟨_, hB⟩ | ⟨_, hB⟩ <;>
      rcases hA' with ⟨_, hA'⟩ | ⟨_, hA'⟩ <;> rcases hB' with ⟨_, hB'⟩ | ⟨_, hB'⟩ <;> omega
  refine ⟨(List.range (d + 1)).map f, ⟨by simp, ?_, ?_⟩, by simp, ?_, ?_⟩
  · rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro k hk l hl hkl
    simp only [List.mem_range] at hk hl
    have := (List.Nodup.getElem_inj_iff hC.2.1).1 hkl
    have hA := mod_cases' (i0 + k) C.length (by omega)
    have hB := mod_cases' (i0 + l) C.length (by omega)
    rcases hA with ⟨_, hA⟩ | ⟨_, hA⟩ <;> rcases hB with ⟨_, hB⟩ | ⟨_, hB⟩ <;> omega
  · intro a b
    have ha := a.2; have hb := b.2
    simp only [List.length_map, List.length_range] at ha hb
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range]
    exact hf a.1 b.1 (by omega) (by omega)
  · simp only [List.head?_map]
    simp only [f]
    simp only [Option.map_eq_some_iff]
    refine ⟨0, by simp [List.head?_range], by simp [Nat.mod_eq_of_lt hi0]⟩
  · rw [List.getLast?_eq_getElem?]
    simp [f]

/-- Arithmetic: two non-consecutive positions on an odd cycle are joined by an arc of even
length at least two. -/
theorem even_arc_aux (m i j : ℕ) (hm : 5 ≤ m) (hodd : m % 2 = 1) (hij : i < j) (hj : j < m)
    (h1 : (i + 1) % m ≠ j) (h2 : (j + 1) % m ≠ i) :
    ∃ d, d % 2 = 0 ∧ 2 ≤ d ∧ d + 2 ≤ m ∧ ((i + d) % m = j ∨ (j + d) % m = i) := by
  have hA := mod_cases' (i + 1) m (by omega)
  have hB := mod_cases' (j + 1) m (by omega)
  have hA2 : (i + 1) ≠ j := by
    rcases hA with ⟨_, hA⟩ | ⟨_, hA⟩ <;> omega
  have hB2 : ¬ (j + 1 = m ∧ i = 0) := by
    rcases hB with ⟨_, hB⟩ | ⟨_, hB⟩ <;> omega
  by_cases hp : (j - i) % 2 = 0
  · refine ⟨j - i, hp, by omega, by omega, Or.inl ?_⟩
    rw [show i + (j - i) = j by omega, Nat.mod_eq_of_lt hj]
  · refine ⟨m - (j - i), by omega, by omega, by omega, Or.inr ?_⟩
    rw [show j + (m - (j - i)) = i + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem even_arc (m i j : ℕ) (hm : 5 ≤ m) (hodd : m % 2 = 1) (hne : i ≠ j) (hi : i < m)
    (hj : j < m) (h1 : (i + 1) % m ≠ j) (h2 : (j + 1) % m ≠ i) :
    ∃ d, d % 2 = 0 ∧ 2 ≤ d ∧ d + 2 ≤ m ∧ ((i + d) % m = j ∨ (j + d) % m = i) := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact even_arc_aux m i j hm hodd h hj h1 h2
  · obtain ⟨d, a, b, c, e⟩ := even_arc_aux m j i hm hodd h hi h2 h1
    exact ⟨d, a, b, c, e.symm⟩

section
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) (x y : V)

theorem dom_adj_compl (u v : V) :
    (G ⊔ SimpleGraph.edge x y)ᶜ.Adj u v ↔
      u ≠ v ∧ ¬ G.Adj u v ∧ ¬ ((u = x ∧ v = y) ∨ (u = y ∧ v = x)) := by
  simp only [SimpleGraph.compl_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]
  tauto

theorem dom_adj (u v : V) :
    (G ⊔ SimpleGraph.edge x y).Adj u v ↔
      G.Adj u v ∨ (((u = x ∧ v = y) ∨ (u = y ∧ v = x)) ∧ u ≠ v) := by
  simp only [SimpleGraph.sup_adj, SimpleGraph.edge_adj]

/-- An induced path of even length between `x` and `y` in the complement of `G + xy`
is impossible: it yields either a common non-neighbour of `x, y` or an odd antihole of `G`. -/
theorem evenpath (hdom : IsDominantPair G x y)
    (hB : ∀ c : List V, IsHole Gᶜ c → Even c.length) (p : List V)
    (hp : IsInducedPath (G ⊔ SimpleGraph.edge x y)ᶜ p) (a b : V)
    (hab : (a = x ∧ b = y) ∨ (a = y ∧ b = x))
    (hh : p.head? = some a) (hl : p.getLast? = some b)
    (hev : Even (p.length - 1)) : False := by
  obtain ⟨hxy, hn, hd⟩ := hdom
  have hpos : 0 < p.length := List.length_pos_iff.2 hp.1
  have h0 : p[0] = a := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hpos] at hh
    exact Option.some.inj hh
  have hL : p[p.length - 1] = b := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hl
    exact Option.some.inj hl
  have hab' : a ≠ b := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hxy; exact hxy.symm]
  have hnab : ¬ G.Adj a b := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hn; exact fun h => hn h.symm]
  have hnd := hp.2.1
  rw [Nat.even_iff] at hev
  have hL2 : 2 ≤ p.length := by
    by_contra h
    have : p.length = 1 := by omega
    have : p[0] = p[p.length - 1] := by simp [this]
    exact hab' (h0 ▸ hL ▸ this)
  by_cases h3 : p.length = 3
  · have hz1 := (path_adj hp 0 1 (by omega) (by omega)).2 (Or.inl rfl)
    have hz2 := (path_adj hp 1 2 (by omega) (by omega)).2 (Or.inl rfl)
    have hb2 : p[2] = b := by simp only [h3] at hL; exact hL
    rw [h0, dom_adj_compl] at hz1
    rw [hb2, dom_adj_compl] at hz2
    obtain ⟨hz1a, hz1b, -⟩ := hz1
    obtain ⟨hz2a, hz2b, -⟩ := hz2
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hd p[1] hz1a.symm hz2a with h | h
      · exact hz1b h.symm
      · exact hz2b h
    · rcases hd p[1] hz2a hz1a.symm with h | h
      · exact hz2b h
      · exact hz1b h.symm
  · -- p together with the edge `ab` of `Gᶜ` is an odd hole of `Gᶜ`
    have hidx : ∀ k (hk : k < p.length), (p[k] = a ∨ p[k] = b) → k = 0 ∨ k = p.length - 1 := by
      intro k hk h
      rcases h with h | h
      · left; rw [← h0] at h; exact (List.Nodup.getElem_inj_iff hnd).1 h
      · right; rw [← hL] at h; exact (List.Nodup.getElem_inj_iff hnd).1 h
    have hhole : IsHole Gᶜ p := by
      refine ⟨by omega, hnd, ?_⟩
      intro i j
      have hi := i.2; have hj := j.2
      simp only [List.get_eq_getElem]
      by_cases hij : (i.1 = 0 ∧ j.1 = p.length - 1) ∨ (i.1 = p.length - 1 ∧ j.1 = 0)
      · have hmod : (p.length - 1 + 1) % p.length = 0 := by
          rw [show p.length - 1 + 1 = p.length by omega, Nat.mod_self]
        rcases hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have e1 : p[i.1] = a := by simp only [h1]; exact h0
          have e2 : p[j.1] = b := by simp only [h2]; exact hL
          rw [e1, e2, SimpleGraph.compl_adj]
          refine ⟨fun _ => Or.inr (by rw [h1, h2, hmod]), fun _ => ⟨hab', hnab⟩⟩
        · have e1 : p[i.1] = b := by simp only [h1]; exact hL
          have e2 : p[j.1] = a := by simp only [h2]; exact h0
          rw [e1, e2, SimpleGraph.compl_adj]
          refine ⟨fun _ => Or.inl (by rw [h1, h2, hmod]), fun _ => ⟨hab'.symm, fun h => hnab h.symm⟩⟩
      · have hnp : ¬ ((p[i.1] = x ∧ p[j.1] = y) ∨ (p[i.1] = y ∧ p[j.1] = x)) := by
          intro h
          have hi' := hidx i.1 hi (by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto)
          have hj' := hidx j.1 hj (by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto)
          have hne : p[i.1] ≠ p[j.1] := by
            rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> [exact hxy; exact hxy.symm]
          have hne' : i.1 ≠ j.1 := fun h => hne (by simp only [h])
          omega
        have key := path_adj hp i.1 j.1 hi hj
        rw [dom_adj_compl] at key
        rw [SimpleGraph.compl_adj]
        have hA := mod_cases' (i.1 + 1) p.length (by omega)
        have hB := mod_cases' (j.1 + 1) p.length (by omega)
        constructor
        · intro h
          have := key.1 ⟨h.1, h.2, hnp⟩
          rcases hA with ⟨_, hA⟩ | ⟨_, hA⟩ <;> rcases hB with ⟨_, hB⟩ | ⟨_, hB⟩ <;> omega
        · intro h
          have h' : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := by
            rcases hA with ⟨_, hA⟩ | ⟨_, hA⟩ <;> rcases hB with ⟨_, hB⟩ | ⟨_, hB⟩ <;> omega
          obtain ⟨k1, k2, -⟩ := key.2 h'
          exact ⟨k1, k2⟩
    have := hB p hhole
    rw [Nat.even_iff] at this
    omega

theorem dom_berge (hdom : IsDominantPair G x y) (hGB : IsBerge G) :
    IsBerge (G ⊔ SimpleGraph.edge x y) := by
  obtain ⟨hxy, hn, hd⟩ := hdom
  refine ⟨fun C hC => ?_, fun C hC => ?_⟩
  · by_contra hev
    rw [Nat.not_even_iff_odd, Nat.odd_iff] at hev
    have hm : 5 ≤ C.length := by have := hC.1; omega
    by_cases hxyC : x ∈ C ∧ y ∈ C
    · obtain ⟨hx, hy⟩ := hxyC
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hy
      have hadj : (G ⊔ SimpleGraph.edge C[i] C[j]).Adj C[i] C[j] :=
        (dom_adj G _ _ _ _).2 (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hxy⟩)
      rw [hole_adj hC] at hadj
      -- a vertex at distance ≥ 2 from both ends of the edge
      have key : ∀ i0 j0 (hi0 : i0 < C.length) (hj0 : j0 < C.length), (i0 + 1) % C.length = j0 →
          ((C[i0] = C[i] ∧ C[j0] = C[j]) ∨ (C[i0] = C[j] ∧ C[j0] = C[i])) → False := by
        intro i0 j0 hi0 hj0 hij0 hends
        have hm0 : 0 < C.length := by omega
        set k := (i0 + 3) % C.length with hk
        have hkl : k < C.length := Nat.mod_lt _ hm0
        have hA := mod_cases' (i0 + 1) C.length (by omega)
        have hB := mod_cases' (i0 + 3) C.length (by omega)
        have hC1 := mod_cases' (k + 1) C.length (by omega)
        have hC2 := mod_cases' (j0 + 1) C.length (by omega)
        have n1 : ¬ (G ⊔ SimpleGraph.edge C[i] C[j]).Adj C[k] C[i0] := by
          rw [hole_adj hC]
          rcases hA with ⟨_, hA⟩ | ⟨_, hA⟩ <;> rcases hB with ⟨_, hB⟩ | ⟨_, hB⟩ <;>
            rcases hC1 with ⟨_, hC1⟩ | ⟨_, hC1⟩ <;> rcases hC2 with ⟨_, hC2⟩ | ⟨_, hC2⟩ <;> omega
        have n2 : ¬ (G ⊔ SimpleGraph.edge C[i] C[j]).Adj C[k] C[j0] := by
          rw [hole_adj hC]
          rcases hA with ⟨_, hA⟩ | ⟨_, hA⟩ <;> rcases hB with ⟨_, hB⟩ | ⟨_, hB⟩ <;>
            rcases hC1 with ⟨_, hC1⟩ | ⟨_, hC1⟩ <;> rcases hC2 with ⟨_, hC2⟩ | ⟨_, hC2⟩ <;> omega
        have d1 : C[k] ≠ C[i0] := by
          rw [Ne, List.Nodup.getElem_inj_iff hC.2.1]
          rcases hA with ⟨_, hA⟩ | ⟨_, hA⟩ <;> rcases hB with ⟨_, hB⟩ | ⟨_, hB⟩ <;> omega
        have d2 : C[k] ≠ C[j0] := by
          rw [Ne, List.Nodup.getElem_inj_iff hC.2.1]
          rcases hA with ⟨_, hA⟩ | ⟨_, hA⟩ <;> rcases hB with ⟨_, hB⟩ | ⟨_, hB⟩ <;> omega
        have g1 : ¬ G.Adj C[k] C[i0] := fun h => n1 ((dom_adj G _ _ _ _).2 (Or.inl h))
        have g2 : ¬ G.Adj C[k] C[j0] := fun h => n2 ((dom_adj G _ _ _ _).2 (Or.inl h))
        rcases hends with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · rw [e1] at d1 g1; rw [e2] at d2 g2
          rcases hd C[k] d1 d2 with h | h <;> [exact g1 h; exact g2 h]
        · rw [e1] at d1 g1; rw [e2] at d2 g2
          rcases hd C[k] d2 d1 with h | h <;> [exact g2 h; exact g1 h]
      rcases hadj with h | h
      · exact key i j hi hj h (Or.inl ⟨rfl, rfl⟩)
      · exact key j i hj hi h (Or.inr ⟨rfl, rfl⟩)
    · have hC' : IsHole G C := by
        refine hole_transfer hC (fun u hu v hv => ?_)
        rw [dom_adj]
        constructor
        · rintro (h | ⟨h | h, -⟩)
          · exact h
          · exact absurd ⟨h.1 ▸ hu, h.2 ▸ hv⟩ hxyC
          · exact absurd ⟨h.2 ▸ hv, h.1 ▸ hu⟩ hxyC
        · exact fun h => Or.inl h
      have := hGB.1 C hC'
      rw [Nat.even_iff] at this; omega
  · by_contra hev
    rw [Nat.not_even_iff_odd, Nat.odd_iff] at hev
    have hm : 5 ≤ C.length := by have := hC.1; omega
    by_cases hxyC : x ∈ C ∧ y ∈ C
    · obtain ⟨hx, hy⟩ := hxyC
      obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.1 hx
      obtain ⟨j, hj, hjy⟩ := List.mem_iff_getElem.1 hy
      have hnadj : ¬ (G ⊔ SimpleGraph.edge x y)ᶜ.Adj C[i] C[j] := by
        rw [hix, hjy, dom_adj_compl]; tauto
      rw [hole_adj hC] at hnadj
      have hne : i ≠ j := by
        intro h; subst h; exact hxy (hix.symm.trans hjy)
      obtain ⟨d, hd2, hd1, hdm, hdir⟩ := even_arc C.length i j hm hev hne hi hj
        (fun h => hnadj (Or.inl h)) (fun h => hnadj (Or.inr h))
      rcases hdir with h | h
      · obtain ⟨L, hL, hLl, hLh, hLl'⟩ := arc_path hC i d hi hdm
        simp only [h] at hLl'
        rw [hix] at hLh; rw [hjy] at hLl'
        exact evenpath G x y ⟨hxy, hn, hd⟩ hGB.2 L hL x y (Or.inl ⟨rfl, rfl⟩) hLh hLl'
          (by rw [hLl, Nat.even_iff]; omega)
      · obtain ⟨L, hL, hLl, hLh, hLl'⟩ := arc_path hC j d hj hdm
        simp only [h] at hLl'
        rw [hjy] at hLh; rw [hix] at hLl'
        exact evenpath G x y ⟨hxy, hn, hd⟩ hGB.2 L hL y x (Or.inr ⟨rfl, rfl⟩) hLh hLl'
          (by rw [hLl, Nat.even_iff]; omega)
    · have hC' : IsHole Gᶜ C := by
        refine hole_transfer hC (fun u hu v hv => ?_)
        rw [dom_adj_compl, SimpleGraph.compl_adj]
        constructor
        · exact fun h => ⟨h.1, h.2.1⟩
        · intro h
          refine ⟨h.1, h.2, ?_⟩
          rintro (h' | h')
          · exact hxyC ⟨h'.1 ▸ hu, h'.2 ▸ hv⟩
          · exact hxyC ⟨h'.2 ▸ hv, h'.1 ▸ hu⟩
      have := hGB.2 C hC'
      rw [Nat.even_iff] at this; omega

end

theorem compl_minimp {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsMinimumImperfect G) : IsMinimumImperfect Gᶜ := by
  refine ⟨⟨hG.1.2, by simpa [compl_compl] using hG.1.1⟩, fun h => hG.2.1 ?_, ?_⟩
  · simpa [compl_compl] using complement_perfect Gᶜ h
  · intro n hn H hH
    exact hG.2.2 n (by simpa using hn) H hH

theorem dom_not_perfect {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsMinimumImperfect G) (x y : V) (hdom : IsDominantPair G x y) :
    ¬ IsPerfect (G ⊔ SimpleGraph.edge x y) := by
  classical
  intro hperf
  obtain ⟨hxy, hn, hd⟩ := hdom
  have hHperf := complement_perfect _ hperf
  set H := (G ⊔ SimpleGraph.edge x y)ᶜ with hHdef
  obtain ⟨-, hnot⟩ := minimp_col Gᶜ (compl_minimp G hG)
  set ωc := (Gᶜ.induce ((Finset.univ : Finset V) : Set V)).cliqueNum with hωc
  set ωH := (H.induce ((Finset.univ : Finset V) : Set V)).cliqueNum with hωH
  have hcolH : IsColOn H Finset.univ ωH :=
    (chromaticNumber_eq_iff_isColOn H Finset.univ).1 (hHperf _)
  have hle : ωH ≤ ωc := by
    obtain ⟨K, -, hK, hKc⟩ := exists_clique_card_eq_cliqueNum_induce H (Finset.univ : Finset V)
    have hK' : Gᶜ.IsClique (K : Set V) := by
      intro u hu v hv huv
      have := hK hu hv huv
      rw [hHdef, dom_adj_compl] at this
      rw [SimpleGraph.compl_adj]; exact ⟨this.1, this.2.1⟩
    have := card_le_cliqueNum_induce Gᶜ (Finset.subset_univ K) hK'
    omega
  have h2 : 2 ≤ ωc := by
    have hcl : Gᶜ.IsClique (({x, y} : Finset V) : Set V) := by
      rw [Finset.coe_pair]
      exact SimpleGraph.isClique_pair.2 (fun _ => by rw [SimpleGraph.compl_adj]; exact ⟨hxy, hn⟩)
    have := card_le_cliqueNum_induce Gᶜ (Finset.subset_univ _) hcl
    rwa [Finset.card_pair hxy] at this
  -- a proper colouring of `H` separating `x, y` is a proper colouring of `Gᶜ`
  have sep : ∀ col : V → ℕ, (∀ u v, H.Adj u v → col u ≠ col v) → col x ≠ col y →
      ∀ u v, Gᶜ.Adj u v → col u ≠ col v := by
    intro col hcol hxy' u v huv
    by_cases hp : (u = x ∧ v = y) ∨ (u = y ∧ v = x)
    · rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hxy'
      · exact fun h => hxy' h.symm
    · apply hcol
      rw [hHdef, dom_adj_compl]
      rw [SimpleGraph.compl_adj] at huv
      exact ⟨huv.1, huv.2, hp⟩
  obtain ⟨col, hlt, hcol⟩ := hcolH
  have hcol' : ∀ u v, H.Adj u v → col u ≠ col v :=
    fun u v h => hcol u (Finset.mem_univ _) v (Finset.mem_univ _) h
  by_cases hc : col x = col y
  · by_cases hlt' : ωH < ωc
    · apply hnot
      refine ⟨Function.update col y ωH, fun u _ => ?_, fun u _ v _ huv => ?_⟩
      · by_cases hu : u = y
        · subst hu; simp; omega
        · simp [hu]; have := hlt u (Finset.mem_univ _); omega
      · by_cases hu : u = y
        · subst hu
          have hv : v ≠ u := huv.ne.symm
          have := hlt v (Finset.mem_univ _)
          simp [hv]; omega
        · by_cases hv : v = y
          · subst hv
            have := hlt u (Finset.mem_univ _)
            simp [hu]; omega
          · simp only [Function.update_of_ne hu, Function.update_of_ne hv]
            apply hcol'
            rw [hHdef, dom_adj_compl]
            rw [SimpleGraph.compl_adj] at huv
            refine ⟨huv.1, huv.2, ?_⟩
            rintro (⟨-, h⟩ | ⟨h, -⟩)
            · exact hv h
            · exact hu h
    · have hωeq : ωH = ωc := by omega
      set a := col x with ha
      let b := if a = 0 then 1 else 0
      have hb : b ≠ a := by simp only [b]; split_ifs <;> omega
      have hbl : b < ωH := by simp only [b]; split_ifs <;> omega
      rcases kempe H Set.univ col (fun u _ v _ h => hcol' u v h) a b hb.symm x y trivial trivial
          rfl (Or.inl hc.symm) with ⟨p, hp, hh, hl, hev⟩ | ⟨col', hcol'', hval, hx', hy'⟩
      · exact evenpath G x y ⟨hxy, hn, hd⟩ hG.1.2 p hp x y (Or.inl ⟨rfl, rfl⟩) hh hl
          (hev.2 hc.symm)
      · apply hnot
        refine ⟨col', fun u _ => ?_, fun u _ v _ huv => ?_⟩
        · rcases hval u with h | h | h <;> rw [h]
          · have := hlt u (Finset.mem_univ _); omega
          · have := hlt x (Finset.mem_univ _); omega
          · omega
        · refine sep col' (fun u v h => hcol'' u trivial v trivial h) ?_ u v huv
          rw [hx', hy', ← hc]; exact hb
  · apply hnot
    refine ⟨col, fun u _ => ?_, fun u _ v _ huv => sep col hcol' hc u v huv⟩
    have := hlt u (Finset.mem_univ _); omega

end MI1

theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : IsMinimumImperfect G) (x y : V) (hxy : IsDominantPair G x y) :
    IsBerge (G ⊔ SimpleGraph.edge x y) ∧ ¬ IsPerfect (G ⊔ SimpleGraph.edge x y) :=
  ⟨MI1.dom_berge G x y hxy hG.1, MI1.dom_not_perfect G hG x y hxy⟩

