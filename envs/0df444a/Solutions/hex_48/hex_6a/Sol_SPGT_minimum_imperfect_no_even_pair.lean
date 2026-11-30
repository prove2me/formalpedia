-- Prove2me | solution 1 for SPGT.minimum_imperfect_no_even_pair
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:06:40.086203+00:00
-- url     : https://prove2.me/submissions/3bd2be00-5f9f-4632-bca2-0f9958f38483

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

theorem path4 {V : Type*} (G : SimpleGraph V) (p q r s : V) (hpq : G.Adj p q) (hqr : G.Adj q r)
    (hrs : G.Adj r s) (hpr : ¬ G.Adj p r) (hqs : ¬ G.Adj q s) (hps : ¬ G.Adj p s)
    (hps' : p ≠ s) : IsInducedPath G [p, q, r, s] := by
  have hpq' : p ≠ q := hpq.ne
  have hqr' : q ≠ r := hqr.ne
  have hrs' : r ≠ s := hrs.ne
  have hpr' : p ≠ r := fun h => by rw [h] at hps; exact hps hrs
  have hqs' : q ≠ s := fun h => by rw [← h] at hps; exact hps hpq
  have hrp : ¬ G.Adj r p := fun h => hpr h.symm
  have hsq : ¬ G.Adj s q := fun h => hqs h.symm
  have hsp : ¬ G.Adj s p := fun h => hps h.symm
  refine ⟨by simp, ?_, ?_⟩
  · simp [hpq', hqr', hrs', hpr', hqs', hps']
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [hpq, hqr, hrs, hpr, hqs, hps, hpq.symm, hqr.symm, hrs.symm, hrp, hsq, hsp]

/-- The graph obtained from `G` by contracting the nonadjacent pair `x, y`: vertex set
`V \ {y}`, with `x` playing the role of the merged vertex. -/
def contr {V : Type*} (G : SimpleGraph V) (x y : V) : SimpleGraph {v : V // v ≠ y} :=
  SimpleGraph.fromRel (fun u v => G.Adj u.1 v.1 ∨ (u.1 = x ∧ G.Adj y v.1))

theorem contr_adj {V : Type*} (G : SimpleGraph V) (x y : V) (u v : {v : V // v ≠ y}) :
    (contr G x y).Adj u v ↔ u ≠ v ∧ (G.Adj u.1 v.1 ∨ (u.1 = x ∧ G.Adj y v.1) ∨
      (v.1 = x ∧ G.Adj y u.1)) := by
  simp only [contr, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨h1, (h | h) | (h | h)⟩
    · exact ⟨h1, Or.inl h⟩
    · exact ⟨h1, Or.inr (Or.inl h)⟩
    · exact ⟨h1, Or.inl h.symm⟩
    · exact ⟨h1, Or.inr (Or.inr h)⟩
  · rintro ⟨h1, h | h | h⟩
    · exact ⟨h1, Or.inl (Or.inl h)⟩
    · exact ⟨h1, Or.inl (Or.inr h)⟩
    · exact ⟨h1, Or.inr (Or.inr h)⟩

section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (x y : V)

/-- The contraction map `V → V \ {y}` sending `y` to `x`. -/
def phi (hxy : x ≠ y) (u : V) : {v : V // v ≠ y} :=
  if h : u = y then ⟨x, hxy⟩ else ⟨u, h⟩

theorem phi_val (hxy : x ≠ y) (u : V) : (phi x y hxy u).1 = if u = y then x else u := by
  unfold phi; split_ifs <;> rfl

theorem adj_phi (hxy : x ≠ y) (hn : ¬ G.Adj x y) {u v : V} (h : G.Adj u v) :
    (contr G x y).Adj (phi x y hxy u) (phi x y hxy v) := by
  rw [contr_adj]
  have hne := h.ne
  by_cases hu : u = y
  · subst hu
    have hv : v ≠ u := hne.symm
    have hvx : v ≠ x := fun h' => hn (h' ▸ h.symm)
    refine ⟨fun h' => ?_, Or.inr (Or.inl ⟨?_, ?_⟩)⟩
    · have := congrArg Subtype.val h'
      rw [phi_val, phi_val] at this; simp [hv] at this; exact hvx this.symm
    · rw [phi_val]; simp
    · rw [phi_val]; simp [hv]; exact h
  by_cases hv : v = y
  · subst hv
    have hux : u ≠ x := fun h' => hn (h' ▸ h)
    refine ⟨fun h' => ?_, Or.inr (Or.inr ⟨?_, ?_⟩)⟩
    · have := congrArg Subtype.val h'
      rw [phi_val, phi_val] at this; simp [hu] at this; exact hux this
    · rw [phi_val]; simp
    · rw [phi_val]; simp [hu]; exact h.symm
  · refine ⟨fun h' => ?_, Or.inl ?_⟩
    · have := congrArg Subtype.val h'
      rw [phi_val, phi_val] at this; simp [hu, hv] at this; exact hne this
    · rw [phi_val, phi_val]; simp [hu, hv]; exact h

theorem clique_phi (hxy : x ≠ y) (hn : ¬ G.Adj x y) (K : Finset V) (hK : G.IsClique (K : Set V)) :
    (contr G x y).IsClique ((K.image (phi x y hxy) : Finset _) : Set _) ∧
      (K.image (phi x y hxy)).card = K.card := by
  constructor
  · intro a ha b hb hab
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at ha hb
    obtain ⟨u, hu, rfl⟩ := ha
    obtain ⟨v, hv, rfl⟩ := hb
    have : u ≠ v := fun h => hab (by rw [h])
    exact adj_phi G x y hxy hn (hK hu hv this)
  · apply Finset.card_image_of_injOn
    intro u hu v hv huv
    by_contra hne
    exact (contr G x y).irrefl (huv ▸ adj_phi G x y hxy hn (hK hu hv hne))

end

theorem indep_mono {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) (S : Finset W) :
    (H.induce (S : Set W)).indepNum ≤ (H.induce ((Finset.univ : Finset W) : Set W)).indepNum := by
  rw [indepNum_induce_eq, indepNum_induce_eq]
  exact cliqueNum_induce_mono Hᶜ (Finset.subset_univ S)

theorem no_even_pair {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : IsMinimumImperfect G) (x y : V) (hep : IsEvenPair G x y) : False := by
  classical
  obtain ⟨hxy, hn, hpaths⟩ := hep
  obtain ⟨hP, hnot⟩ := minimp_col G hG
  set G' := contr G x y with hG'
  let w : {v : V // v ≠ y} := ⟨x, hxy⟩
  have adj_of_ne : ∀ u v : {v : V // v ≠ y}, u.1 ≠ x → v.1 ≠ x → G'.Adj u v → G.Adj u.1 v.1 := by
    intro u v hu hv h
    rw [hG', contr_adj] at h
    rcases h with ⟨_, h | h | h⟩
    · exact h
    · exact absurd h.1 hu
    · exact absurd h.1 hv
  have adj_w : ∀ r : {v : V // v ≠ y}, r.1 ≠ x → G'.Adj w r → G.Adj x r.1 ∨ G.Adj y r.1 := by
    intro r hr h
    rw [hG', contr_adj] at h
    rcases h with ⟨_, h | h | h⟩
    · exact Or.inl h
    · exact Or.inr h.2
    · exact absurd h.1 hr
  set ω := (G.induce ((Finset.univ : Finset V) : Set V)).cliqueNum with hω
  set ω' := (G'.induce ((Finset.univ : Finset {v : V // v ≠ y}) : Set _)).cliqueNum with hω'
  -- ω ≤ ω'
  have hle1 : ω ≤ ω' := by
    obtain ⟨K, -, hK, hKc⟩ := exists_clique_card_eq_cliqueNum_induce G (Finset.univ : Finset V)
    obtain ⟨h1, h2⟩ := clique_phi G x y hxy hn K hK
    have := card_le_cliqueNum_induce G' (Finset.subset_univ _) h1
    omega
  -- ω' ≤ ω (uses the even pair: no odd path x - b - a - y)
  have hle2 : ω' ≤ ω := by
    obtain ⟨K', -, hK', hKc⟩ :=
      exists_clique_card_eq_cliqueNum_induce G' (Finset.univ : Finset {v : V // v ≠ y})
    have hval : ∀ u ∈ K', ∀ v ∈ K', u ≠ v → u.1 ≠ x → v.1 ≠ x → G.Adj u.1 v.1 :=
      fun u hu v hv huv hux hvx => adj_of_ne u v hux hvx (hK' hu hv huv)
    have hnotw : ∀ r ∈ K'.erase w, r.1 ≠ x := by
      intro r hr hrx
      exact (Finset.mem_erase.1 hr).1 (Subtype.ext hrx)
    let emb : {v : V // v ≠ y} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    by_cases hw : w ∈ K'
    · let R := K'.erase w
      have hRc : R.card + 1 = K'.card := Finset.card_erase_add_one hw
      have hRval : ∀ r ∈ R, ∀ r' ∈ R, r ≠ r' → G.Adj r.1 r'.1 := fun r hr r' hr' hne =>
        hval r (Finset.mem_of_mem_erase hr) r' (Finset.mem_of_mem_erase hr') hne
          (hnotw r hr) (hnotw r' hr')
      have hRw : ∀ r ∈ R, G.Adj x r.1 ∨ G.Adj y r.1 := fun r hr =>
        adj_w r (hnotw r hr) (hK' hw (Finset.mem_of_mem_erase hr)
          (fun h => (Finset.mem_erase.1 hr).1 h.symm))
      by_cases hX : ∀ r ∈ R, G.Adj x r.1
      · have hxn : x ∉ R.map emb := by
          simp only [Finset.mem_map]; rintro ⟨r, hr, hrx⟩; exact hnotw r hr hrx
        have hcl : G.IsClique ((insert x (R.map emb) : Finset V) : Set V) := by
          intro a ha b hb hab
          simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.coe_map, Set.mem_image,
            Finset.mem_coe] at ha hb
          rcases ha with rfl | ⟨r, hr, rfl⟩ <;> rcases hb with rfl | ⟨r', hr', rfl⟩
          · exact absurd rfl hab
          · exact hX r' hr'
          · exact (hX r hr).symm
          · exact hRval r hr r' hr' (fun h => hab (by rw [h]))
        have := card_le_cliqueNum_induce G (Finset.subset_univ _) hcl
        rw [Finset.card_insert_of_notMem hxn, Finset.card_map] at this
        omega
      by_cases hY : ∀ r ∈ R, G.Adj y r.1
      · have hyn : y ∉ R.map emb := by
          simp only [Finset.mem_map]; rintro ⟨r, hr, hry⟩; exact r.2 hry
        have hcl : G.IsClique ((insert y (R.map emb) : Finset V) : Set V) := by
          intro a ha b hb hab
          simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.coe_map, Set.mem_image,
            Finset.mem_coe] at ha hb
          rcases ha with rfl | ⟨r, hr, rfl⟩ <;> rcases hb with rfl | ⟨r', hr', rfl⟩
          · exact absurd rfl hab
          · exact hY r' hr'
          · exact (hY r hr).symm
          · exact hRval r hr r' hr' (fun h => hab (by rw [h]))
        have := card_le_cliqueNum_induce G (Finset.subset_univ _) hcl
        rw [Finset.card_insert_of_notMem hyn, Finset.card_map] at this
        omega
      exfalso
      push Not at hX hY
      obtain ⟨r1, hr1, hr1x⟩ := hX
      obtain ⟨r2, hr2, hr2y⟩ := hY
      have hr1y : G.Adj y r1.1 := (hRw r1 hr1).resolve_left hr1x
      have hr2x : G.Adj x r2.1 := (hRw r2 hr2).resolve_right hr2y
      have h12 : r1 ≠ r2 := fun h => hr1x (h ▸ hr2x)
      have hadj := hRval r2 hr2 r1 hr1 h12.symm
      have hp := path4 G x r2.1 r1.1 y hr2x hadj hr1y.symm hr1x (fun h => hr2y h.symm) hn hxy
      have := hpaths _ hp rfl rfl
      simp only [List.length_cons, List.length_nil] at this
      rw [Nat.even_iff] at this
      omega
    · have hcl : G.IsClique ((K'.map emb : Finset V) : Set V) := by
        intro a ha b hb hab
        simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at ha hb
        obtain ⟨u, hu, rfl⟩ := ha
        obtain ⟨v, hv, rfl⟩ := hb
        have hne : u ≠ v := fun h => hab (by rw [h])
        refine hval u hu v hv hne (fun h => hw ?_) (fun h => hw ?_)
        · have : u = w := Subtype.ext h
          exact this ▸ hu
        · have : v = w := Subtype.ext h
          exact this ▸ hv
      have := card_le_cliqueNum_induce G (Finset.subset_univ _) hcl
      rw [Finset.card_map] at this
      omega
  have hωeq : ω' = ω := le_antisymm hle2 hle1
  -- G' is not ω'-colourable
  have hnot' : ¬ IsColOn G' Finset.univ ω' := by
    rintro ⟨col', hlt, hcol⟩
    apply hnot
    refine ⟨fun u => col' (phi x y hxy u), fun u _ => ?_, fun u _ v _ huv => ?_⟩
    · exact lt_of_lt_of_le (hlt (phi x y hxy u) (Finset.mem_univ _)) hle2
    · exact hcol _ (Finset.mem_univ _) _ (Finset.mem_univ _) (adj_phi G x y hxy hn huv)
  -- every proper subset of V' is colourable (Fonlupt–Uhry)
  have hmin' : ∀ T ⊂ (Finset.univ : Finset {v : V // v ≠ y}),
      IsColOn G' T (G'.induce (T : Set _)).cliqueNum := by
    intro T hT
    obtain ⟨t, -, htT⟩ := Finset.exists_of_ssubset hT
    let emb : {v : V // v ≠ y} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    -- transfer lemma
    have transfer : ∀ S : Finset V, (∀ s ∈ S, phi x y hxy s ∈ T) → (w ∈ T → y ∈ S) →
        (∀ u ∈ T, u.1 ∈ S) → ∀ col : V → ℕ,
        (∀ u ∈ S, ∀ v ∈ S, G.Adj u v → col u ≠ col v) →
        (∀ s ∈ S, col s < (G.induce (S : Set V)).cliqueNum) →
        (w ∈ T → col x = col y) → IsColOn G' T (G'.induce (T : Set _)).cliqueNum := by
      intro S hST hyS hTS col hcol hlt hxy'
      have hk : (G.induce (S : Set V)).cliqueNum ≤ (G'.induce (T : Set _)).cliqueNum := by
        obtain ⟨K, hKS, hK, hKc⟩ := exists_clique_card_eq_cliqueNum_induce G S
        obtain ⟨h1, h2⟩ := clique_phi G x y hxy hn K hK
        have hsub : K.image (phi x y hxy) ⊆ T := by
          intro z hz
          simp only [Finset.mem_image] at hz
          obtain ⟨s, hs, rfl⟩ := hz
          exact hST s (hKS hs)
        have := card_le_cliqueNum_induce G' hsub h1
        omega
      refine ⟨fun u => col u.1, fun u hu => ?_, fun u hu v hv huv => ?_⟩
      · show col u.1 < _
        exact lt_of_lt_of_le (hlt u.1 (hTS u hu)) hk
      · rw [hG', contr_adj] at huv
        rcases huv with ⟨_, h | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · exact hcol _ (hTS u hu) _ (hTS v hv) h
        · have huw : u = w := Subtype.ext h1
          have hwT : w ∈ T := huw ▸ hu
          show col u.1 ≠ col v.1
          rw [h1, hxy' hwT]
          exact hcol _ (hyS hwT) _ (hTS v hv) h2
        · have hvw : v = w := Subtype.ext h1
          have hwT : w ∈ T := hvw ▸ hv
          show col u.1 ≠ col v.1
          rw [h1, hxy' hwT]
          exact (hcol _ (hyS hwT) _ (hTS u hu) h2).symm
    by_cases hw : w ∈ T
    · let S : Finset V := insert y (T.map emb)
      have hS : S ≠ Finset.univ := by
        intro h
        have : t.1 ∈ S := by rw [h]; exact Finset.mem_univ _
        simp only [S, Finset.mem_insert, Finset.mem_map] at this
        rcases this with h' | ⟨u, hu, hut⟩
        · exact t.2 h'
        · exact htT (Subtype.ext hut ▸ hu)
      have hxS : x ∈ S := by
        simp only [S, Finset.mem_insert, Finset.mem_map]; exact Or.inr ⟨w, hw, rfl⟩
      have hyS : y ∈ S := Finset.mem_insert_self _ _
      have hST : ∀ s ∈ S, phi x y hxy s ∈ T := by
        intro s hs
        simp only [S, Finset.mem_insert, Finset.mem_map] at hs
        rcases hs with rfl | ⟨u, hu, rfl⟩
        · unfold phi; simpa using hw
        · have : phi x y hxy u.1 = u := by unfold phi; simp [u.2]
          show phi x y hxy u.1 ∈ T
          rw [this]; exact hu
      have hTS : ∀ u ∈ T, u.1 ∈ S := by
        intro u hu; simp only [S, Finset.mem_insert, Finset.mem_map]; exact Or.inr ⟨u, hu, rfl⟩
      obtain ⟨col, hlt, hcol⟩ := hP S hS
      by_cases hc : col x = col y
      · exact transfer S hST (fun _ => hyS) hTS col hcol hlt (fun _ => hc)
      · rcases kempe G (S : Set V) col hcol (col x) (col y) hc x y hxS hyS rfl (Or.inr rfl) with
          ⟨p, hp, hh, hl, hev⟩ | ⟨col', hcol', hval, hx', hy'⟩
        · exfalso
          have := hpaths p hp hh hl
          exact hc (hev.1 this).symm
        · refine transfer S hST (fun _ => hyS) hTS col' hcol' ?_ (fun _ => hx'.trans hy'.symm)
          intro s hs
          rcases hval s with h | h | h <;> rw [h]
          · exact hlt s hs
          · exact hlt x hxS
          · exact hlt y hyS
    · let S : Finset V := T.map emb
      have hS : S ≠ Finset.univ := by
        intro h
        have : t.1 ∈ S := by rw [h]; exact Finset.mem_univ _
        simp only [S, Finset.mem_map] at this
        obtain ⟨u, hu, hut⟩ := this
        exact htT (Subtype.ext hut ▸ hu)
      have hST : ∀ s ∈ S, phi x y hxy s ∈ T := by
        intro s hs
        simp only [S, Finset.mem_map] at hs
        obtain ⟨u, hu, rfl⟩ := hs
        have : phi x y hxy u.1 = u := by unfold phi; simp [u.2]
        show phi x y hxy u.1 ∈ T
        rw [this]; exact hu
      have hTS : ∀ u ∈ T, u.1 ∈ S := by
        intro u hu; simp only [S, Finset.mem_map]; exact ⟨u, hu, rfl⟩
      obtain ⟨col, hlt, hcol⟩ := hP S hS
      exact transfer S hST (fun h => absurd h hw) hTS col hcol hlt (fun h => absurd h hw)
  -- counting
  have hcardV' : Fintype.card {v : V // v ≠ y} + 1 = Fintype.card V := by
    rw [Fintype.card_subtype, Finset.filter_ne' Finset.univ y,
      Finset.card_erase_add_one (Finset.mem_univ y), Finset.card_univ]
  have hmin : ∀ T ⊂ (Finset.univ : Finset V), IsColOn G T (G.induce (T : Set V)).cliqueNum :=
    fun T hT => hP T (ne_of_lt hT)
  set α := (G.induce ((Finset.univ : Finset V) : Set V)).indepNum with hα
  set α' := (G'.induce ((Finset.univ : Finset {v : V // v ≠ y}) : Set _)).indepNum with hα'
  have gas : α * ω + 1 ≤ Fintype.card V := by
    have := gasparian G hnot hmin; rwa [Finset.card_univ] at this
  have gas' : α' * ω' + 1 ≤ Fintype.card {v : V // v ≠ y} := by
    have := gasparian G' hnot' hmin'; rwa [Finset.card_univ] at this
  have low : Fintype.card V - 1 ≤ α * ω := by
    have hs : Finset.univ.erase x ≠ Finset.univ := fun h => by
      have := Finset.mem_univ x; rw [← h] at this; simp at this
    have h1 := card_le_of_isColOn G (hP _ hs)
    rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ] at h1
    have h2 := indep_mono G (Finset.univ.erase x)
    have h3 := cliqueNum_induce_mono G (Finset.subset_univ (Finset.univ.erase x))
    exact h1.trans (Nat.mul_le_mul h2 h3)
  have low' : Fintype.card {v : V // v ≠ y} - 1 ≤ α' * ω' := by
    have hs : Finset.univ.erase w ⊂ Finset.univ :=
      Finset.erase_ssubset (Finset.mem_univ w)
    have h1 := card_le_of_isColOn G' (hmin' _ hs)
    rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ] at h1
    have h2 := indep_mono G' (Finset.univ.erase w)
    have h3 := cliqueNum_induce_mono G' (Finset.subset_univ (Finset.univ.erase w))
    exact h1.trans (Nat.mul_le_mul h2 h3)
  rw [hωeq] at gas' low'
  have hn2 : 2 ≤ Fintype.card V := by
    have := Finset.card_le_univ ({x, y} : Finset V)
    rw [Finset.card_pair hxy] at this; exact this
  generalize hA : α * ω = A at gas low
  generalize hB : α' * ω = B at gas' low'
  have heq : A = B + 1 := by omega
  have hω1 : ω ≤ 1 := by
    by_cases hαα : α ≤ α'
    · have := Nat.mul_le_mul_right ω hαα; omega
    · have h' : (α' + 1) * ω ≤ α * ω := Nat.mul_le_mul_right ω (by omega)
      rw [add_mul, one_mul] at h'
      omega
  -- then `G` has no edges and is `1`-colourable
  apply hnot
  have hnoedge : ∀ u v, ¬ G.Adj u v := by
    intro u v huv
    have hcl : G.IsClique (({u, v} : Finset V) : Set V) := by
      rw [Finset.coe_pair]; exact SimpleGraph.isClique_pair.2 (fun _ => huv)
    have := card_le_cliqueNum_induce G (Finset.subset_univ _) hcl
    rw [Finset.card_pair huv.ne] at this
    omega
  have hω0 : 1 ≤ ω := by
    have := card_le_cliqueNum_induce G (S := Finset.univ) (K := {x}) (by simp) (by simp)
    simpa using this
  exact ⟨fun _ => 0, fun _ _ => by show 0 < ω; omega, fun u _ v _ h => absurd h (hnoedge u v)⟩

end MI1

theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : IsMinimumImperfect G) (x y : V) : ¬ IsEvenPair G x y :=
  fun h => MI1.no_even_pair G hG x y h

