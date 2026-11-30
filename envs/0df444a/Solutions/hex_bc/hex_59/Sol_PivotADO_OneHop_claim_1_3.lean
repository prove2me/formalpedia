-- Prove2me | solution 1 for PivotADO.OneHop.claim_1_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:23:03.83005+00:00
-- url     : https://prove2.me/submissions/61b00d38-7fed-43e3-b852-ea41934c65c6

import Definitions.hex_58.hex_a7.Def_PivotADO_OneHop_Charging
import Theorems.hex_eb.hex_55.Thm_PivotADO_OneHop_lemma_6
import Theorems.hex_01.hex_5a.Thm_PivotADO_OneHop_claim_1_2

set_option autoImplicit false
open scoped Classical

namespace PivotADO.OneHop.SolC13

open PivotADO.OneHop

lemma edist_getVert_le {V : Type*} {G : SimpleGraph V} {a b : V} (p : G.Walk a b)
    {i j : ℕ} (hij : i ≤ j) :
    G.edist (p.getVert i) (p.getVert j) ≤ ((j - i : ℕ) : ℕ∞) := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have h1 : G.edist (p.getVert j) (p.getVert (j + 1)) ≤ 1 := by
      rcases lt_or_ge j p.length with h | h
      · exact SimpleGraph.edist_le_one_iff_adj_or_eq.2 (Or.inl (p.adj_getVert_succ h))
      · rw [p.getVert_of_length_le h, p.getVert_of_length_le (by omega)]; simp
    calc G.edist (p.getVert i) (p.getVert (j + 1))
        ≤ G.edist (p.getVert i) (p.getVert j) + G.edist (p.getVert j) (p.getVert (j + 1)) :=
          SimpleGraph.edist_triangle
      _ ≤ ((j - i : ℕ) : ℕ∞) + 1 := add_le_add ih h1
      _ = ((j + 1 - i : ℕ) : ℕ∞) := by
          rw [show j + 1 - i = (j - i) + 1 by omega]; push_cast; rfl

lemma edist_getVert_eq {V : Type*} {G : SimpleGraph V} {a b : V} (p : G.Walk a b)
    (hp : (p.length : ℕ∞) = G.edist a b) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    G.edist (p.getVert i) (p.getVert j) = ((j - i : ℕ) : ℕ∞) := by
  have h1 := edist_getVert_le p hij
  have h0 := edist_getVert_le p (Nat.zero_le i)
  have h2 := edist_getVert_le p hj
  rw [p.getVert_zero] at h0
  rw [p.getVert_length] at h2
  have htri : G.edist a b ≤ G.edist a (p.getVert i) + G.edist (p.getVert i) (p.getVert j)
      + G.edist (p.getVert j) b := by
    calc G.edist a b ≤ G.edist a (p.getVert i) + G.edist (p.getVert i) b :=
          SimpleGraph.edist_triangle
      _ ≤ G.edist a (p.getVert i) + (G.edist (p.getVert i) (p.getVert j)
            + G.edist (p.getVert j) b) := add_le_add le_rfl SimpleGraph.edist_triangle
      _ = _ := (add_assoc _ _ _).symm
  obtain ⟨x, hx⟩ : ∃ x : ℕ, G.edist (p.getVert i) (p.getVert j) = x :=
    ⟨_, (ENat.natCast_toNat (ne_top_of_le_ne_top (by simp) h1)).symm⟩
  obtain ⟨y, hy⟩ : ∃ y : ℕ, G.edist a (p.getVert i) = y :=
    ⟨_, (ENat.natCast_toNat (ne_top_of_le_ne_top (by simp) h0)).symm⟩
  obtain ⟨z, hz⟩ : ∃ z : ℕ, G.edist (p.getVert j) b = z :=
    ⟨_, (ENat.natCast_toNat (ne_top_of_le_ne_top (by simp) h2)).symm⟩
  rw [hx] at h1 htri ⊢; rw [hy] at h0 htri; rw [hz] at h2 htri
  rw [← hp] at htri
  norm_cast at h0 h1 h2 htri ⊢
  omega

lemma distance_le_weight {V : Type*} {G : SimpleGraph V} {r : ℕ} {k : ℝ}
    (O : Oracle G r k) (x y : V) : distance G x y ≤ O.storage.weight x y := by
  by_cases hxy : x = y
  · subst hxy; simp [distance, WeightedGraph.weight]
  · by_cases ha : O.storage.graph.Adj x y
    · exact O.dominates x y ha
    · simp [WeightedGraph.weight, hxy, ha]

lemma length_le {V : Type*} {G : SimpleGraph V} {r : ℕ} {k : ℝ} (hk : 1 ≤ k)
    (O : Oracle G r k) (P : PathSystem G) (c t : ℕ) (u v pu pv : V)
    (hna : NonAligned O P c t u v) (hre : Realizes O u v pu pv) (hpp : G.Reachable pu pv) :
    ((P.path pu pv hpp).length : ℝ) ≤ k * c := by
  have hlen := P.shortest pu pv hpp
  have h1 : distance G pu pv ≤ O.storage.weight pu pv := distance_le_weight O pu pv
  have h2 : O.storage.weight pu pv ≤ walkWeight O.storage u v pu pv := by
    unfold walkWeight; exact le_trans le_add_self le_self_add
  rw [hre.2.2] at h2
  have h3 := (O.bounds u v).2
  have hd : distance G u v = (c : ENNReal) := by simp [distance, hna.2.1]
  have hd2 : distance G pu pv = ((P.path pu pv hpp).length : ENNReal) := by
    simp [distance, ← hlen]
  have := h1.trans (h2.trans h3)
  rw [hd, hd2] at this
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast c,
    ← ENNReal.ofReal_mul (by linarith)] at this
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 this

def Tset {V : Type*} {G : SimpleGraph V} (P : PathSystem G) (t : ℕ) (a b x : V) : Prop :=
  G.edist a x = t ∧ ∃ h : G.Reachable b x, a ∈ (P.path b x h).support

lemma supp_transfer {V : Type*} {G : SimpleGraph V} (P : PathSystem G) (p1 p2 pu pv : V)
    (hW : G.Reachable p1 p2) (hpp : G.Reachable pu pv) (hep : s(p1, p2) = s(pu, pv)) (x : V)
    (hx : x ∈ (P.path pu pv hpp).support) : x ∈ (P.path p1 p2 hW).support := by
  rcases Sym2.eq_iff.1 hep with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · subst h1; subst h2; exact hx
  · subst h1; subst h2
    have := P.reverse p1 p2 hW
    rw [show (P.path p2 p1 hpp) = P.path p2 p1 hW.symm from rfl, this] at hx
    simpa using hx

lemma key {V : Type*} [Fintype V] (G : SimpleGraph V) (d g r : ℕ) (k : ℝ)
    (hd : G.IsRegularOfDegree d) (hg : G.egirth = (g : ℕ∞)) (hd3 : 3 ≤ d)
    (hr : 1 ≤ r) (hk : 1 ≤ k) (O : Oracle G r k) (P : PathSystem G)
    (hlarge : 2 * alignmentDepth d r + 1 ≤ pairDistance g k)
    (hct : pairDistance g k ≤ treeRadius g)
    (p1 p2 : V) (hW : G.Reachable p1 p2)
    (u v pu pv : V) (hna : NonAligned O P (pairDistance g k) (alignmentDepth d r) u v)
    (hre : Realizes O u v pu pv) (hep : s(p1, p2) = s(pu, pv)) :
    ∃ i j, i ≤ (P.path p1 p2 hW).length ∧ j ≤ (P.path p1 p2 hW).length ∧
      (i + (pairDistance g k - 2 * alignmentDepth d r) = j ∨
       j + (pairDistance g k - 2 * alignmentDepth d r) = i) ∧
      Tset P (alignmentDepth d r) ((P.path p1 p2 hW).getVert i)
        ((P.path p1 p2 hW).getVert j) u ∧
      Tset P (alignmentDepth d r) ((P.path p1 p2 hW).getVert j)
        ((P.path p1 p2 hW).getVert i) v := by
  obtain ⟨huv, hpp, -, -, hsub⟩ :=
    claim_1_2 G d g r k hd hg hd3 hr hk O P hlarge u v pu pv hna hre
  have L6 := lemma_6 G d g hd hg P
  have hsupp := supp_transfer P p1 p2 pu pv hW hpp hep
  set c := pairDistance g k with hc
  set t := alignmentDepth d r with ht
  have ht1 : 1 ≤ t := by simp [ht, alignmentDepth]
  set W := P.path p1 p2 hW with hWdef
  set π := P.path u v huv with hπdef
  have hπsh : (π.length : ℕ∞) = G.edist u v := P.shortest u v huv
  have hπlen : π.length = c := by
    have := hπsh; rw [hna.2.1] at this; exact_mod_cast this
  have hm1 : s(π.getVert t, π.getVert (t + 1)) ∈ middleEdges P c t u v huv := by
    unfold middleEdges
    rw [List.mem_iff_getElem]
    refine ⟨0, ?_, ?_⟩
    · simp [← hπdef, hπlen]; omega
    · simp only [List.getElem_take, List.getElem_drop, SimpleGraph.Walk.getElem_edges]
      simp [← hπdef]
  have hm2 : s(π.getVert (c - t - 1), π.getVert (c - t)) ∈ middleEdges P c t u v huv := by
    unfold middleEdges
    rw [List.mem_iff_getElem]
    refine ⟨c - 2 * t - 1, ?_, ?_⟩
    · simp [← hπdef, hπlen]; omega
    · simp only [List.getElem_take, List.getElem_drop, SimpleGraph.Walk.getElem_edges]
      rw [show t + (c - 2 * t - 1) = c - t - 1 by omega, show c - t - 1 + 1 = c - t by omega]
  have hqu : π.getVert t ∈ W.support :=
    hsupp _ ((P.path pu pv hpp).fst_mem_support_of_mem_edges (hsub _ hm1))
  have hqv : π.getVert (c - t) ∈ W.support :=
    hsupp _ ((P.path pu pv hpp).snd_mem_support_of_mem_edges (hsub _ hm2))
  obtain ⟨i, hi, hiL⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.1 hqu
  obtain ⟨j, hj, hjL⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.1 hqv
  have hqq : G.edist (π.getVert t) (π.getVert (c - t)) = ((c - t - t : ℕ) : ℕ∞) :=
    edist_getVert_eq π hπsh (by omega) (by omega)
  have hWsh : (W.length : ℕ∞) = G.edist p1 p2 := P.shortest p1 p2 hW
  have hij : i + (c - 2 * t) = j ∨ j + (c - 2 * t) = i := by
    rcases le_total i j with h | h
    · have := edist_getVert_eq W hWsh h hjL
      rw [hi, hj, hqq] at this
      left; norm_cast at this; omega
    · have := edist_getVert_eq W hWsh h hiL
      rw [hi, hj, SimpleGraph.edist_comm, hqq] at this
      right; norm_cast at this; omega
  refine ⟨i, j, hiL, hjL, hij, ?_, ?_⟩
  · rw [hi, hj]
    refine ⟨?_, ?_⟩
    · have := edist_getVert_eq π hπsh (Nat.zero_le t) (by omega)
      rw [SimpleGraph.Walk.getVert_zero] at this
      rw [SimpleGraph.edist_comm, this]; simp
    · have hedist : G.edist (π.getVert (c - t)) u = ((c - t : ℕ) : ℕ∞) := by
        have := edist_getVert_eq π hπsh (Nat.zero_le (c - t)) (by omega)
        rw [SimpleGraph.Walk.getVert_zero] at this
        rw [SimpleGraph.edist_comm, this]; simp
      let ρ := (π.take (c - t)).reverse
      have hρlen : ρ.length = c - t := by simp [ρ, hπlen]
      refine ⟨ρ.reachable, ?_⟩
      have hU := (L6.1 (π.getVert (c - t)) (c - t) (by omega)).2.1 u hedist
      have e1 : P.path _ u ρ.reachable = ρ := by
        refine hU.unique ?_ hρlen
        have := P.shortest _ u ρ.reachable
        rw [hedist] at this; exact_mod_cast this
      rw [e1]
      have hm := (π.take (c - t)).getVert_mem_support t
      rw [SimpleGraph.Walk.take_getVert, min_eq_right (by omega)] at hm
      simpa [ρ] using hm
  · rw [hi, hj]
    refine ⟨?_, ?_⟩
    · have := edist_getVert_eq π hπsh (i := c - t) (j := π.length) (by omega) le_rfl
      rw [SimpleGraph.Walk.getVert_length] at this
      rw [this, hπlen]; congr 1; omega
    · have hedist : G.edist (π.getVert t) v = ((c - t : ℕ) : ℕ∞) := by
        have := edist_getVert_eq π hπsh (i := t) (j := π.length) (by omega) le_rfl
        rw [SimpleGraph.Walk.getVert_length] at this
        rw [this, hπlen]
      let ρ := π.drop t
      have hρlen : ρ.length = c - t := by simp [ρ, hπlen]
      refine ⟨ρ.reachable, ?_⟩
      have hU := (L6.1 (π.getVert t) (c - t) (by omega)).2.1 v hedist
      have e1 : P.path _ v ρ.reachable = ρ := by
        refine hU.unique ?_ hρlen
        have := P.shortest _ v ρ.reachable
        rw [hedist] at this; exact_mod_cast this
      rw [e1]
      have hm := ρ.getVert_mem_support (c - 2 * t)
      simp only [ρ, SimpleGraph.Walk.drop_getVert] at hm
      rw [show t + (c - 2 * t) = c - t by omega] at hm
      exact hm

end PivotADO.OneHop.SolC13

open PivotADO.OneHop PivotADO.OneHop.SolC13

theorem solution {V : Type*} [Fintype V] (G : SimpleGraph V) (d g r : ℕ) (k : ℝ)
    (hd : G.IsRegularOfDegree d) (hg : G.egirth = (g : ℕ∞)) (hd3 : 3 ≤ d)
    (hr : 1 ≤ r) (hk : 1 ≤ k) (O : Oracle G r k) (P : PathSystem G)
    (hlarge : 2 * alignmentDepth d r + 1 ≤ pairDistance g k)
    (e : Sym2 V) (he : e ∈ O.storage.graph.edgeSet) :
    let c := pairDistance g k
    let t := alignmentDepth d r
    (Nat.card (chargedPairs O P c t e) : ℝ) ≤ 2 * (k * (c : ℝ) + 1) * ((d - 1 : ℕ) : ℝ) ^ (2 * t) := by
  intro c t
  have L6 := lemma_6 G d g hd hg P
  have hct : c ≤ treeRadius g := by
    show pairDistance g k ≤ treeRadius g
    unfold pairDistance treeRadius
    have : ⌊(g : ℝ) / (k + 1)⌋₊ ≤ g / 2 := by
      rw [← Nat.floor_div_eq_div (K := ℝ) g 2]
      apply Nat.floor_le_floor
      apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
      push_cast; linarith
    omega
  have ht1 : 1 ≤ t := by simp [t, alignmentDepth]
  have hct' : c ≤ treeRadius g := hct
  have hlarge' : 2 * t + 1 ≤ c := hlarge
  set m := c - 2 * t with hm
  have hmt : m + t ≤ treeRadius g := by omega
  have hm1 : 1 ≤ m := by omega
  let Tf : V → V → Finset V := fun a b => Finset.univ.filter (fun x => Tset P t a b x)
  have hTf : ∀ a b, a ≠ b → G.edist b a + (t : ℕ∞) ≤ (treeRadius g : ℕ∞) →
      (Tf a b).card = (d - 1) ^ t := by
    intro a b hab hle
    have := L6.2 a b t hab hle
    rw [← this, ← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun x => by simp only [Tf, Finset.mem_filter, Finset.mem_univ, true_and]; rfl))
  set Ch : Finset (V × V) := Finset.univ.filter (fun p => ∃ pu pv,
    NonAligned O P c t p.1 p.2 ∧ Realizes O p.1 p.2 pu pv ∧ e = s(pu, pv)) with hCh
  have hcard1 : Nat.card (chargedPairs O P c t e) ≤ Ch.card := by
    have : chargedPairs O P c t e = ((Ch.image (fun p => s(p.1, p.2)) : Finset (Sym2 V)) : Set (Sym2 V)) := by
      ext q
      simp only [chargedPairs, Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image,
        Finset.mem_coe, hCh, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists]
      constructor
      · rintro ⟨u, v, pu, pv, rfl, h1, h2, h3⟩; exact ⟨u, v, ⟨pu, pv, h1, h2, h3⟩, rfl⟩
      · rintro ⟨u, v, ⟨pu, pv, h1, h2, h3⟩, rfl⟩; exact ⟨u, v, pu, pv, rfl, h1, h2, h3⟩
    rw [this, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    exact Finset.card_image_le
  have hRHS : 0 ≤ 2 * (k * (c : ℝ) + 1) * ((d - 1 : ℕ) : ℝ) ^ (2 * t) := by
    have : (0 : ℝ) ≤ k := by linarith
    positivity
  rcases Ch.eq_empty_or_nonempty with h0 | ⟨⟨u0, v0⟩, h0⟩
  · rw [h0] at hcard1
    have : Nat.card (chargedPairs O P c t e) = 0 := by simpa using hcard1
    rw [this]; simpa using hRHS
  obtain ⟨pu0, pv0, hna0, hre0, he0⟩ := (Finset.mem_filter.1 h0).2
  obtain ⟨-, hW, -⟩ := claim_1_2 G d g r k hd hg hd3 hr hk O P hlarge u0 v0 pu0 pv0 hna0 hre0
  have hL : ((P.path pu0 pv0 hW).length : ℝ) ≤ k * c :=
    length_le hk O P c t u0 v0 pu0 pv0 hna0 hre0 hW
  set W := P.path pu0 pv0 hW with hWdef
  set L := W.length with hLdef
  set I : Finset (ℕ × ℕ) := ((Finset.range (L + 1)) ×ˢ (Finset.range (L + 1))).filter
    (fun ij => ij.1 + m = ij.2 ∨ ij.2 + m = ij.1) with hIdef
  have hI : I.card ≤ 2 * (L + 1) := by
    have hsub : I ⊆ (Finset.range (L + 1)).image (fun i => (i, i + m)) ∪
        (Finset.range (L + 1)).image (fun i => (i, i - m)) := by
      intro ij hij
      simp only [I, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hij
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range]
      rcases hij.2 with h | h
      · left; exact ⟨ij.1, hij.1.1, by ext <;> simp; omega⟩
      · right; exact ⟨ij.1, hij.1.1, by ext <;> simp; omega⟩
    calc I.card ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ (L + 1) + (L + 1) :=
          add_le_add (Finset.card_image_le.trans (by simp)) (Finset.card_image_le.trans (by simp))
      _ = 2 * (L + 1) := by ring
  have hsubCh : Ch ⊆ I.biUnion (fun ij =>
      Tf (W.getVert ij.1) (W.getVert ij.2) ×ˢ Tf (W.getVert ij.2) (W.getVert ij.1)) := by
    rintro ⟨u, v⟩ huv
    obtain ⟨pu, pv, hna, hre, hep⟩ := (Finset.mem_filter.1 huv).2
    obtain ⟨i, j, hi, hj, hij, hu, hv⟩ :=
      key G d g r k hd hg hd3 hr hk O P hlarge hct pu0 pv0 hW u v pu pv hna hre (he0.symm.trans hep)
    simp only [Finset.mem_biUnion, Finset.mem_product]
    refine ⟨(i, j), ?_, ?_, ?_⟩
    · have hi' : i ≤ L := hi
      have hj' : j ≤ L := hj
      have hij' : i + m = j ∨ j + m = i := hij
      simp only [I, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩
  have hblock : ∀ ij ∈ I, (Tf (W.getVert ij.1) (W.getVert ij.2) ×ˢ
      Tf (W.getVert ij.2) (W.getVert ij.1)).card ≤ (d - 1) ^ (2 * t) := by
    rintro ⟨i, j⟩ hij
    simp only [I, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hij
    have hiL : i < W.length + 1 := hij.1.1
    have hjL : j < W.length + 1 := hij.1.2
    have hWsh : (W.length : ℕ∞) = G.edist pu0 pv0 := P.shortest pu0 pv0 hW
    have hdist : G.edist (W.getVert j) (W.getVert i) = (m : ℕ∞) ∧
        G.edist (W.getVert i) (W.getVert j) = (m : ℕ∞) := by
      rcases hij.2 with h | h
      · have := edist_getVert_eq W hWsh (i := i) (j := j) (by omega) (by omega)
        rw [show j - i = m by omega] at this
        exact ⟨by rw [SimpleGraph.edist_comm]; exact this, this⟩
      · have := edist_getVert_eq W hWsh (i := j) (j := i) (by omega) (by omega)
        rw [show i - j = m by omega] at this
        exact ⟨this, by rw [SimpleGraph.edist_comm]; exact this⟩
    have hne : ∀ a b : V, G.edist a b = (m : ℕ∞) → a ≠ b := by
      intro a b h hab
      subst hab
      rw [SimpleGraph.edist_self] at h
      have h0 : m = 0 := by exact_mod_cast h.symm
      exact absurd h0 (by omega)
    rw [Finset.card_product, hTf _ _ (hne _ _ hdist.2) (by rw [hdist.1]; exact_mod_cast hmt),
      hTf _ _ (hne _ _ hdist.1) (by rw [hdist.2]; exact_mod_cast hmt), ← pow_add, two_mul]
  have hChcard : Ch.card ≤ 2 * (L + 1) * (d - 1) ^ (2 * t) := by
    calc Ch.card ≤ _ := Finset.card_le_card hsubCh
      _ ≤ _ := Finset.card_biUnion_le
      _ ≤ I.card * (d - 1) ^ (2 * t) := by simpa using Finset.sum_le_card_nsmul _ _ _ hblock
      _ ≤ 2 * (L + 1) * (d - 1) ^ (2 * t) := Nat.mul_le_mul_right _ hI
  have h2 : (Nat.card (chargedPairs O P c t e) : ℝ) ≤
      2 * ((L : ℝ) + 1) * ((d - 1 : ℕ) : ℝ) ^ (2 * t) := by
    have := hcard1.trans hChcard
    exact_mod_cast this
  refine h2.trans ?_
  gcongr
