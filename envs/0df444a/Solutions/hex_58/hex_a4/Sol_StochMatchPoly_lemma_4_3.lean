-- Prove2me | solution 1 for StochMatchPoly.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T10:00:21.1197+00:00
-- url     : https://prove2.me/submissions/fd3dd67b-edcc-429f-a695-080691551b2c

import Mathlib
import Definitions.hex_5d.hex_48.Def_StochMatchPoly_mu
import Definitions.hex_c6.hex_f8.Def_StochMatchPoly_load

section
open Classical

namespace StochMatchPoly

namespace Dev.L43

variable {V : Type*} [Fintype V]

theorem card_le_mu (F M : Finset (Sym2 V)) (h : M ⊆ F) (hM : IsMatchingSet M) : M.card ≤ mu F :=
  Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h, hM⟩)

/-- The join of `G` with a clique of `d` new vertices. -/
def joinG (G : SimpleGraph V) (d : ℕ) : SimpleGraph (V ⊕ Fin d) where
  Adj x y := x ≠ y ∧ ∀ a b, x = Sum.inl a → y = Sum.inl b → G.Adj a b
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun a b ha hb => (h.2 b a hb ha).symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The number of odd components of `G − U`. -/
noncomputable def oddc (G : SimpleGraph V) (U : Set V) : ℕ :=
  ((⊤ : G.Subgraph).deleteVerts U).coe.oddComponents.ncard

theorem oddc_parity (G : SimpleGraph V) (U : Finset V) :
    Odd (oddc G (U : Set V)) ↔ Odd (Fintype.card V - U.card) := by
  unfold oddc
  rw [SimpleGraph.odd_ncard_oddComponents]
  have : Nat.card ((⊤ : G.Subgraph).deleteVerts (U : Set V)).verts = Fintype.card V - U.card := by
    have e : ((⊤ : G.Subgraph).deleteVerts (U : Set V)).verts = ((Uᶜ : Finset V) : Set V) := by
      ext x; simp
    rw [e, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_compl]
  rw [this]

theorem iso_oddc_ncard {A B : Type*} [Finite A] [Finite B] {G : SimpleGraph A} {H : SimpleGraph B}
    (f : G ≃g H) : G.oddComponents.ncard = H.oddComponents.ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  refine Nat.card_congr (Equiv.subtypeEquiv f.connectedComponentEquiv fun c => ?_)
  have : c.supp.ncard = (f.connectedComponentEquiv c).supp.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr (SimpleGraph.ConnectedComponent.isoEquivSupp f c)
  change Odd c.supp.ncard ↔ Odd (f.connectedComponentEquiv c).supp.ncard
  rw [this]

theorem join_pm (G : SimpleGraph V) (d : ℕ) (heven : Even (Fintype.card V + d))
    (hd : ∀ U : Finset V, oddc G (U : Set V) ≤ U.card + d) :
    ∃ M : (joinG G d).Subgraph, M.IsPerfectMatching := by
  rw [SimpleGraph.tutte]
  intro u hu
  unfold SimpleGraph.IsTutteViolator at hu
  by_cases hall : ∀ i : Fin d, Sum.inr i ∈ u
  · let U : Finset V := Finset.univ.filter fun v => Sum.inl v ∈ u
    have hcard : u.ncard = U.card + d := by
      have : u = (Sum.inl '' (U : Set V)) ∪ Set.range Sum.inr := by
        ext x
        rcases x with v | i
        · simp [U]
        · simp [hall i]
      rw [this, Set.ncard_union_eq, Set.ncard_image_of_injective _ Sum.inl_injective,
        Set.ncard_coe_finset, ← Set.image_univ, Set.ncard_image_of_injective _ Sum.inr_injective,
        Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
      rw [Set.disjoint_left]
      rintro x ⟨v, _, rfl⟩ ⟨i, hi⟩
      exact absurd hi (by simp)
    have hmemU : ∀ v : V, v ∈ ((⊤ : G.Subgraph).deleteVerts (U : Set V)).verts ↔
        Sum.inl v ∈ ((⊤ : (joinG G d).Subgraph).deleteVerts u).verts := by
      intro v; simp [U]
    let g : ((⊤ : G.Subgraph).deleteVerts (U : Set V)).verts →
        ((⊤ : (joinG G d).Subgraph).deleteVerts u).verts :=
      fun v => ⟨Sum.inl v.1, (hmemU v.1).mp v.2⟩
    have gbij : Function.Bijective g := by
      constructor
      · intro a b h
        exact Subtype.ext (Sum.inl_injective (congrArg Subtype.val h))
      · rintro ⟨x, hx⟩
        rcases x with v | i
        · exact ⟨⟨v, (hmemU v).mpr hx⟩, rfl⟩
        · exact absurd (hall i) (by simpa using hx)
    let f : ((⊤ : G.Subgraph).deleteVerts (U : Set V)).coe ≃g
        ((⊤ : (joinG G d).Subgraph).deleteVerts u).coe :=
      { toEquiv := Equiv.ofBijective g gbij
        map_rel_iff' := by
          rintro ⟨a, ha⟩ ⟨b, hb⟩
          have ha' := (hmemU a).mp ha
          have hb' := (hmemU b).mp hb
          simp only [Equiv.ofBijective_apply, g, SimpleGraph.Subgraph.coe_adj,
            SimpleGraph.Subgraph.deleteVerts_adj, SimpleGraph.Subgraph.verts_top,
            Set.mem_univ, true_and, SimpleGraph.Subgraph.top_adj]
          have h1 : Sum.inl a ∉ u := by simpa using ha'
          have h2 : Sum.inl b ∉ u := by simpa using hb'
          have h3 : a ∉ (U : Set V) := by simpa using ha
          have h4 : b ∉ (U : Set V) := by simpa using hb
          simp only [h1, h2, h3, h4, not_false_eq_true, true_and]
          constructor
          · rintro ⟨_, h⟩; exact h a b rfl rfl
          · intro h
            refine ⟨fun e => h.ne (Sum.inl_injective e), fun a' b' e1 e2 => ?_⟩
            rw [← Sum.inl_injective e1, ← Sum.inl_injective e2]; exact h }
    have := iso_oddc_ncard f
    have := hd U
    unfold oddc at this
    omega
  · push Not at hall
    obtain ⟨i, hi⟩ := hall
    set K := ((⊤ : (joinG G d).Subgraph).deleteVerts u).coe with hK
    have hiv : Sum.inr i ∈ ((⊤ : (joinG G d).Subgraph).deleteVerts u).verts := by simpa using hi
    have hreach : ∀ x, K.Reachable ⟨Sum.inr i, hiv⟩ x := by
      rintro ⟨x, hx⟩
      by_cases h : x = Sum.inr i
      · subst h; exact SimpleGraph.Reachable.refl _
      · refine SimpleGraph.Adj.reachable ?_
        have h2 : x ∉ u := by simpa using hx
        simp only [hK, SimpleGraph.Subgraph.coe_adj, SimpleGraph.Subgraph.deleteVerts_adj,
          SimpleGraph.Subgraph.verts_top, Set.mem_univ, true_and, SimpleGraph.Subgraph.top_adj]
        exact ⟨hi, h2, fun e => h e.symm, fun a b e _ => by simp at e⟩
    have hsub : Subsingleton K.ConnectedComponent := by
      constructor
      intro a b
      induction a using SimpleGraph.ConnectedComponent.ind with
      | h a =>
        induction b using SimpleGraph.ConnectedComponent.ind with
        | h b =>
          exact SimpleGraph.ConnectedComponent.sound ((hreach a).symm.trans (hreach b))
    have h1 : K.oddComponents.ncard ≤ 1 :=
      Set.ncard_le_one_iff_subsingleton.mpr (Set.subsingleton_of_subsingleton)
    have h0 : u.ncard = 0 := by omega
    have hu0 : u = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp h0
    have hodd : Odd K.oddComponents.ncard := by
      have : K.oddComponents.ncard = 1 := by omega
      rw [this]; exact odd_one
    rw [SimpleGraph.odd_ncard_oddComponents] at hodd
    have : Nat.card ((⊤ : (joinG G d).Subgraph).deleteVerts u).verts = Fintype.card V + d := by
      have e : ((⊤ : (joinG G d).Subgraph).deleteVerts u).verts = Set.univ := by
        ext x; simp [hu0]
      rw [e, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_sum,
        Fintype.card_fin]
    rw [this] at hodd
    exact (Nat.not_odd_iff_even.mpr heven) hodd

/-- Tutte–Berge (the inequality that is needed). -/
theorem tutte_berge (G : SimpleGraph V) :
    ∃ U : Finset V, Fintype.card V + U.card ≤ 2 * mu G.edgeFinset + oddc G (U : Set V) := by
  obtain ⟨U, _, hU⟩ := Finset.exists_max_image (Finset.univ : Finset (Finset V))
    (fun U => (oddc G (U : Set V) : ℤ) - U.card) ⟨∅, Finset.mem_univ _⟩
  refine ⟨U, ?_⟩
  have h0 := hU ∅ (Finset.mem_univ _)
  simp only [Finset.card_empty, Nat.cast_zero, sub_zero] at h0
  have hle : U.card ≤ oddc G (U : Set V) := by omega
  set d := oddc G (U : Set V) - U.card with hd
  have hUV : U.card ≤ Fintype.card V := Finset.card_le_univ U
  have heven : Even (Fintype.card V + d) := by
    have := oddc_parity G U
    rw [Nat.odd_iff, Nat.odd_iff] at this
    rw [Nat.even_iff]
    omega
  have hdU : ∀ W : Finset V, oddc G (W : Set V) ≤ W.card + d := by
    intro W
    have := hU W (Finset.mem_univ _)
    omega
  obtain ⟨M, hM⟩ := join_pm G d heven hdU
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff] at hM
  choose m hm hmu using hM
  have msymm : ∀ x, m (m x) = x := fun x => (hmu (m x) x (hm x).symm).symm
  have madj : ∀ x, (joinG G d).Adj x (m x) := fun x => M.adj_sub (hm x)
  let A : Finset V := Finset.univ.filter fun v => ∃ w, m (Sum.inl v) = Sum.inl w
  have hA : Fintype.card V ≤ A.card + d := by
    have hc : (Aᶜ).card ≤ d := by
      have : ∀ v ∈ Aᶜ, ∃ i : Fin d, m (Sum.inl v) = Sum.inr i := by
        intro v hv
        rcases h : m (Sum.inl v) with w | i
        · simp [A, h] at hv
        · exact ⟨i, rfl⟩
      have := Finset.card_le_card_of_injOn (s := Aᶜ)
        (t := (Finset.univ : Finset (Fin d)).image (Sum.inr : Fin d → V ⊕ Fin d))
        (fun v => m (Sum.inl v)) (by
          intro v hv
          obtain ⟨i, hi⟩ := this v hv
          simp [hi]) (by
          intro a _ b _ e
          have := congrArg m e
          simp only [msymm] at this
          exact Sum.inl_injective this)
      refine this.trans (Finset.card_image_le.trans ?_)
      simp
    rw [Finset.card_compl] at hc
    omega
  -- the matching on V
  let N : Finset (Sym2 V) := G.edgeFinset.filter fun e =>
    ∃ v w, e = s(v, w) ∧ m (Sum.inl v) = Sum.inl w
  have hNmem : ∀ e ∈ N, ∀ v ∈ e, ∃ w, e = s(v, w) ∧ m (Sum.inl v) = Sum.inl w := by
    intro e he v hv
    obtain ⟨_, a, b, rfl, hab⟩ := Finset.mem_filter.mp he
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact ⟨b, rfl, hab⟩
    · refine ⟨a, Sym2.eq_swap, ?_⟩
      rw [← hab, msymm]
  have hNm : IsMatchingSet N := by
    constructor
    · intro e he
      exact G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp he).1)
    · intro e he f hf v hve hvf
      obtain ⟨w, rfl, hw⟩ := hNmem e he v hve
      obtain ⟨w', rfl, hw'⟩ := hNmem f hf v hvf
      rw [hw] at hw'
      rw [Sum.inl_injective hw']
  have hNA : A.card ≤ 2 * N.card := by
    have : A ⊆ N.biUnion fun e => Finset.univ.filter fun v => v ∈ e := by
      intro v hv
      obtain ⟨_, w, hw⟩ := Finset.mem_filter.mp hv
      refine Finset.mem_biUnion.mpr ⟨s(v, w), ?_, by simp⟩
      refine Finset.mem_filter.mpr ⟨?_, v, w, rfl, hw⟩
      rw [SimpleGraph.mem_edgeFinset]
      have := madj (Sum.inl v)
      rw [hw] at this
      exact this.2 v w rfl rfl
    refine (Finset.card_le_card this).trans ?_
    rw [mul_comm]
    refine Finset.card_biUnion_le_card_mul _ _ _ fun e _ => ?_
    induction e using Sym2.ind with
    | h a b =>
      have : (Finset.univ.filter fun v => v ∈ s(a, b)) ⊆ {a, b} := by
        intro v hv; simpa using hv
      exact (Finset.card_le_card this).trans Finset.card_le_two
  have hmu' := card_le_mu G.edgeFinset N (Finset.filter_subset _ _) hNm
  omega

/-- Double counting inside a vertex set. -/
theorem sum_inside (S : Finset V) (F : Finset (Sym2 V)) (z : Sym2 V → ℝ)
    (hd : ∀ e ∈ F, ¬ e.IsDiag) (hS : ∀ e ∈ F, ∀ v ∈ e, v ∈ S) :
    ∑ v ∈ S, ∑ e ∈ F.filter (fun e => v ∈ e), z e = 2 * ∑ e ∈ F, z e := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [← Finset.sum_filter]
  have hc : (S.filter fun v => v ∈ e).card = 2 := by
    have h1 := hd e he
    have h2 := hS e he
    induction e using Sym2.ind with
    | h a b =>
      have hab : a ≠ b := by simpa using h1
      have : (S.filter fun v => v ∈ s(a, b)) = {a, b} := by
        ext v
        simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
        exact h2 v (Sym2.mem_iff.mpr h)
      rw [this, Finset.card_pair hab]
  rw [Finset.sum_const, hc]
  simp

/-- The edges of `K` inside `S`. -/
noncomputable def inside (K : SimpleGraph V) (S : Finset V) : Finset (Sym2 V) :=
  K.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S

theorem inside_nd (K : SimpleGraph V) (S : Finset V) : ∀ e ∈ inside K S, ¬ e.IsDiag :=
  fun _ he => K.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp he).1)

theorem two_inside_le (K : SimpleGraph V) (S : Finset V) (z : Sym2 V → ℝ)
    (hz : ∀ e ∈ K.edgeFinset, 0 ≤ z e) (hl : ∀ v, load K z v ≤ 1) :
    2 * ∑ e ∈ inside K S, z e ≤ (S.card : ℝ) := by
  rw [← sum_inside S (inside K S) z (inside_nd K S) fun e he => (Finset.mem_filter.mp he).2]
  have : ∀ v ∈ S, ∑ e ∈ (inside K S).filter (fun e => v ∈ e), z e ≤ 1 := by
    intro v _
    refine le_trans ?_ (hl v)
    unfold load
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun e he _ => hz e (Finset.mem_filter.mp he).1
    exact Finset.filter_subset_filter _ (Finset.filter_subset _ _)
  have := Finset.sum_le_sum this
  simpa using this

/-- The matching number bounds the weight of a vector satisfying degree and odd-set constraints. -/
theorem total_le_mu (K : SimpleGraph V) (z : Sym2 V → ℝ)
    (hz : ∀ e ∈ K.edgeFinset, 0 ≤ z e) (hl : ∀ v, load K z v ≤ 1)
    (hodd : ∀ S : Finset V, Odd S.card → 3 ≤ S.card →
      ∑ e ∈ inside K S, z e ≤ ((S.card : ℝ) - 1) / 2) :
    ∑ e ∈ K.edgeFinset, z e ≤ (mu K.edgeFinset : ℝ) := by
  obtain ⟨U, hU⟩ := tutte_berge K
  set D := ((⊤ : K.Subgraph).deleteVerts (U : Set V)) with hD
  have hmemD : ∀ v, v ∈ D.verts ↔ v ∉ U := by intro v; simp [hD]
  let S : D.coe.ConnectedComponent → Finset V := fun c =>
    Finset.univ.filter fun v => ∃ h : v ∈ D.verts, D.coe.connectedComponentMk ⟨v, h⟩ = c
  have hScard : ∀ c, (S c).card = c.supp.ncard := by
    intro c
    have : ((S c : Finset V) : Set V) = Subtype.val '' c.supp := by
      ext v
      simp only [S, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq,
        Set.mem_image, SimpleGraph.ConnectedComponent.mem_supp_iff]
      constructor
      · rintro ⟨h, e⟩; exact ⟨⟨v, h⟩, e, rfl⟩
      · rintro ⟨⟨w, hw⟩, e, rfl⟩; exact ⟨hw, e⟩
    rw [← Set.ncard_coe_finset, this, Set.ncard_image_of_injective _ Subtype.val_injective]
  have hbound : ∀ c, ∑ e ∈ inside K (S c), z e ≤ (((S c).card / 2 : ℕ) : ℝ) := by
    intro c
    rcases Nat.even_or_odd (S c).card with ⟨k, hk⟩ | ⟨k, hk⟩
    · have := two_inside_le K (S c) z hz hl
      have e : (S c).card / 2 = k := by omega
      rw [e]
      rw [hk] at this
      push_cast at this
      linarith
    · have e : (S c).card / 2 = k := by omega
      rw [e]
      by_cases h3 : 3 ≤ (S c).card
      · have := hodd (S c) ⟨k, hk⟩ h3
        rw [hk] at this
        push_cast at this
        linarith
      · have h1 : (S c).card = 1 := by omega
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
        have : inside K (S c) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro f hf
          have h2 := inside_nd K _ f hf
          have h4 := (Finset.mem_filter.mp hf).2
          rw [ha] at h4
          induction f using Sym2.ind with
          | h x y =>
            have hx := Finset.mem_singleton.mp (h4 x (Sym2.mem_mk_left _ _))
            have hy := Finset.mem_singleton.mp (h4 y (Sym2.mem_mk_right _ _))
            exact h2 (by simp [hx, hy])
        rw [this, Finset.sum_empty]
        positivity
  have hcover : ∑ e ∈ K.edgeFinset, z e ≤
      ∑ u ∈ U, load K z u + ∑ c, ∑ e ∈ inside K (S c), z e := by
    have e1 : ∑ u ∈ U, load K z u
        = ∑ e ∈ K.edgeFinset, ∑ u ∈ U, if u ∈ e then z e else 0 := by
      unfold load
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
    have e2 : ∑ c, ∑ e ∈ inside K (S c), z e
        = ∑ e ∈ K.edgeFinset, ∑ c, if (∀ v ∈ e, v ∈ S c) then z e else 0 := by
      unfold inside
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
    rw [e1, e2, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e he => ?_
    have h0 := hz e he
    have n1 : ∀ u ∈ U, 0 ≤ (if u ∈ e then z e else 0) := fun u _ => by split_ifs <;> linarith
    have n2 : ∀ c ∈ (Finset.univ : Finset D.coe.ConnectedComponent),
        0 ≤ (if (∀ v ∈ e, v ∈ S c) then z e else 0) := fun c _ => by split_ifs <;> linarith
    by_cases h : ∃ u ∈ U, u ∈ e
    · obtain ⟨u, hu, hue⟩ := h
      have := Finset.single_le_sum n1 hu
      rw [if_pos hue] at this
      have := Finset.sum_nonneg n2
      linarith
    · push Not at h
      have : ∃ c : D.coe.ConnectedComponent, ∀ v ∈ e, v ∈ S c := by
        induction e using Sym2.ind with
        | h a b =>
          have ha : a ∈ D.verts := (hmemD a).mpr fun hc => h a hc (Sym2.mem_mk_left _ _)
          have hb : b ∈ D.verts := (hmemD b).mpr fun hc => h b hc (Sym2.mem_mk_right _ _)
          have hab : K.Adj a b := by simpa using he
          have hadj : D.coe.Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
            have h1 : a ∉ (U : Set V) := (hmemD a).mp ha
            have h2 : b ∉ (U : Set V) := (hmemD b).mp hb
            simp only [hD, SimpleGraph.Subgraph.coe_adj, SimpleGraph.Subgraph.deleteVerts_adj,
              SimpleGraph.Subgraph.verts_top, Set.mem_univ, true_and, SimpleGraph.Subgraph.top_adj]
            exact ⟨h1, h2, hab⟩
          refine ⟨D.coe.connectedComponentMk ⟨a, ha⟩, fun v hv => ?_⟩
          rcases Sym2.mem_iff.mp hv with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, rfl⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb,
              (SimpleGraph.ConnectedComponent.sound hadj.reachable).symm⟩
      obtain ⟨c, hc⟩ := this
      have := Finset.single_le_sum n2 (Finset.mem_univ c)
      rw [if_pos hc] at this
      have := Finset.sum_nonneg n1
      linarith
  have hsumS : ∑ c, (S c).card + U.card = Fintype.card V := by
    have : (Finset.univ.biUnion S) = Uᶜ := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_compl]
      constructor
      · rintro ⟨c, hc⟩
        obtain ⟨_, h, _⟩ := Finset.mem_filter.mp hc
        exact (hmemD v).mp h
      · intro hv
        have h := (hmemD v).mpr hv
        exact ⟨D.coe.connectedComponentMk ⟨v, h⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, rfl⟩⟩
    have hdisj : ((Finset.univ : Finset D.coe.ConnectedComponent) :
        Set D.coe.ConnectedComponent).PairwiseDisjoint S := by
      intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]
      intro v ha hb
      obtain ⟨_, h, e1⟩ := Finset.mem_filter.mp ha
      obtain ⟨_, _, e2⟩ := Finset.mem_filter.mp hb
      exact hab (e1.symm.trans e2)
    rw [← Finset.card_biUnion hdisj, this, Finset.card_compl]
    have := Finset.card_le_univ U
    omega
  have hfloor : 2 * ∑ c, (S c).card / 2 + oddc K (U : Set V) = ∑ c, (S c).card := by
    have : oddc K (U : Set V) = ∑ c, (S c).card % 2 := by
      have e : oddc K (U : Set V)
          = (Finset.univ.filter fun c : D.coe.ConnectedComponent => Odd (S c).card).card := by
        unfold oddc
        rw [← Set.ncard_coe_finset]
        congr 1
        ext c
        rw [Finset.coe_filter]
        simp only [Finset.mem_univ, true_and, Set.mem_setOf_eq, hScard]
        rfl
      rw [e, Finset.card_filter]
      refine Finset.sum_congr rfl fun c _ => ?_
      split_ifs with h
      · exact (Nat.odd_iff.mp h).symm
      · rw [Nat.not_odd_iff] at h; omega
    rw [this, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => Nat.div_add_mod _ _
  have hfinal : U.card + ∑ c, (S c).card / 2 ≤ mu K.edgeFinset := by omega
  have h1 : ∑ u ∈ U, load K z u ≤ (U.card : ℝ) := by
    have := Finset.sum_le_sum (s := U) fun u _ => hl u
    simpa using this
  have h2 : ∑ c, ∑ e ∈ inside K (S c), z e ≤ ((∑ c, (S c).card / 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    exact Finset.sum_le_sum fun c _ => hbound c
  have h3 : ((U.card + ∑ c, (S c).card / 2 : ℕ) : ℝ) ≤ (mu K.edgeFinset : ℝ) := by
    exact_mod_cast hfinal
  rw [Nat.cast_add] at h3
  linarith

end Dev.L43

open Dev.L43 in
theorem chk_lemma_4_3 {V : Type*} [Fintype V] (K : SimpleGraph V) (y : Sym2 V → ℝ)
    (hy : IsFracMatching K y) :
    total K y - ∑ e ∈ K.edgeFinset, y e ^ 2 ≤ (mu K.edgeFinset : ℝ) := by
  obtain ⟨hy0, hyl⟩ := hy
  have hy1 : ∀ e ∈ K.edgeFinset, y e ≤ 1 := by
    intro e he
    induction e using Sym2.ind with
    | h a b =>
      refine le_trans ?_ (hyl a)
      exact Finset.single_le_sum (f := y) (fun f hf => hy0 f (Finset.mem_filter.mp hf).1)
        (Finset.mem_filter.mpr ⟨he, Sym2.mem_mk_left _ _⟩)
  set z : Sym2 V → ℝ := fun e => y e - y e ^ 2 with hz
  have hz0 : ∀ e ∈ K.edgeFinset, 0 ≤ z e := by
    intro e he
    have h0 := hy0 e he
    have h1 := hy1 e he
    simp only [hz]
    nlinarith
  have hzl : ∀ v, load K z v ≤ 1 := by
    intro v
    refine le_trans ?_ (hyl v)
    refine Finset.sum_le_sum fun e _ => ?_
    simp only [hz]
    nlinarith [sq_nonneg (y e)]
  have := total_le_mu K z hz0 hzl (by
    intro S _ h3
    have hm := two_inside_le K S y hy0 hyl
    set F := inside K S with hF
    set m := ∑ e ∈ F, y e with hmdef
    have hFc : 2 * (F.card : ℝ) ≤ (S.card : ℝ) * ((S.card : ℝ) - 1) := by
      have h := sum_inside S F (fun _ => (1 : ℝ)) (inside_nd K S)
        fun e he => (Finset.mem_filter.mp he).2
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
      rw [← h]
      have : ∀ v ∈ S, ((F.filter fun e => v ∈ e).card : ℝ) ≤ (S.card : ℝ) - 1 := by
        intro v hv
        have : (F.filter fun e => v ∈ e) ⊆ (S.erase v).image fun w => s(v, w) := by
          intro e he
          obtain ⟨heF, hve⟩ := Finset.mem_filter.mp he
          obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hve
          refine Finset.mem_image.mpr ⟨w, Finset.mem_erase.mpr ⟨?_, ?_⟩, rfl⟩
          · intro h
            exact inside_nd K S _ heF (by simp [h])
          · exact (Finset.mem_filter.mp heF).2 w (Sym2.mem_mk_right _ _)
        have h2 := (Finset.card_le_card this).trans Finset.card_image_le
        rw [Finset.card_erase_of_mem hv] at h2
        have h3 : 1 ≤ S.card := Finset.card_pos.mpr ⟨v, hv⟩
        have h4 : ((F.filter fun e => v ∈ e).card : ℝ) ≤ ((S.card - 1 : ℕ) : ℝ) := by
          exact_mod_cast h2
        rwa [Nat.cast_sub h3, Nat.cast_one] at h4
      have := Finset.sum_le_sum this
      rwa [Finset.sum_const, nsmul_eq_mul] at this
    have hcs : m ^ 2 ≤ (F.card : ℝ) * ∑ e ∈ F, y e ^ 2 := sq_sum_le_card_mul_sum_sq
    have hzs : ∑ e ∈ F, z e = m - ∑ e ∈ F, y e ^ 2 := by
      rw [hmdef, ← Finset.sum_sub_distrib]
    have hm0 : 0 ≤ m := Finset.sum_nonneg fun e he => hy0 e (Finset.mem_filter.mp he).1
    have hq0 : 0 ≤ ∑ e ∈ F, y e ^ 2 := Finset.sum_nonneg fun e _ => sq_nonneg _
    have hs : (3 : ℝ) ≤ S.card := by exact_mod_cast h3
    rw [hzs]
    set s : ℝ := (S.card : ℝ)
    set Q := ∑ e ∈ F, y e ^ 2
    have key : 2 * m ^ 2 ≤ s * (s - 1) * Q := by
      have := mul_le_mul_of_nonneg_right hFc hq0
      nlinarith
    have hpos : 0 < s * (s - 1) := by nlinarith
    have hfac : 0 ≤ (s / 2 - m) * (s * (s - 1) - 2 * (s / 2 + m)) := by
      apply mul_nonneg
      · linarith
      · nlinarith
    have : (m - Q) * (s * (s - 1)) ≤ (s - 1) / 2 * (s * (s - 1)) := by
      nlinarith
    exact le_of_mul_le_mul_right this hpos)
  unfold total
  rw [← Finset.sum_sub_distrib]
  exact this

end StochMatchPoly
end

theorem solution : type_of% @StochMatchPoly.chk_lemma_4_3 := @StochMatchPoly.chk_lemma_4_3
