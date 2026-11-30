-- Prove2me | solution 1 for CombOpt.TutteBerge.eq_5_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T14:45:13.45313+00:00
-- url     : https://prove2.me/submissions/de02a216-e41f-423c-83c2-a3613817a242

import Mathlib
import Definitions.hex_f8.hex_26.Def_CombOpt_TutteBerge_Multigraph
import Definitions.hex_49.hex_ba.Def_CombOpt_TutteBerge_Multigraph_matchingNumber
import Definitions.hex_4b.hex_48.Def_CombOpt_TutteBerge_Multigraph_deficiency
import Definitions.hex_57.hex_fa.Def_CombOpt_TutteBerge_Multigraph_IsMatching
import Definitions.hex_9f.hex_2b.Def_CombOpt_TutteBerge_Multigraph_exposedNodes
import Definitions.hex_7b.hex_6f.Def_CombOpt_TutteBerge_Multigraph_Path
import Definitions.hex_6f.hex_0e.Def_CombOpt_TutteBerge_Multigraph_Path_IsOddCircuit
import Definitions.hex_65.hex_ed.Def_CombOpt_TutteBerge_Multigraph_Path_nodeSet
import Definitions.hex_67.hex_a0.Def_CombOpt_TutteBerge_Multigraph_Path_edgeSet
import Definitions.hex_dd.hex_dc.Def_CombOpt_TutteBerge_Multigraph_edgesWithin
import Definitions.hex_2a.hex_3e.Def_CombOpt_TutteBerge_Multigraph_shrink

/-!
Informal proof.

Let `S = V(C)`. (Proposition 5.4, proved below as `p54_solution`.) Every matching `M′` of
`G × C` gives a matching `M` of `G` with as many exposed nodes. Applied to an `M′` attaining
`def(G × C)`, this gives `def(G) ≤ def(G × C)`.
For any finite multigraph `def + 2ν = #nodes` (`tb_def_add`: the covered nodes split into the
end pairs of the matching edges). `G × C` has `|V| − |S| + 1` nodes. Hence
`2ν(G) = |V| − def(G) ≥ |V| − def(G × C) = 2ν(G × C) + |S| − 1`.
-/

open CombOpt.TutteBerge


namespace TBDeficiencyAux

variable {V E : Type*} [Fintype V] [DecidableEq V] (G : Multigraph V E) (M : Set E)

open Classical in
/-- Fibre count: if every node of `S` is covered by an `M`-edge whose ends lie in `S`, then
`#S` is twice the number of such edges. -/
lemma card_eq_two_mul [Fintype E] [DecidableEq E] (hM : G.IsMatching M) (S : Finset V)
    (hS : ∀ x ∈ S, ∃ e ∈ M, x ∈ G.ends e ∧ ∀ y ∈ G.ends e, y ∈ S) :
    S.card = 2 * (Finset.univ.filter (fun e => e ∈ M ∧ ∀ y ∈ G.ends e, y ∈ S)).card := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
  · symm
    rw [Finset.card_empty, mul_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact Or.inr fun e _ h => (Finset.notMem_empty _ (h.2 _ (Sym2.out_fst_mem (G.ends e))))
  have : Nonempty E := ⟨(hS x0 hx0).choose⟩
  choose! f hfM hfx hfS using hS
  set t := Finset.univ.filter (fun e => e ∈ M ∧ ∀ y ∈ G.ends e, y ∈ S)
  have hmaps : ∀ x ∈ S, f x ∈ t := fun x hx => by
    simp only [t, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hfM x hx, hfS x hx⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ e ∈ t, (S.filter (fun x => f x = e)).card = 2 := by
    intro e he
    simp only [t, Finset.mem_filter, Finset.mem_univ, true_and] at he
    have : S.filter (fun x => f x = e) = (G.ends e).toFinset := by
      ext x
      simp only [Finset.mem_filter, Sym2.mem_toFinset]
      constructor
      · rintro ⟨hx, rfl⟩
        exact hfx x hx
      · intro hx
        have hxS := he.2 x hx
        exact ⟨hxS, hM.2 _ (hfM x hxS) _ he.1 x (hfx x hxS) hx⟩
    rw [this, Sym2.card_toFinset_of_not_isDiag _ (hM.1 e he.1)]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

lemma exposed_add [Fintype E] [DecidableEq E] (hM : G.IsMatching M) :
    (G.exposedNodes M).ncard + 2 * M.ncard = Fintype.card V := by
  classical
  let cov : V → Prop := fun x => ∃ e ∈ M, x ∈ G.ends e
  have hcovcard : (Finset.univ.filter cov).card = 2 * M.ncard := by
    rw [card_eq_two_mul G M hM _ (fun x hx => by
      obtain ⟨e, he, hxe⟩ := (Finset.mem_filter.mp hx).2
      exact ⟨e, he, hxe, fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, hy⟩⟩)]
    congr 1
    rw [← Set.ncard_coe_finset]
    congr 1
    ext e
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      Finset.mem_filter, and_iff_left_iff_imp]
    exact fun he y hy => ⟨e, he, hy⟩
  have hset : G.exposedNodes M = ↑(Finset.univ.filter (fun x => ¬ cov x)) := by
    ext x
    simp [Multigraph.exposedNodes, Multigraph.Covers, cov]
  rw [hset, Set.ncard_coe_finset, ← hcovcard, add_comm]
  exact Finset.card_filter_add_card_filter_not cov

end TBDeficiencyAux

theorem tb_def_add {V E : Type*} [Finite V] [Finite E]
    (G : Multigraph V E) : G.deficiency + 2 * G.matchingNumber = Nat.card V := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite E
  set S := {n : ℕ | ∃ M : Set E, G.IsMatching M ∧ M.ncard = n}
  have hSne : S.Nonempty := ⟨0, ∅, ⟨by simp, by simp⟩, by simp⟩
  have hSfin : S.Finite := by
    apply (Set.finite_Iic (Nat.card E)).subset
    rintro n ⟨M, -, rfl⟩
    simpa [Set.ncard_univ] using Set.ncard_le_ncard (Set.subset_univ M)
  obtain ⟨M, hM, hMcard⟩ := hSne.csSup_mem hSfin
  have hν : G.matchingNumber = M.ncard := hMcard.symm
  set D := {n : ℕ | ∃ M : Set E, G.IsMatching M ∧ (G.exposedNodes M).ncard = n}
  have hDne : D.Nonempty := ⟨_, M, hM, rfl⟩
  obtain ⟨M', hM', hM'card⟩ := Nat.sInf_mem hDne
  have hdef : G.deficiency = (G.exposedNodes M').ncard := hM'card.symm
  have h1 : G.deficiency ≤ (G.exposedNodes M).ncard :=
    Nat.sInf_le (show (G.exposedNodes M).ncard ∈ D from ⟨M, hM, rfl⟩)
  have h2 : M'.ncard ≤ G.matchingNumber :=
    le_csSup hSfin.bddAbove (show M'.ncard ∈ S from ⟨M', hM', rfl⟩)
  have e1 := TBDeficiencyAux.exposed_add G M hM
  have e2 := TBDeficiencyAux.exposed_add G M' hM'
  rw [Nat.card_eq_fintype_card]
  omega


section
universe u_1 u_2

variable {V : Type u_1} {E : Type u_2}

theorem p54_nodes_length {G : Multigraph V E} {u w : V} (p : G.Path u w) :
    p.nodes.length = p.edges.length + 1 := by
  induction p with
  | nil v => simp [Multigraph.Path.nodes, Multigraph.Path.edges]
  | cons e he p ih => simp [Multigraph.Path.nodes, Multigraph.Path.edges, ih]

theorem p54_nodes_zero {G : Multigraph V E} {u w : V} (p : G.Path u w) (d : V) :
    p.nodes.getD 0 d = u := by
  cases p <;> simp [Multigraph.Path.nodes]

theorem p54_nodes_last {G : Multigraph V E} {u w : V} (p : G.Path u w) (d : V) :
    p.nodes.getD p.edges.length d = w := by
  induction p with
  | nil v => simp [Multigraph.Path.nodes, Multigraph.Path.edges]
  | cons e he p ih => simpa [Multigraph.Path.nodes, Multigraph.Path.edges] using ih

theorem p54_ends {G : Multigraph V E} {u w : V} (p : G.Path u w) (d : V) (de : E) :
    ∀ i < p.edges.length,
      G.ends (p.edges.getD i de) = s(p.nodes.getD i d, p.nodes.getD (i + 1) d) := by
  induction p with
  | nil v => simp [Multigraph.Path.edges]
  | cons e he p ih =>
    intro i hi
    cases i with
    | zero =>
      show G.ends e = s((Multigraph.Path.cons e he p).nodes.getD 0 d,
        (Multigraph.Path.cons e he p).nodes.getD 1 d)
      rw [p54_nodes_zero]
      simp only [Multigraph.Path.nodes, List.getD_cons_succ, p54_nodes_zero, he]
    | succ i =>
      simp only [Multigraph.Path.edges, List.length_cons] at hi
      simpa [Multigraph.Path.nodes, Multigraph.Path.edges] using ih i (by omega)

theorem p54_mod_inj {k j a b : ℕ} (ha : a < k) (hb : b < k) (h : (j + a) % k = (j + b) % k) :
    a = b := by
  rcases le_total a b with hab | hab
  · have h1 : k ∣ (j + b) - (j + a) := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq h.symm)
    have h2 : (j + b) - (j + a) = 0 := Nat.eq_zero_of_dvd_of_lt h1 (by omega)
    omega
  · have h1 : k ∣ (j + a) - (j + b) := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq h)
    have h2 : (j + a) - (j + b) = 0 := Nat.eq_zero_of_dvd_of_lt h1 (by omega)
    omega

/-- The alternate edges of an odd cycle starting after node `j` form a perfect matching of the
cycle minus `P j`. -/
theorem p54_core (G : Multigraph V E) (S : Set V) (P : ℕ → V) (q : ℕ → E) (k j : ℕ)
    (hk : k % 2 = 1) (hj : j < k)
    (hper : ∀ i, P (i % k) = P i)
    (hinj : ∀ a b, a < k → b < k → P a = P b → a = b)
    (hS : ∀ v, v ∈ S ↔ ∃ i < k, P i = v)
    (hq : ∀ i < k, G.ends (q i) = s(P i, P (i + 1))) :
    let D : Set E := {e | ∃ d < k, d % 2 = 1 ∧ e = q ((j + d) % k)}
    (∀ e ∈ D, ¬ (G.ends e).IsDiag) ∧
      (∀ e ∈ D, ∀ f ∈ D, ∀ v, v ∈ G.ends e → v ∈ G.ends f → e = f) ∧
      (∀ e ∈ D, ∀ v ∈ G.ends e, v ∈ S ∧ v ≠ P j) ∧
      (∀ v ∈ S, v ≠ P j → ∃ e ∈ D, v ∈ G.ends e) ∧
      (∀ e ∈ D, ∃ i < k, e = q i) := by
  intro D
  have hk0 : 0 < k := by omega
  have hPinj : ∀ a b, a < k → b < k → P (j + a) = P (j + b) → a = b := by
    intro a b ha hb h
    rw [← hper (j + a), ← hper (j + b)] at h
    exact p54_mod_inj ha hb (hinj _ _ (Nat.mod_lt _ hk0) (Nat.mod_lt _ hk0) h)
  have hends : ∀ d, G.ends (q ((j + d) % k)) = s(P (j + d), P (j + d + 1)) := by
    intro d
    rw [hq _ (Nat.mod_lt _ hk0), hper, ← hper ((j + d) % k + 1), ← hper (j + d + 1),
      Nat.add_mod ((j + d) % k), Nat.mod_mod, ← Nat.add_mod]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro e ⟨d, hd, hodd, rfl⟩ hdiag
    rw [hends, Sym2.mk_isDiag_iff] at hdiag
    have := hPinj d (d + 1) hd (by omega) (by simpa [add_assoc] using hdiag)
    omega
  · rintro e ⟨d, hd, hodd, rfl⟩ f ⟨d', hd', hodd', rfl⟩ v hv hv'
    rw [hends, Sym2.mem_iff] at hv hv'
    have key : ∀ a b, a < k → b < k → P (j + a) = P (j + b) → a = b := hPinj
    have : d = d' := by
      rcases hv with rfl | rfl <;> rcases hv' with h | h
      · exact key d d' hd hd' h
      · have := key d (d' + 1) hd (by omega) (by simpa [add_assoc] using h); omega
      · have := key (d + 1) d' (by omega) hd' (by simpa [add_assoc] using h); omega
      · have := key (d + 1) (d' + 1) (by omega) (by omega) (by simpa [add_assoc] using h); omega
    rw [this]
  · rintro e ⟨d, hd, hodd, rfl⟩ v hv
    rw [hends, Sym2.mem_iff] at hv
    have hmem : ∀ a, P (j + a) ∈ S := fun a =>
      (hS _).2 ⟨(j + a) % k, Nat.mod_lt _ hk0, hper _⟩
    have hne : ∀ a, 0 < a → a < k → P (j + a) ≠ P j := by
      intro a ha hak h
      have := hPinj a 0 hak hk0 (by simpa using h)
      omega
    rcases hv with rfl | rfl
    · exact ⟨hmem d, hne d (by omega) hd⟩
    · exact ⟨hmem (d + 1), by simpa [add_assoc] using hne (d + 1) (by omega) (by omega)⟩
  · intro v hv hvc
    obtain ⟨i, hi, rfl⟩ := (hS v).1 hv
    obtain ⟨o, ho, ho0, hPo⟩ : ∃ o < k, 0 < o ∧ P (j + o) = P i := by
      rcases le_or_gt j i with hji | hji
      · refine ⟨i - j, by omega, ?_, by rw [Nat.add_sub_cancel' hji]⟩
        rcases Nat.eq_zero_or_pos (i - j) with h | h
        · exact absurd (by rw [show i = j by omega]) hvc
        · exact h
      · refine ⟨i + k - j, by omega, by omega, ?_⟩
        rw [show j + (i + k - j) = i + k by omega, ← hper (i + k), Nat.add_mod_right,
          Nat.mod_eq_of_lt hi]
    rcases Nat.mod_two_eq_zero_or_one o with he | ho1
    · refine ⟨q ((j + (o - 1)) % k), ⟨o - 1, by omega, by omega, rfl⟩, ?_⟩
      rw [hends, Sym2.mem_iff, show j + (o - 1) + 1 = j + o by omega, hPo]
      exact Or.inr rfl
    · refine ⟨q ((j + o) % k), ⟨o, ho, ho1, rfl⟩, ?_⟩
      rw [hends, Sym2.mem_iff, hPo]
      exact Or.inl rfl
  · rintro e ⟨d, hd, hodd, rfl⟩
    exact ⟨_, Nat.mod_lt _ hk0, rfl⟩

theorem p54_mem_none (G : Multigraph V E) (S : Set V) (f : {e : E // e ∉ G.edgesWithin S}) :
    none ∈ (G.shrink S).ends f ↔ ∃ w ∈ G.ends f.1, w ∈ S := by
  simp only [Multigraph.shrink, Sym2.mem_map]
  constructor
  · rintro ⟨w, hw, h⟩
    refine ⟨w, hw, ?_⟩
    by_contra hS
    rw [dif_neg hS] at h
    simp at h
  · rintro ⟨w, hw, hS⟩
    exact ⟨w, hw, by rw [dif_pos hS]⟩

theorem p54_mem_some (G : Multigraph V E) (S : Set V) (f : {e : E // e ∉ G.edgesWithin S})
    (v : V) (hv : v ∉ S) :
    some ⟨v, hv⟩ ∈ (G.shrink S).ends f ↔ v ∈ G.ends f.1 := by
  simp only [Multigraph.shrink, Sym2.mem_map]
  constructor
  · rintro ⟨w, hw, h⟩
    by_cases hS : w ∈ S
    · rw [dif_pos hS] at h; simp at h
    · rw [dif_neg hS] at h
      have : w = v := congrArg Subtype.val (Option.some_injective _ h)
      exact this ▸ hw
  · intro h
    exact ⟨v, h, by rw [dif_neg hv]⟩

theorem p54_not_diag (G : Multigraph V E) (S : Set V) (f : {e : E // e ∉ G.edgesWithin S})
    (h : ¬ ((G.shrink S).ends f).IsDiag) : ¬ (G.ends f.1).IsDiag := fun hd =>
  h (by simp only [Multigraph.shrink]; exact hd.map)

theorem p54_solution {V : Type u_1} {E : Type u_2} [Finite V] [Finite E] (G : Multigraph V E) {x : V}
    (C : G.Path x x) (hC : C.IsOddCircuit) (M' : Set {e : E // e ∉ G.edgesWithin C.nodeSet})
    (hM' : (G.shrink C.nodeSet).IsMatching M') :
    ∃ M : Set E, G.IsMatching M ∧ M ⊆ (Subtype.val '' M') ∪ C.edgeSet ∧
      (G.exposedNodes M).ncard = ((G.shrink C.nodeSet).exposedNodes M').ncard := by
  classical
  obtain ⟨⟨_, hnd, hlen1⟩, hodd⟩ := hC
  set k := C.edges.length with hk
  have hlen : C.length = k := rfl
  have hk1 : 1 ≤ k := hlen1
  have hk2 : k % 2 = 1 := Nat.odd_iff.1 hodd
  have hk0 : 0 < k := hk1
  have hnslen : C.nodes.length = k + 1 := p54_nodes_length C
  set e0 : E := C.edges[0]'hk0
  let P : ℕ → V := fun i => C.nodes.getD (i % k) x
  let q : ℕ → E := fun i => C.edges.getD i e0
  have hper : ∀ i, P (i % k) = P i := fun i => by simp only [P, Nat.mod_mod]
  have hPlt : ∀ i < k, P i = C.nodes.getD i x := fun i hi => by simp only [P, Nat.mod_eq_of_lt hi]
  have hinj : ∀ a b, a < k → b < k → P a = P b → a = b := by
    intro a b ha hb h
    rw [hPlt a ha, hPlt b hb, List.getD_eq_getElem _ _ (by omega),
      List.getD_eq_getElem _ _ (by omega)] at h
    have hdl : C.nodes.dropLast.length = k := by simp [hnslen]
    have h' : C.nodes.dropLast[a]'(by omega) = C.nodes.dropLast[b]'(by omega) := by
      simpa using h
    exact (hnd.getElem_inj_iff).1 h'
  have hS : ∀ v, v ∈ C.nodeSet ↔ ∃ i < k, P i = v := by
    intro v
    simp only [Multigraph.Path.nodeSet, Set.mem_ofPred_eq]
    rw [List.mem_iff_getElem]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.lt_or_ge i k with hik | hik
      · exact ⟨i, hik, by rw [hPlt i hik, List.getD_eq_getElem]⟩
      · refine ⟨0, hk0, ?_⟩
        have hik' : i = k := by omega
        subst hik'
        rw [hPlt 0 hk0, p54_nodes_zero]
        have := p54_nodes_last C x
        rw [List.getD_eq_getElem _ _ hi] at this
        exact this.symm
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, by omega, by rw [hPlt i hi, List.getD_eq_getElem]⟩
  have hq : ∀ i < k, G.ends (q i) = s(P i, P (i + 1)) := by
    intro i hi
    simp only [q]
    rw [p54_ends C x e0 i hi, hPlt i hi]
    congr 1
    rcases Nat.lt_or_ge (i + 1) k with h | h
    · rw [hPlt _ h]
    · have : i + 1 = k := by omega
      rw [this, p54_nodes_last, ← hper, Nat.mod_self, hPlt 0 hk0, p54_nodes_zero]
  have hxS : x ∈ C.nodeSet := (hS x).2 ⟨0, hk0, by rw [hPlt 0 hk0, p54_nodes_zero]⟩
  -- choose `c`
  have hexp : ∀ u, u ∈ (G.shrink C.nodeSet).exposedNodes M' ↔ ∀ f ∈ M', u ∉ (G.shrink C.nodeSet).ends f := by
    intro u; simp [Multigraph.exposedNodes, Multigraph.Covers]
  obtain ⟨c, hcS, hcuniq, hcexp, hccov⟩ : ∃ c ∈ C.nodeSet,
      (∀ f ∈ M', ∀ v ∈ G.ends f.1, v ∈ C.nodeSet → v = c) ∧
      (none ∈ (G.shrink C.nodeSet).exposedNodes M' → ∀ f ∈ M', c ∉ G.ends f.1) ∧
      (none ∉ (G.shrink C.nodeSet).exposedNodes M' → ∃ f ∈ M', c ∈ G.ends f.1) := by
    by_cases h0 : ∃ f ∈ M', none ∈ (G.shrink C.nodeSet).ends f
    · obtain ⟨f0, hf0, hn⟩ := h0
      obtain ⟨w, hw, hwS⟩ := (p54_mem_none G C.nodeSet f0).1 hn
      refine ⟨w, hwS, ?_, ?_, fun _ => ⟨f0, hf0, hw⟩⟩
      · intro f hf v hv hvS
        have hff : f = f0 := hM'.2 f hf f0 hf0 none ((p54_mem_none G C.nodeSet f).2 ⟨v, hv, hvS⟩) hn
        subst hff
        by_contra hvw
        apply f.2
        intro u hu
        rw [(Sym2.mem_and_mem_iff hvw).1 ⟨hv, hw⟩, Sym2.mem_iff] at hu
        rcases hu with rfl | rfl
        · exact hvS
        · exact hwS
      · intro hne
        exact absurd hn ((hexp none).1 hne f0 hf0)
    · push Not at h0
      refine ⟨x, hxS, ?_, ?_, ?_⟩
      · intro f hf v hv hvS
        exact absurd ((p54_mem_none G C.nodeSet f).2 ⟨v, hv, hvS⟩) (h0 f hf)
      · intro _ f hf hc
        exact h0 f hf ((p54_mem_none G C.nodeSet f).2 ⟨x, hc, hxS⟩)
      · intro hne
        exact absurd ((hexp none).2 h0) hne
  obtain ⟨j, hj, rfl⟩ := (hS c).1 hcS
  obtain ⟨hD1, hD2, hD3, hD4, hD5⟩ := p54_core G C.nodeSet P q k j hk2 hj hper hinj hS hq
  set D : Set E := {e | ∃ d < k, d % 2 = 1 ∧ e = q ((j + d) % k)} with hD
  refine ⟨Subtype.val '' M' ∪ D, ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro e (⟨f, hf, rfl⟩ | he)
    · exact p54_not_diag G C.nodeSet f (hM'.1 f hf)
    · exact hD1 e he
  · have hmix : ∀ f ∈ M', ∀ e ∈ D, ∀ v, v ∈ G.ends f.1 → v ∈ G.ends e → False := by
      intro f hf e he v hvf hve
      obtain ⟨hvS, hvc⟩ := hD3 e he v hve
      exact hvc (hcuniq f hf v hvf hvS)
    rintro e (⟨f, hf, rfl⟩ | he) e' (⟨f', hf', rfl⟩ | he') v hv hv'
    · by_cases hvS : v ∈ C.nodeSet
      · have h1 := (p54_mem_none G C.nodeSet f).2 ⟨v, hv, hvS⟩
        have h2 := (p54_mem_none G C.nodeSet f').2 ⟨v, hv', hvS⟩
        rw [hM'.2 f hf f' hf' none h1 h2]
      · have h1 := (p54_mem_some G C.nodeSet f v hvS).2 hv
        have h2 := (p54_mem_some G C.nodeSet f' v hvS).2 hv'
        rw [hM'.2 f hf f' hf' _ h1 h2]
    · exact (hmix f hf e' he' v hv hv').elim
    · exact (hmix f' hf' e he v hv' hv).elim
    · exact hD2 e he e' he' v hv hv'
  · rintro e (h | he)
    · exact Or.inl h
    · right
      obtain ⟨i, hi, rfl⟩ := hD5 e he
      show C.edges.getD i e0 ∈ C.edges
      rw [List.getD_eq_getElem _ _ hi]
      exact List.getElem_mem _
  · set M := Subtype.val '' M' ∪ D
    let π : V → Option {v : V // v ∉ C.nodeSet} := fun v => if h : v ∈ C.nodeSet then none else some ⟨v, h⟩
    have hGexp : ∀ v, v ∈ G.exposedNodes M ↔ ∀ e ∈ M, v ∉ G.ends e := by
      intro v; simp [Multigraph.exposedNodes, Multigraph.Covers]
    -- inside `C.nodeSet`, only `P j` can be exposed
    have hSexp : ∀ v ∈ C.nodeSet, v ∈ G.exposedNodes M → v = P j := by
      intro v hvS hv
      by_contra hne
      obtain ⟨e, he, hve⟩ := hD4 v hvS hne
      exact (hGexp v).1 hv e (Or.inr he) hve
    have himg : π '' G.exposedNodes M = (G.shrink C.nodeSet).exposedNodes M' := by
      ext u
      constructor
      · rintro ⟨v, hv, rfl⟩
        rw [hexp]
        intro f hf hfu
        by_cases hvS : v ∈ C.nodeSet
        · simp only [π, dif_pos hvS] at hfu
          have hvc := hSexp v hvS hv
          have hnexp : none ∉ (G.shrink C.nodeSet).exposedNodes M' := fun h => (hexp none).1 h f hf hfu
          obtain ⟨f0, hf0, hc0⟩ := hccov hnexp
          exact (hGexp v).1 hv f0.1 (Or.inl ⟨f0, hf0, rfl⟩) (hvc ▸ hc0)
        · simp only [π, dif_neg hvS] at hfu
          exact (hGexp v).1 hv f.1 (Or.inl ⟨f, hf, rfl⟩) ((p54_mem_some G C.nodeSet f v hvS).1 hfu)
      · intro hu
        rcases u with _ | ⟨v, hvS⟩
        · refine ⟨P j, ?_, by simp [π, hcS]⟩
          rw [hGexp]
          rintro e (⟨f, hf, rfl⟩ | he) hce
          · exact hcexp hu f hf hce
          · exact (hD3 e he _ hce).2 rfl
        · refine ⟨v, ?_, by simp [π, hvS]⟩
          rw [hGexp]
          rintro e (⟨f, hf, rfl⟩ | he) hve
          · exact (hexp _).1 hu f hf ((p54_mem_some G C.nodeSet f v hvS).2 hve)
          · exact hvS (hD3 e he v hve).1
    have hinjon : Set.InjOn π (G.exposedNodes M) := by
      intro v hv w hw h
      by_cases hvS : v ∈ C.nodeSet <;> by_cases hwS : w ∈ C.nodeSet
      · rw [hSexp v hvS hv, hSexp w hwS hw]
      · simp [π, hvS, hwS] at h
      · simp [π, hvS, hwS] at h
      · simp only [π, dif_neg hvS, dif_neg hwS, Option.some.injEq, Subtype.mk.injEq] at h
        exact h
    rw [← himg, hinjon.ncard_image]

theorem solution {V : Type u_1} {E : Type u_2} [Finite V] [Finite E] (G : Multigraph V E) {x : V}
    (C : G.Path x x) (hC : C.IsOddCircuit) :
    ((G.matchingNumber : ℚ) ≥
        ((G.shrink C.nodeSet).matchingNumber : ℚ) + ((C.nodeSet.ncard : ℚ) - 1) / 2) ∧
      G.deficiency ≤ (G.shrink C.nodeSet).deficiency := by
  classical
  have hdef : G.deficiency ≤ (G.shrink C.nodeSet).deficiency := by
    obtain ⟨M', hM', hcard⟩ := Nat.sInf_mem (s := {n : ℕ | ∃ M : Set _,
      (G.shrink C.nodeSet).IsMatching M ∧ ((G.shrink C.nodeSet).exposedNodes M).ncard = n})
      ⟨_, ∅, ⟨by simp, by simp⟩, rfl⟩
    obtain ⟨M, hM, -, heq⟩ := p54_solution G C hC M' hM'
    have e : (G.shrink C.nodeSet).deficiency = ((G.shrink C.nodeSet).exposedNodes M').ncard :=
      hcard.symm
    rw [e, ← heq]
    exact Nat.sInf_le ⟨M, hM, rfl⟩
  refine ⟨?_, hdef⟩
  have h1 := tb_def_add G
  have h2 := tb_def_add (G.shrink C.nodeSet)
  have h3 : Nat.card (Option {v : V // v ∉ C.nodeSet}) + C.nodeSet.ncard = Nat.card V + 1 := by
    rw [Finite.card_option, ← Set.ncard_add_ncard_compl C.nodeSet]
    have : Nat.card {v : V // v ∉ C.nodeSet} = (C.nodeSetᶜ).ncard :=
      (Nat.card_coe_set_eq (C.nodeSetᶜ))
    omega
  have q1 : (G.deficiency : ℚ) + 2 * G.matchingNumber = Nat.card V := by exact_mod_cast h1
  have q2 : ((G.shrink C.nodeSet).deficiency : ℚ) + 2 * (G.shrink C.nodeSet).matchingNumber =
      Nat.card (Option {v : V // v ∉ C.nodeSet}) := by exact_mod_cast h2
  have q3 : (Nat.card (Option {v : V // v ∉ C.nodeSet}) : ℚ) + C.nodeSet.ncard =
      Nat.card V + 1 := by exact_mod_cast h3
  have q4 : (G.deficiency : ℚ) ≤ (G.shrink C.nodeSet).deficiency := by exact_mod_cast hdef
  linarith

end
