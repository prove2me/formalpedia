-- Prove2me | solution 1 for GalazkaWdowicka2026.flow
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T03:52:21.988198+00:00
-- url     : https://prove2.me/submissions/138b2935-1940-4e31-8195-12e8388dd8ef

import Definitions.hex_56.hex_17.Def_GalazkaWdowicka2026_Defs
import Theorems.hex_e7.hex_d8.Thm_GalazkaWdowicka2026_reduction
import Mathlib

namespace GalazkaWdowicka2026

open Finset

/-- Weak duality for the capacitated cover cost, copied from the accepted forest proof.
This is only the elementary counting inequality, not the general bipartite min--max theorem. -/
lemma bmatching_le_fcost_bridge {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (b : V → ℕ) (M : Finset (Sym2 V))
    (hM : IsBMatching H b M) (X : Finset V) : M.card ≤ fcostB H b X := by
  have hsub : M ⊆ uncovered H X ∪ X.biUnion (fun v => M.filter (fun e => v ∈ e)) := by
    intro e he
    by_cases h : ∃ v ∈ X, v ∈ e
    · obtain ⟨v, hv, hve⟩ := h
      exact mem_union_right _ (mem_biUnion.2 ⟨v, hv, mem_filter.2 ⟨he, hve⟩⟩)
    · refine mem_union_left _ ?_
      simp only [uncovered, mem_filter]
      exact ⟨hM.1 he, fun v hve hvX => h ⟨v, hvX, hve⟩⟩
  calc
    M.card ≤ _ := card_le_card hsub
    _ ≤ (uncovered H X).card + (X.biUnion (fun v => M.filter (fun e => v ∈ e))).card :=
      card_union_le _ _
    _ ≤ (uncovered H X).card + ∑ v ∈ X, b v :=
      Nat.add_le_add_left (card_biUnion_le.trans (sum_le_sum fun v _ => hM.2 v)) _
    _ = fcostB H b X := by rw [fcostB, Nat.add_comm]

lemma fminB_eq_of_min {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (b : V → ℕ) {X : Finset V}
    (hX : ∀ Y, fcostB H b X ≤ fcostB H b Y) :
    sInf (Set.range (fcostB H b)) = fcostB H b X :=
  IsLeast.csInf_eq ⟨⟨X, rfl⟩, by rintro _ ⟨Y, rfl⟩; exact hX Y⟩

lemma bMatchNum_eq_of_certificate {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (b : V → ℕ) {X : Finset V}
    {M : Finset (Sym2 V)} (hM : IsBMatching H b M)
    (heq : fcostB H b X = M.card) :
    sInf (Set.range (fcostB H b)) = bMatchNum H b := by
  have hX : ∀ Y, fcostB H b X ≤ fcostB H b Y := fun Y =>
    heq ▸ bmatching_le_fcost_bridge b M hM Y
  rw [fminB_eq_of_min b hX, heq]
  symm
  apply IsGreatest.csSup_eq
  refine ⟨⟨M, hM, rfl⟩, ?_⟩
  rintro k ⟨N, hN, rfl⟩
  exact (bmatching_le_fcost_bridge b N hN X).trans_eq heq

lemma bMatchNum_eq_of_optimal {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (b : V → ℕ) {X : Finset V}
    {M : Finset (Sym2 V)} (hM : IsBMatching H b M)
    (_hX : ∀ Y, fcostB H b X ≤ fcostB H b Y)
    (heq : fcostB H b X = M.card) :
    sInf (Set.range (fcostB H b)) = bMatchNum H b :=
  bMatchNum_eq_of_certificate b hM heq

lemma exists_min_fcostB {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (b : V → ℕ) :
    ∃ X : Finset V, (∀ Y, fcostB H b X ≤ fcostB H b Y) ∧
      sInf (Set.range (fcostB H b)) = fcostB H b X := by
  have hne : (Set.range (fcostB H b)).Nonempty := ⟨fcostB H b ∅, ⟨∅, rfl⟩⟩
  obtain ⟨X, hX⟩ := Nat.sInf_mem hne
  refine ⟨X, ?_, hX.symm⟩
  intro Y
  calc
    fcostB H b X = sInf (Set.range (fcostB H b)) := hX
    _ ≤ fcostB H b Y := Nat.sInf_le ⟨Y, rfl⟩

lemma exists_max_bmatching {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (b : V → ℕ) :
    ∃ M : Finset (Sym2 V), IsBMatching H b M ∧ M.card = bMatchNum H b ∧
      ∀ N, IsBMatching H b N → N.card ≤ M.card := by
  let S : Set ℕ := {k | ∃ M : Finset (Sym2 V), IsBMatching H b M ∧ M.card = k}
  have hne : S.Nonempty := by
    refine ⟨0, ⟨∅, ⟨empty_subset _, fun v => ?_⟩, rfl⟩⟩
    simp
  have hbdd : BddAbove S := by
    refine ⟨H.edgeFinset.card, ?_⟩
    rintro k ⟨N, hN, rfl⟩
    exact card_le_card hN.1
  obtain ⟨M, hM, hMc⟩ := Nat.sSup_mem hne hbdd
  refine ⟨M, hM, hMc, ?_⟩
  intro N hN
  rw [hMc]
  exact le_csSup hbdd ⟨N, hN, rfl⟩

lemma bMatchNum_le_fminB {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (b : V → ℕ) :
    bMatchNum H b ≤ sInf (Set.range (fcostB H b)) := by
  obtain ⟨M, hM, hMc, _⟩ := exists_max_bmatching (H := H) b
  have hne : (Set.range (fcostB H b)).Nonempty := ⟨fcostB H b ∅, ⟨∅, rfl⟩⟩
  calc
    bMatchNum H b = M.card := hMc.symm
    _ ≤ sInf (Set.range (fcostB H b)) := by
      apply le_csInf hne
      rintro k ⟨X, rfl⟩
      exact bmatching_le_fcost_bridge b M hM X

lemma certificate_of_minmax {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (b : V → ℕ)
    (heq : sInf (Set.range (fcostB H b)) = bMatchNum H b) :
    ∃ (X : Finset V) (M : Finset (Sym2 V)), IsBMatching H b M ∧
      fcostB H b X = M.card := by
  obtain ⟨X, _, hX⟩ := exists_min_fcostB (H := H) b
  obtain ⟨M, hM, hMc, _⟩ := exists_max_bmatching (H := H) b
  exact ⟨X, M, hM, hX.symm.trans (heq.trans hMc.symm)⟩

lemma empty_certificate_of_degree_le {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {b : V → ℕ}
    (hb : ∀ v, H.degree v ≤ b v) :
    IsBMatching H b H.edgeFinset ∧ fcostB H b ∅ = H.edgeFinset.card := by
  refine ⟨⟨subset_rfl, fun v => ?_⟩, ?_⟩
  · have hfilter : H.edgeFinset.filter (fun e => v ∈ e) = H.incidenceFinset v :=
      (H.incidenceFinset_eq_filter v).symm
    rw [hfilter, SimpleGraph.card_incidenceFinset_eq_degree]
    exact hb v
  · simp [fcostB, uncovered]

lemma fcostB_eq_card_of_offset {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (b : V → ℕ) {X : Finset V}
    {M : Finset (Sym2 V)} (hM : IsBMatching H b M) (m n : ℕ)
    (hn : n ≤ M.card + m) (hc : fcostB H b X + m ≤ n) :
    fcostB H b X = M.card := by
  have hdual := bmatching_le_fcost_bridge b M hM X
  omega

/-- Adapter for a relation-König gadget whose matching and cover values both carry
an additive offset (in the simple-b-matching gadget, the offset is the number of base edges). -/
theorem flow_of_offset_certificate {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (r : V → ℕ) (hr : ∀ v, 1 ≤ r v)
    {X : Finset V} {M : Finset (Sym2 V)} (hM : IsBMatching H (fun v => r v + 1) M)
    (m n : ℕ) (hn : n ≤ M.card + m) (hc : fcost H r X + m ≤ n) :
    fmin H r = bMatchNum H (fun v => r v + 1) ∧
    cerNum (corona H r) = R r + bMatchNum H (fun v => r v + 1) := by
  have heq : fcost H r X = M.card :=
    fcostB_eq_card_of_offset (fun v => r v + 1) hM m n hn hc
  have hminmax : fmin H r = bMatchNum H (fun v => r v + 1) := by
    exact bMatchNum_eq_of_certificate (fun v => r v + 1) hM heq
  refine ⟨hminmax, ?_⟩
  rw [(GalazkaWdowicka2026.reduction H r hr).1, hminmax]

/-- Independent final bridge. The equality certificate is the only genuinely new
combinatorial input; global optimality follows from weak duality. -/
theorem flow_of_certificate {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (r : V → ℕ) (hr : ∀ v, 1 ≤ r v)
    {X : Finset V} {M : Finset (Sym2 V)} (hM : IsBMatching H (fun v => r v + 1) M)
    (heq : fcost H r X = M.card) :
    fmin H r = bMatchNum H (fun v => r v + 1) ∧
    cerNum (corona H r) = R r + bMatchNum H (fun v => r v + 1) := by
  have hminmax : fmin H r = bMatchNum H (fun v => r v + 1) := by
    exact bMatchNum_eq_of_certificate (fun v => r v + 1) hM heq
  refine ⟨hminmax, ?_⟩
  rw [(GalazkaWdowicka2026.reduction H r hr).1, hminmax]

theorem flow_of_optimal_pair {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (r : V → ℕ) (hr : ∀ v, 1 ≤ r v)
    {X : Finset V} {M : Finset (Sym2 V)} (hM : IsBMatching H (fun v => r v + 1) M)
    (hX : ∀ Y, fcost H r X ≤ fcost H r Y) (heq : fcost H r X = M.card) :
    fmin H r = bMatchNum H (fun v => r v + 1) ∧
    cerNum (corona H r) = R r + bMatchNum H (fun v => r v + 1) := by
  have hminmax : fmin H r = bMatchNum H (fun v => r v + 1) := by
    exact bMatchNum_eq_of_optimal (fun v => r v + 1) hM hX heq
  refine ⟨hminmax, ?_⟩
  rw [(GalazkaWdowicka2026.reduction H r hr).1, hminmax]

example : fmin (SimpleGraph.cycleGraph 4) (fun _ => 1) =
      bMatchNum (SimpleGraph.cycleGraph 4) (fun _ => 1 + 1) ∧
    cerNum (corona (SimpleGraph.cycleGraph 4) (fun _ => 1)) =
      R (fun _ : Fin 4 => 1) + bMatchNum (SimpleGraph.cycleGraph 4) (fun _ => 1 + 1) := by
  have hc := empty_certificate_of_degree_le
    (H := SimpleGraph.cycleGraph 4) (b := fun _ => 2)
    (fun v => (SimpleGraph.cycleGraph_degree_three_le (n := 1) (v := v)).le)
  refine flow_of_certificate (SimpleGraph.cycleGraph 4) (fun _ => 1)
    (fun _ => Nat.le_refl 1) (X := ∅) (M := (SimpleGraph.cycleGraph 4).edgeFinset) hc.1 ?_
  exact hc.2

#print axioms flow_of_offset_certificate
#print axioms flow_of_certificate
#print axioms flow_of_optimal_pair

end GalazkaWdowicka2026


open Finset

namespace GalazkaWdowicka2026

/-- Number of edges of `M` incident with `v`. -/
def mdeg {V : Type*} [DecidableEq V] (M : Finset (Sym2 V)) (v : V) : ℕ :=
  (M.filter (fun e => v ∈ e)).card

/-- If all uncovered edges occur in `M`, chosen vertices are saturated, and no edge of `M`
has two chosen endpoints, then the weak counting inequality is an equality. -/
lemma card_eq_fcostB_of_certificate {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (b : V → ℕ)
    (M : Finset (Sym2 V)) (X : Finset V)
    (hsub : M ⊆ H.edgeFinset)
    (hunc : uncovered H X ⊆ M)
    (hsat : ∀ v ∈ X, mdeg M v = b v)
    (hXX : ∀ e ∈ M, ∀ v ∈ e, v ∈ X → ∀ w ∈ e, w ∈ X → v ≠ w → False) :
    M.card = fcostB H b X := by
  classical
  let I (v : V) := M.filter (fun e => v ∈ e)
  have hdecomp : M = uncovered H X ∪ X.biUnion I := by
    apply Subset.antisymm
    · intro e he
      by_cases h : ∃ v ∈ X, v ∈ e
      · obtain ⟨v, hvX, hve⟩ := h
        exact mem_union_right _ (mem_biUnion.2 ⟨v, hvX, mem_filter.2 ⟨he, hve⟩⟩)
      · apply mem_union_left
        simp only [uncovered, mem_filter]
        exact ⟨hsub he, fun v hve hvX => h ⟨v, hvX, hve⟩⟩
    · apply union_subset hunc
      intro e he
      obtain ⟨v, hvX, heI⟩ := mem_biUnion.1 he
      exact (mem_filter.1 heI).1
  have hdisjU : Disjoint (uncovered H X) (X.biUnion I) := by
    rw [disjoint_left]
    intro e heU heI
    obtain ⟨v, hvX, heI⟩ := mem_biUnion.1 heI
    have hve : v ∈ e := (mem_filter.1 heI).2
    have heU' := (mem_filter.1 heU).2 v hve
    exact heU' hvX
  have hdisjI : (X : Set V).PairwiseDisjoint I := by
    intro v hv w hw hvw
    rw [Function.onFun, disjoint_left]
    intro e hev hew
    have heM := (mem_filter.1 hev).1
    have hve := (mem_filter.1 hev).2
    have hwe := (mem_filter.1 hew).2
    exact hXX e heM v hve hv w hwe hw hvw
  have hsum : ∑ v ∈ X, (I v).card = ∑ v ∈ X, b v := by
    apply sum_congr rfl
    intro v hv
    simpa only [I, mdeg] using hsat v hv
  rw [hdecomp, card_union_of_disjoint hdisjU, card_biUnion hdisjI, hsum, fcostB,
    Nat.add_comm]

end GalazkaWdowicka2026

namespace GalazkaWdowicka2026

/-- Residual arcs for a simple capacitated matching: forward nonmatching edges from the `p`
class, and backward matching edges from the other class. -/
def residual {V : Type*} [DecidableEq V] (H : SimpleGraph V) (p : V → Prop)
    (M : Finset (Sym2 V)) (x y : V) : Prop := by
  classical
  exact H.Adj x y ∧ if p x then s(x, y) ∉ M else s(x, y) ∈ M

/-- A walk all of whose darts are residual arcs. -/
def IsResidualWalk {V : Type*} [DecidableEq V] {H : SimpleGraph V} (p : V → Prop)
    (M : Finset (Sym2 V)) {x y : V} (w : H.Walk x y) : Prop :=
  ∀ d ∈ w.darts, residual H p M d.fst d.snd

/-- Reachability by residual walks. -/
def ResidualReach {V : Type*} [DecidableEq V] (H : SimpleGraph V) (p : V → Prop)
    (M : Finset (Sym2 V)) (x y : V) : Prop :=
  ∃ w : H.Walk x y, IsResidualWalk p M w

lemma residualReach_refl {V : Type*} [DecidableEq V] (H : SimpleGraph V) (p : V → Prop)
    (M : Finset (Sym2 V)) (x : V) : ResidualReach H p M x x := by
  refine ⟨SimpleGraph.Walk.nil, ?_⟩
  intro d hd
  simp at hd

lemma residualReach_concat {V : Type*} [DecidableEq V] {H : SimpleGraph V} {p : V → Prop}
    {M : Finset (Sym2 V)} {x y z : V} (hxy : ResidualReach H p M x y)
    (hyz : residual H p M y z) : ResidualReach H p M x z := by
  obtain ⟨w, hw⟩ := hxy
  refine ⟨w.concat hyz.1, ?_⟩
  intro d hd
  rw [SimpleGraph.Walk.darts_concat, List.concat_eq_append, List.mem_append] at hd
  rcases hd with hd | hd
  · exact hw d hd
  · rw [List.mem_singleton] at hd
    subst d
    exact hyz

/-- Vertices reachable from an unsaturated vertex of the `p` class. -/
def resS {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) (p : V → Prop)
    (b : V → ℕ) (M : Finset (Sym2 V)) : V → Prop := fun v =>
  ∃ a, p a ∧ mdeg M a < b a ∧ ResidualReach H p M a v

lemma resS_root {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} {p : V → Prop}
    {b : V → ℕ} {M : Finset (Sym2 V)} {a : V} (ha : p a) (hdeg : mdeg M a < b a) :
    resS H p b M a :=
  ⟨a, ha, hdeg, residualReach_refl H p M a⟩

lemma resS_step {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} {p : V → Prop}
    {b : V → ℕ} {M : Finset (Sym2 V)} {x y : V} (hx : resS H p b M x)
    (hxy : residual H p M x y) : resS H p b M y := by
  obtain ⟨a, ha, hdeg, hax⟩ := hx
  exact ⟨a, ha, hdeg, residualReach_concat hax hxy⟩

/-- The cut `X=(A\S)∪(B∩S)` associated with a residual reachable set. -/
noncomputable def resX {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) (p : V → Prop)
    (b : V → ℕ) (M : Finset (Sym2 V)) : Finset V := by
  classical
  exact univ.filter (fun v => if p v then ¬resS H p b M v else resS H p b M v)

lemma mem_resX_iff {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) (p : V → Prop)
    (b : V → ℕ) (M : Finset (Sym2 V)) (v : V) :
    v ∈ resX H p b M ↔ (p v ∧ ¬resS H p b M v) ∨ (¬p v ∧ resS H p b M v) := by
  classical
  by_cases hv : p v <;> simp [resX, hv]

end GalazkaWdowicka2026

namespace GalazkaWdowicka2026

lemma not_resS_of_mem_resX_left {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {p : V → Prop} {b : V → ℕ} {M : Finset (Sym2 V)} {v : V}
    (hv : v ∈ resX H p b M) (hp : p v) : ¬resS H p b M v := by
  have h := (mem_resX_iff H p b M v).1 hv
  tauto

lemma resS_of_mem_resX_right {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {p : V → Prop} {b : V → ℕ} {M : Finset (Sym2 V)} {v : V}
    (hv : v ∈ resX H p b M) (hp : ¬p v) : resS H p b M v := by
  have h := (mem_resX_iff H p b M v).1 hv
  tauto

lemma resS_of_notMem_resX_left {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {p : V → Prop} {b : V → ℕ} {M : Finset (Sym2 V)} {v : V}
    (hv : v ∉ resX H p b M) (hp : p v) : resS H p b M v := by
  by_contra hs
  exact hv ((mem_resX_iff H p b M v).2 (Or.inl ⟨hp, hs⟩))

lemma not_resS_of_notMem_resX_right {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {p : V → Prop} {b : V → ℕ} {M : Finset (Sym2 V)} {v : V}
    (hv : v ∉ resX H p b M) (hp : ¬p v) : ¬resS H p b M v := by
  intro hs
  exact hv ((mem_resX_iff H p b M v).2 (Or.inr ⟨hp, hs⟩))

/-- If no residual path joins two unsaturated vertices on opposite sides, its reachable cut
is an exact min-cut certificate for the current `b`-matching. -/
lemma residual_cut_certificate {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (p : V → Prop) (b : V → ℕ)
    (hbi : ∀ {x y : V}, H.Adj x y → (p x ↔ ¬p y)) (M : Finset (Sym2 V))
    (hM : IsBMatching H b M)
    (hno : ∀ a z, p a → ¬p z → mdeg M a < b a → mdeg M z < b z →
      ¬ResidualReach H p M a z) :
    M.card = fcostB H b (resX H p b M) := by
  classical
  have hsat : ∀ v ∈ resX H p b M, mdeg M v = b v := by
    intro v hv
    apply Nat.le_antisymm (hM.2 v)
    by_contra hle
    have hlt : mdeg M v < b v := Nat.lt_of_not_ge hle
    by_cases hp : p v
    · exact not_resS_of_mem_resX_left hv hp (resS_root hp hlt)
    · obtain ⟨a, ha, hdega, hreach⟩ := resS_of_mem_resX_right hv hp
      exact hno a v ha hp hdega hlt hreach
  have hlocal : ∀ {x y : V}, H.Adj x y → s(x, y) ∈ M →
      x ∈ resX H p b M → y ∈ resX H p b M → False := by
    intro x y hadj heM hx hy
    by_cases hp : p x
    · have hpy : ¬p y := (hbi hadj).1 hp
      have hnSx := not_resS_of_mem_resX_left hx hp
      have hSy := resS_of_mem_resX_right hy hpy
      apply hnSx
      apply resS_step hSy
      refine ⟨hadj.symm, ?_⟩
      simpa [hpy, Sym2.eq_swap] using heM
    · have hpy : p y := by
        by_contra hny
        exact hp ((hbi hadj).2 hny)
      have hSx := resS_of_mem_resX_right hx hp
      have hnSy := not_resS_of_mem_resX_left hy hpy
      apply hnSy
      apply resS_step hSx
      exact ⟨hadj, by simpa [hp] using heM⟩
  have hunc : uncovered H (resX H p b M) ⊆ M := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      have he' := (mem_filter.1 he)
      have hadj : H.Adj x y := SimpleGraph.mem_edgeFinset.1 he'.1
      have hx : x ∉ resX H p b M := he'.2 x (by simp)
      have hy : y ∉ resX H p b M := he'.2 y (by simp)
      by_contra heM
      by_cases hp : p x
      · have hpy : ¬p y := (hbi hadj).1 hp
        have hSx := resS_of_notMem_resX_left hx hp
        have hnSy := not_resS_of_notMem_resX_right hy hpy
        apply hnSy
        apply resS_step hSx
        exact ⟨hadj, by simpa [hp] using heM⟩
      · have hpy : p y := by
          by_contra hny
          exact hp ((hbi hadj).2 hny)
        have hnSx := not_resS_of_notMem_resX_right hx hp
        have hSy := resS_of_notMem_resX_left hy hpy
        apply hnSx
        apply resS_step hSy
        refine ⟨hadj.symm, ?_⟩
        simpa [hpy, Sym2.eq_swap] using heM
  have hXX : ∀ e ∈ M, ∀ v ∈ e, v ∈ resX H p b M →
      ∀ w ∈ e, w ∈ resX H p b M → v ≠ w → False := by
    intro e heM v hve hv w hwe hw hvw
    have heH := hM.1 heM
    induction e using Sym2.ind with
    | _ x y =>
      have hadj : H.Adj x y := SimpleGraph.mem_edgeFinset.1 heH
      simp only [Sym2.mem_iff] at hve hwe
      rcases hve with rfl | rfl <;> rcases hwe with rfl | rfl
      · exact hvw rfl
      · exact hlocal hadj heM hv hw
      · exact hlocal hadj.symm (by simpa [Sym2.eq_swap] using heM) hv hw
      · exact hvw rfl
  exact card_eq_fcostB_of_certificate H b M (resX H p b M) hM.1 hunc hsat hXX

end GalazkaWdowicka2026

namespace GalazkaWdowicka2026

open scoped symmDiff

lemma card_symmDiff_add_two_inter {α : Type*} [DecidableEq α] (A B : Finset α) :
    (A ∆ B).card + 2 * (A ∩ B).card = A.card + B.card := by
  have hd : Disjoint (A \ B) (B \ A) := by
    rw [disjoint_left]
    aesop
  rw [Finset.symmDiff_def, card_union_of_disjoint hd]
  have hA := card_sdiff_add_card_inter A B
  have hB := card_sdiff_add_card_inter B A
  rw [inter_comm B A] at hB
  omega

lemma edgeSet_fromEdgeSet_of_subset {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {M : Finset (Sym2 V)}
    (hM : M ⊆ H.edgeFinset) :
    (SimpleGraph.fromEdgeSet (M : Set (Sym2 V))).edgeSet = (M : Set (Sym2 V)) := by
  rw [SimpleGraph.edgeSet_fromEdgeSet]
  ext e
  simp only [Set.mem_diff]
  constructor
  · exact And.left
  · intro he
    refine ⟨he, ?_⟩
    intro hd
    exact H.not_isDiag_of_mem_edgeFinset (hM he) hd

lemma mdeg_eq_degree_fromEdgeSet {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {M : Finset (Sym2 V)}
    (hM : M ⊆ H.edgeFinset) (v : V) :
    mdeg M v = (SimpleGraph.fromEdgeSet (M : Set (Sym2 V))).degree v := by
  let G := SimpleGraph.fromEdgeSet (M : Set (Sym2 V))
  letI : Fintype G.edgeSet := G.fintypeEdgeSet
  have hE : G.edgeFinset = M := by
    ext e
    rw [SimpleGraph.mem_edgeFinset, edgeSet_fromEdgeSet_of_subset hM]
    rfl
  rw [← G.card_incidenceFinset_eq_degree, G.incidenceFinset_eq_filter, hE]
  rfl

end GalazkaWdowicka2026

open Finset
open scoped symmDiff

namespace Bip

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

lemma edge_countP_darts (l : List G.Dart) (v : V) :
    (l.map SimpleGraph.Dart.edge).countP (fun e => decide (v ∈ e)) =
      l.countP (fun d => decide (d.fst = v)) +
        l.countP (fun d => decide (d.snd = v)) := by
  induction l with
  | nil => rfl
  | cons d l ih =>
      simp only [List.map_cons, List.countP_cons, ih]
      by_cases hf : d.fst = v <;> by_cases hs : d.snd = v <;>
        simp_all [SimpleGraph.Dart.edge, Sym2.mem_iff, hf, hs] <;> (try omega) <;> aesop

lemma walk_countP_fst {a b : V} (p : G.Walk a b) (v : V) :
    p.darts.countP (fun d => decide (d.fst = v)) = p.support.dropLast.count v := by
  rw [← p.map_fst_darts, List.count_eq_countP]
  simp only [List.countP_map, Function.comp_def]
  rfl

lemma walk_countP_snd {a b : V} (p : G.Walk a b) (v : V) :
    p.darts.countP (fun d => decide (d.snd = v)) = p.support.tail.count v := by
  rw [← p.map_snd_darts, List.count_eq_countP]
  simp only [List.countP_map, Function.comp_def]
  rfl

lemma path_incidence_card {a b : V} {p : G.Walk a b} (hp : p.IsPath) (v : V) :
    (p.edges.toFinset.filter (fun e => v ∈ e)).card =
      (if v ∈ p.support.dropLast then 1 else 0) +
        (if v ∈ p.support.tail then 1 else 0) := by
  rw [hp.isTrail.edges_nodup.card_eq_countP, p.edges_eq_map_darts,
    edge_countP_darts, walk_countP_fst, walk_countP_snd]
  rw [List.Nodup.count (hp.support_nodup.sublist (List.dropLast_sublist _)),
    List.Nodup.count (hp.support_nodup.sublist (List.tail_sublist _))]


lemma edge_countP_darts_pred (l : List G.Dart) (Q : Sym2 V → Prop)
    [DecidablePred Q] (v : V) :
    (l.map SimpleGraph.Dart.edge).countP (fun e => decide (v ∈ e ∧ Q e)) =
      l.countP (fun d => decide (d.fst = v ∧ Q d.edge)) +
        l.countP (fun d => decide (d.snd = v ∧ Q d.edge)) := by
  induction l with
  | nil => rfl
  | cons d l ih =>
      simp only [List.map_cons, List.countP_cons, ih]
      by_cases hf : d.fst = v <;> by_cases hs : d.snd = v <;>
        by_cases hq : Q d.edge <;>
        simp_all [SimpleGraph.Dart.edge, Sym2.mem_iff, hf, hs, hq] <;>
        (try omega) <;> aesop

lemma path_selected_card_in {a b : V} {p : G.Walk a b} (hp : p.IsPath)
    (Q : Sym2 V → Prop) [DecidablePred Q] (v : V)
    (hout : ∀ d ∈ p.darts, d.fst = v → ¬ Q d.edge)
    (hin : ∀ d ∈ p.darts, d.snd = v → Q d.edge) :
    (p.edges.toFinset.filter (fun e => v ∈ e ∧ Q e)).card =
      if v ∈ p.support.tail then 1 else 0 := by
  rw [hp.isTrail.edges_nodup.card_eq_countP, p.edges_eq_map_darts,
    edge_countP_darts_pred]
  have hz : p.darts.countP (fun d => decide (d.fst = v ∧ Q d.edge)) = 0 := by
    rw [List.countP_eq_zero]
    intro d hd
    intro hP
    exact hout d hd (of_decide_eq_true hP).1 (of_decide_eq_true hP).2
  have he : p.darts.countP (fun d => decide (d.snd = v ∧ Q d.edge)) =
      p.darts.countP (fun d => decide (d.snd = v)) := by
    apply List.countP_congr
    intro d hd
    by_cases hs : d.snd = v
    · simp [hs, hin d hd hs]
    · simp [hs]
  rw [hz, he, walk_countP_snd, List.Nodup.count
    (hp.support_nodup.sublist (List.tail_sublist _)), Nat.zero_add]

lemma path_selected_card_out {a b : V} {p : G.Walk a b} (hp : p.IsPath)
    (Q : Sym2 V → Prop) [DecidablePred Q] (v : V)
    (hout : ∀ d ∈ p.darts, d.fst = v → Q d.edge)
    (hin : ∀ d ∈ p.darts, d.snd = v → ¬ Q d.edge) :
    (p.edges.toFinset.filter (fun e => v ∈ e ∧ Q e)).card =
      if v ∈ p.support.dropLast then 1 else 0 := by
  rw [hp.isTrail.edges_nodup.card_eq_countP, p.edges_eq_map_darts,
    edge_countP_darts_pred]
  have hz : p.darts.countP (fun d => decide (d.snd = v ∧ Q d.edge)) = 0 := by
    rw [List.countP_eq_zero]
    intro d hd
    intro hP
    exact hin d hd (of_decide_eq_true hP).1 (of_decide_eq_true hP).2
  have he : p.darts.countP (fun d => decide (d.fst = v ∧ Q d.edge)) =
      p.darts.countP (fun d => decide (d.fst = v)) := by
    apply List.countP_congr
    intro d hd
    by_cases hs : d.fst = v
    · simp [hs, hout d hd hs]
    · simp [hs]
  rw [hz, he, walk_countP_fst, List.Nodup.count
    (hp.support_nodup.sublist (List.dropLast_sublist _)), Nat.add_zero]

lemma card_symmDiff_balance {α : Type*} [DecidableEq α] (A B : Finset α) :
    (A ∆ B).card + (A ∩ B).card = A.card + (B \ A).card := by
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint]
  · have h := Finset.card_sdiff_add_card_inter A B
    omega
  · apply Finset.disjoint_left.2
    intro x hx hy
    simp only [Finset.mem_sdiff] at hx hy
    exact hx.2 hy.1


lemma mem_tail_support_iff {a b : V} {p : G.Walk a b} (hp : p.IsPath) (v : V) :
    v ∈ p.support.tail ↔ v ∈ p.support ∧ v ≠ a := by
  constructor
  · intro hv
    have hn := hp.support_nodup
    rw [← p.cons_tail_support, List.nodup_cons] at hn
    refine ⟨List.mem_of_mem_tail hv, ?_⟩
    rintro rfl
    exact hn.1 hv
  · rintro ⟨hv, hva⟩
    exact (p.mem_support_iff.mp hv).resolve_left hva

lemma mem_dropLast_support_iff {a b : V} {p : G.Walk a b} (hp : p.IsPath) (v : V) :
    v ∈ p.support.dropLast ↔ v ∈ p.support ∧ v ≠ b := by
  constructor
  · intro hv
    have hn := hp.support_nodup
    rw [← p.dropLast_support_concat] at hn
    rw [List.nodup_append] at hn
    refine ⟨List.mem_of_mem_dropLast hv, ?_⟩
    intro hvb
    exact (hn.2.2 v hv v (by simpa [hvb])) rfl
  · rintro ⟨hv, hvb⟩
    apply List.mem_dropLast_of_mem_of_ne_getLast hv
    simpa [p.getLast_support] using hvb


def residual (H : SimpleGraph V) (A : Finset V) (M : Finset (Sym2 V)) : V → V → Prop :=
  fun u v => H.Adj u v ∧
    ((u ∈ A ∧ v ∉ A ∧ s(u, v) ∉ M) ∨ (u ∉ A ∧ v ∈ A ∧ s(u, v) ∈ M))

def mdeg (M : Finset (Sym2 V)) (v : V) : ℕ := (M.filter (fun e => v ∈ e)).card

lemma residual_out_left {A : Finset V} {M : Finset (Sym2 V)} {u v : V} (h : residual G A M u v) (hu : u ∈ A) :
    s(u, v) ∉ M := by
  rcases h.2 with ⟨_, _, hM⟩ | ⟨hu', _, _⟩
  · exact hM
  · exact (hu' hu).elim

lemma residual_out_right {A : Finset V} {M : Finset (Sym2 V)} {u v : V} (h : residual G A M u v) (hu : u ∉ A) :
    s(u, v) ∈ M := by
  rcases h.2 with ⟨hu', _, _⟩ | ⟨_, _, hM⟩
  · exact (hu hu').elim
  · exact hM

lemma residual_in_left {A : Finset V} {M : Finset (Sym2 V)} {u v : V} (h : residual G A M u v) (hv : v ∈ A) :
    s(u, v) ∈ M := by
  rcases h.2 with ⟨_, hv', _⟩ | ⟨_, _, hM⟩
  · exact (hv' hv).elim
  · exact hM

lemma residual_in_right {A : Finset V} {M : Finset (Sym2 V)} {u v : V} (h : residual G A M u v) (hv : v ∉ A) :
    s(u, v) ∉ M := by
  rcases h.2 with ⟨_, _, hM⟩ | ⟨_, hv', _⟩
  · exact hM
  · exact (hv hv').elim

lemma path_on_left {a z : V} {p : G.Walk a z} (hp : p.IsPath)
    (A : Finset V) (M : Finset (Sym2 V))
    (hdir : ∀ d ∈ p.darts, residual G A M d.fst d.snd) {v : V} (hv : v ∈ A) :
    ((p.edges.toFinset.filter (fun e => v ∈ e)).filter (fun e => e ∈ M)).card =
      if v ∈ p.support.tail then 1 else 0 := by
  rw [Finset.filter_filter]
  apply path_selected_card_in hp (fun e => e ∈ M) v
  · intro d hd hfst
    change s(d.fst, d.snd) ∉ M
    exact residual_out_left (hdir d hd) (by rwa [hfst])
  · intro d hd hsnd
    change s(d.fst, d.snd) ∈ M
    exact residual_in_left (hdir d hd) (by rwa [hsnd])

lemma path_off_left {a z : V} {p : G.Walk a z} (hp : p.IsPath)
    (A : Finset V) (M : Finset (Sym2 V))
    (hdir : ∀ d ∈ p.darts, residual G A M d.fst d.snd) {v : V} (hv : v ∈ A) :
    ((p.edges.toFinset.filter (fun e => v ∈ e)).filter (fun e => e ∉ M)).card =
      if v ∈ p.support.dropLast then 1 else 0 := by
  rw [Finset.filter_filter]
  apply path_selected_card_out hp (fun e => e ∉ M) v
  · intro d hd hfst
    change s(d.fst, d.snd) ∉ M
    exact residual_out_left (hdir d hd) (by rwa [hfst])
  · intro d hd hsnd
    simp only [not_not]
    change s(d.fst, d.snd) ∈ M
    exact residual_in_left (hdir d hd) (by rwa [hsnd])

lemma path_on_right {a z : V} {p : G.Walk a z} (hp : p.IsPath)
    (A : Finset V) (M : Finset (Sym2 V))
    (hdir : ∀ d ∈ p.darts, residual G A M d.fst d.snd) {v : V} (hv : v ∉ A) :
    ((p.edges.toFinset.filter (fun e => v ∈ e)).filter (fun e => e ∈ M)).card =
      if v ∈ p.support.dropLast then 1 else 0 := by
  rw [Finset.filter_filter]
  apply path_selected_card_out hp (fun e => e ∈ M) v
  · intro d hd hfst
    change s(d.fst, d.snd) ∈ M
    exact residual_out_right (hdir d hd) (by rwa [hfst])
  · intro d hd hsnd
    change s(d.fst, d.snd) ∉ M
    exact residual_in_right (hdir d hd) (by rwa [hsnd])

lemma path_off_right {a z : V} {p : G.Walk a z} (hp : p.IsPath)
    (A : Finset V) (M : Finset (Sym2 V))
    (hdir : ∀ d ∈ p.darts, residual G A M d.fst d.snd) {v : V} (hv : v ∉ A) :
    ((p.edges.toFinset.filter (fun e => v ∈ e)).filter (fun e => e ∉ M)).card =
      if v ∈ p.support.tail then 1 else 0 := by
  rw [Finset.filter_filter]
  apply path_selected_card_in hp (fun e => e ∉ M) v
  · intro d hd hfst
    simp only [not_not]
    change s(d.fst, d.snd) ∈ M
    exact residual_out_right (hdir d hd) (by rwa [hfst])
  · intro d hd hsnd
    change s(d.fst, d.snd) ∉ M
    exact residual_in_right (hdir d hd) (by rwa [hsnd])


lemma residual_walk_balance {a z : V} (p : G.Walk a z) (A : Finset V)
    (M : Finset (Sym2 V)) :
    (∀ d ∈ p.darts, residual G A M d.fst d.snd) →
      p.darts.countP (fun d => decide (d.edge ∉ M)) + (if z ∈ A then 1 else 0) =
        p.darts.countP (fun d => decide (d.edge ∈ M)) + (if a ∈ A then 1 else 0) := by
  induction p with
  | nil => intro; rfl
  | @cons u v w h q ih =>
      intro hdir
      have huv : residual G A M u v := hdir ⟨(u, v), h⟩ (by simp)
      have hi := ih (fun d hd => hdir d (by simp [hd]))
      simp only [SimpleGraph.Walk.darts_cons, List.countP_cons]
      rcases huv.2 with hlr | hrl
      · simp [SimpleGraph.Dart.edge, hlr.1, hlr.2.1, hlr.2.2] at hi ⊢
        omega
      · simp [SimpleGraph.Dart.edge, hrl.1, hrl.2.1, hrl.2.2] at hi ⊢
        omega

lemma path_off_card {a z : V} {p : G.Walk a z} (hp : p.IsPath)
    (A : Finset V) (M : Finset (Sym2 V))
    (hdir : ∀ d ∈ p.darts, residual G A M d.fst d.snd)
    (ha : a ∈ A) (hz : z ∉ A) :
    (p.edges.toFinset.filter (fun e => e ∉ M)).card =
      (p.edges.toFinset.filter (fun e => e ∈ M)).card + 1 := by
  rw [hp.isTrail.edges_nodup.card_eq_countP, hp.isTrail.edges_nodup.card_eq_countP,
    p.edges_eq_map_darts, List.countP_map, List.countP_map]
  simpa only [Function.comp_def, if_neg hz, if_pos ha, Nat.add_zero] using
    residual_walk_balance p A M hdir


lemma mdeg_symmDiff_balance (M P : Finset (Sym2 V)) (v : V) :
    mdeg (M ∆ P) v +
        ((P.filter (fun e => v ∈ e)).filter (fun e => e ∈ M)).card =
      mdeg M v + ((P.filter (fun e => v ∈ e)).filter (fun e => e ∉ M)).card := by
  let I : Sym2 V → Prop := fun e => v ∈ e
  have hb := card_symmDiff_balance (M.filter I) (P.filter I)
  have hf : (M ∆ P).filter I = M.filter I ∆ P.filter I := by
    ext e
    simp only [Finset.mem_filter, mem_symmDiff]
    tauto
  have hi : ((P.filter I).filter (fun e => e ∈ M)) = M.filter I ∩ P.filter I := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_inter]
    tauto
  have hd : ((P.filter I).filter (fun e => e ∉ M)) = P.filter I \ M.filter I := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    tauto
  change ((M ∆ P).filter I).card + _ = (M.filter I).card + _
  rw [hf, hi, hd]
  exact hb

section Augment
variable [Fintype V] [DecidableRel G.Adj]

lemma augment_residual_path {a z : V} {p : G.Walk a z} (hp : p.IsPath)
    (A : Finset V) (M : Finset (Sym2 V)) (b : V → ℕ)
    (hdir : ∀ d ∈ p.darts, residual G A M d.fst d.snd)
    (ha : a ∈ A) (hz : z ∉ A) (haz_free : mdeg M a < b a)
    (hz_free : mdeg M z < b z)
    (hsub : M ⊆ G.edgeFinset) (hdeg : ∀ v, mdeg M v ≤ b v) :
    (M ∆ p.edges.toFinset) ⊆ G.edgeFinset ∧
      (∀ v, mdeg (M ∆ p.edges.toFinset) v ≤ b v) ∧
      (M ∆ p.edges.toFinset).card = M.card + 1 := by
  have haz : a ≠ z := by
    intro h
    subst z
    exact hz ha
  have hP : p.edges.toFinset ⊆ G.edgeFinset := by
    intro e he
    rw [List.mem_toFinset, p.edges_eq_map_darts, List.mem_map] at he
    obtain ⟨d, hd, rfl⟩ := he
    exact SimpleGraph.mem_edgeFinset.2 (hdir d hd).1
  have hPsub : (M ∆ p.edges.toFinset) ⊆ G.edgeFinset := by
    intro e he
    rw [mem_symmDiff] at he
    rcases he with ⟨he, _⟩ | ⟨he, _⟩
    · exact hsub he
    · exact hP he
  have hlocal (v : V) :
      mdeg (M ∆ p.edges.toFinset) v +
          ((p.edges.toFinset.filter (fun e => v ∈ e)).filter (fun e => e ∈ M)).card =
        mdeg M v + ((p.edges.toFinset.filter (fun e => v ∈ e)).filter (fun e => e ∉ M)).card :=
    mdeg_symmDiff_balance M p.edges.toFinset v
  have hcapacity (v : V) : mdeg (M ∆ p.edges.toFinset) v ≤ b v := by
    by_cases hva : v = a
    · subst v
      have hb := hlocal a
      rw [path_on_left hp A M hdir ha, path_off_left hp A M hdir ha] at hb
      have ho : a ∈ p.support.dropLast := (mem_dropLast_support_iff hp a).2 ⟨by simp, haz⟩
      have hi : a ∉ p.support.tail := by simp [mem_tail_support_iff hp]
      simp [ho, hi] at hb
      omega
    by_cases hvz : v = z
    · subst v
      have hb := hlocal z
      rw [path_on_right hp A M hdir hz, path_off_right hp A M hdir hz] at hb
      have ho : z ∉ p.support.dropLast := by simp [mem_dropLast_support_iff hp]
      have hi : z ∈ p.support.tail := (mem_tail_support_iff hp z).2 ⟨by simp, Ne.symm haz⟩
      simp [ho, hi] at hb
      omega
    have heq : (if v ∈ p.support.dropLast then 1 else 0) =
        (if v ∈ p.support.tail then 1 else 0) := by
      simp only [mem_dropLast_support_iff hp, mem_tail_support_iff hp]
      by_cases hs : v ∈ p.support <;> simp [hs, hva, hvz]
    by_cases hvA : v ∈ A
    · have hb := hlocal v
      rw [path_on_left hp A M hdir hvA, path_off_left hp A M hdir hvA, ← heq] at hb
      have := hdeg v
      omega
    · have hb := hlocal v
      rw [path_on_right hp A M hdir hvA, path_off_right hp A M hdir hvA, heq] at hb
      have := hdeg v
      omega
  have hc := card_symmDiff_balance M p.edges.toFinset
  have hi : M ∩ p.edges.toFinset = p.edges.toFinset.filter (fun e => e ∈ M) := by
    ext e
    simp only [Finset.mem_inter, Finset.mem_filter]
    tauto
  have hd : p.edges.toFinset \ M = p.edges.toFinset.filter (fun e => e ∉ M) := by
    ext e
    simp only [Finset.mem_sdiff, Finset.mem_filter]
  rw [hi, hd, path_off_card hp A M hdir ha hz] at hc
  refine ⟨hPsub, hcapacity, ?_⟩
  omega

end Augment

#check Finset.card_sdiff_add_card_inter
#check Finset.card_union_of_disjoint
#check List.Nodup.count

end Bip

namespace GalazkaWdowicka2026

lemma exists_total_bipartition_audit {V : Type*} [DecidableEq V] (H : SimpleGraph V)
    (hH : H.Colorable 2) :
    ∃ p : V → Prop, ∀ {x y : V}, H.Adj x y → (p x ↔ ¬p y) := by
  obtain ⟨c, hc⟩ := hH
  let p : V → Prop := fun x => c x = 0
  refine ⟨p, ?_⟩
  intro x y hxy
  have hne : c x ≠ c y := hc hxy
  have hxlt : (c x).val < 2 := (c x).isLt
  have hylt : (c y).val < 2 := (c y).isLt
  dsimp [p]
  omega

open Classical in
lemma residual_to_fintype {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {p : V → Prop} {M : Finset (Sym2 V)} {x y : V}
    (hbi : ∀ {x y : V}, H.Adj x y → (p x ↔ ¬p y))
    (hres : residual H p M x y) :
    Bip.residual H (Finset.univ.filter p) M x y := by
  classical
  by_cases hx : p x
  · have hy : ¬p y := (hbi hres.1).1 hx
    have hoff : s(x,y) ∉ M := by simpa [residual, hx] using hres.2
    exact ⟨hres.1, Or.inl ⟨by simpa using hx, by simpa using hy, hoff⟩⟩
  · have hy : p y := by
      have hh := hbi hres.1
      tauto
    have hon : s(x,y) ∈ M := by simpa [residual, hx] using hres.2
    exact ⟨hres.1, Or.inr ⟨by simpa using hx, by simpa using hy, hon⟩⟩

/-- A maximum simple b-matching on a bipartite graph has an exactly matching fcost certificate. -/
theorem exists_certificate_of_bipartite_audit {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hH : H.Colorable 2) (b : V → ℕ) :
    ∃ (X : Finset V) (M : Finset (Sym2 V)), IsBMatching H b M ∧
      fcostB H b X = M.card := by
  classical
  obtain ⟨M, hM, hMc, hmax⟩ := exists_max_bmatching (H := H) b
  obtain ⟨p, hp⟩ := exists_total_bipartition_audit H hH
  have hno : ∀ a z, p a → ¬p z → mdeg M a < b a → mdeg M z < b z →
      ¬ResidualReach H p M a z := by
    intro a z ha hz haf hzf ⟨w, hw⟩
    let q := w.toPath
    have hdir : ∀ d ∈ (q : H.Walk a z).darts,
        Bip.residual H (Finset.univ.filter p) M d.fst d.snd := by
      intro d hd
      apply residual_to_fintype hp
      exact hw d (w.darts_toPath_subset_darts hd)
    have haug := Bip.augment_residual_path q.isPath (Finset.univ.filter p) M b hdir
      (by simpa using ha) (by simpa using hz) (by simpa [Bip.mdeg, mdeg] using haf)
      (by simpa [Bip.mdeg, mdeg] using hzf) hM.1 (by simpa [Bip.mdeg, mdeg] using hM.2)
    have hN : IsBMatching H b (M ∆ (q : H.Walk a z).edges.toFinset) :=
      ⟨haug.1, by simpa [Bip.mdeg, mdeg] using haug.2.1⟩
    have hle := hmax _ hN
    omega
  refine ⟨resX H p b M, M, hM, ?_⟩
  exact (residual_cut_certificate H p b hp M hM hno).symm

#print axioms exists_certificate_of_bipartite_audit

end GalazkaWdowicka2026

open GalazkaWdowicka2026

/-- Exact target assembly, using the checked maximum-matching residual certificate above. -/
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (r : V → ℕ) (hr : ∀ v, 1 ≤ r v) (hH : H.Colorable 2) :
    fmin H r = bMatchNum H (fun v => r v + 1) ∧
    cerNum (corona H r) = R r + bMatchNum H (fun v => r v + 1) := by
  obtain ⟨X, M, hM, heq⟩ := exists_certificate_of_bipartite_audit H hH (fun v => r v + 1)
  exact flow_of_certificate H r hr hM heq

#print axioms solution
