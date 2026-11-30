-- Prove2me | solution 1 for MildHamilton.Main.lemma_4_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:28:32.40262+00:00
-- url     : https://prove2.me/submissions/0ef59758-5f2d-4b74-b186-5be4bf256848

import Mathlib
open SimpleGraph
namespace MHx_GR
variable {V : Type*} [DecidableEq V]

lemma cycle_of_two_paths (G : SimpleGraph V) {a b : V} (p q : G.Walk a b)
    (hp : p.IsPath) (hq : q.IsPath) (hne : p ≠ q) :
    ∃ (z : V) (c : G.Walk z z), c.IsCycle ∧ c.length ≤ p.length + q.length := by
  classical
  let s : Set (Sym2 V) := {e | e ∈ p.edges ∨ e ∈ q.edges}
  let K := SimpleGraph.fromEdgeSet s
  have hKG : K ≤ G := by
    intro x y hxy
    rw [SimpleGraph.fromEdgeSet_adj] at hxy
    rcases hxy.1 with h | h
    · exact p.edges_subset_edgeSet h
    · exact q.edges_subset_edgeSet h
  have hpK : ∀ e ∈ p.edges, e ∈ K.edgeSet := by
    intro e he
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact ⟨Or.inl he, G.not_isDiag_of_mem_edgeSet (p.edges_subset_edgeSet he)⟩
  have hqK : ∀ e ∈ q.edges, e ∈ K.edgeSet := by
    intro e he
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact ⟨Or.inr he, G.not_isDiag_of_mem_edgeSet (q.edges_subset_edgeSet he)⟩
  have hnotacyc : ¬ K.IsAcyclic := by
    intro hK
    have := SimpleGraph.isAcyclic_iff_path_unique.mp hK ⟨p.transfer K hpK, hp.transfer hpK⟩
      ⟨q.transfer K hqK, hq.transfer hqK⟩
    have heq : p.transfer K hpK = q.transfer K hqK := congrArg Subtype.val this
    apply hne
    let f : K.Walk a b → G.Walk a b := fun w =>
      w.transfer G (fun e he => SimpleGraph.edgeSet_mono hKG (w.edges_subset_edgeSet he))
    have h1 := congrArg f heq
    simp only [f, SimpleGraph.Walk.transfer_transfer, SimpleGraph.Walk.transfer_self] at h1
    exact h1
  rw [SimpleGraph.IsAcyclic] at hnotacyc
  push Not at hnotacyc
  obtain ⟨z, c, hc⟩ := hnotacyc
  refine ⟨z, c.mapLe hKG, (SimpleGraph.Walk.isCycle_mapLe hKG).mpr hc, ?_⟩
  rw [SimpleGraph.Walk.length_mapLe, ← SimpleGraph.Walk.length_edges,
    ← List.toFinset_card_of_nodup hc.edges_nodup, ← SimpleGraph.Walk.length_edges,
    ← SimpleGraph.Walk.length_edges, ← List.length_append]
  refine le_trans (Finset.card_le_card ?_) (List.toFinset_card_le _)
  intro e he
  rw [List.mem_toFinset] at he ⊢
  have := c.edges_subset_edgeSet he
  rw [SimpleGraph.edgeSet_fromEdgeSet] at this
  rcases this.1 with h | h
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ h

lemma getVert_one_cons (G : SimpleGraph V) {u v w : V} (h : G.Adj u v) (p : G.Walk v w) :
    (SimpleGraph.Walk.cons h p).getVert 1 = v := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_zero]

open Classical in
lemma short_cycle [Fintype V] (Γ : SimpleGraph V) (W : Finset V) (k h : ℕ) (r : V) (hr : r ∈ W)
    (hdeg : ∀ v ∈ W, k ≤ (W.filter (Γ.Adj v)).card) (hbig : Fintype.card V < (k - 1) ^ h) :
    ∃ (z : V) (c : Γ.Walk z z), c.IsCycle ∧ c.length ≤ 2 * h := by
  by_contra hno
  push Not at hno
  have uniq : ∀ (a b : V) (p q : Γ.Walk a b), p.IsPath → q.IsPath → p.length ≤ h → q.length ≤ h →
      p = q := by
    intro a b p q hp hq hpl hql
    by_contra hne
    obtain ⟨z, c, hc, hcl⟩ := cycle_of_two_paths Γ p q hp hq hne
    have := hno z c hc
    omega
  let B : ℕ → Finset V := fun j => W.filter (fun v => ∃ p : Γ.Walk v r, p.IsPath ∧ p.length = j)
  let N' : ℕ → V → Finset V := fun j v => (W.filter (Γ.Adj v)).filter
    (fun w => ∀ p : Γ.Walk v r, p.IsPath → p.length = j → w ∉ p.support)
  -- support lemma
  have hA : ∀ (v : V) (p : Γ.Walk v r), p.IsPath → p.length ≤ h →
      ((W.filter (Γ.Adj v)).filter (fun w => w ∈ p.support)).card ≤ 1 := by
    intro v p hp hpl
    cases p with
    | nil =>
      rw [Finset.card_le_one]
      intro a ha
      simp only [Finset.mem_filter, SimpleGraph.Walk.support_nil, List.mem_singleton] at ha
      exact (Γ.irrefl (ha.2 ▸ ha.1.2)).elim
    | @cons _ v' _ hvv' q =>
      rw [Finset.card_le_one]
      have key : ∀ a ∈ (W.filter (Γ.Adj v)).filter (fun w => w ∈ (SimpleGraph.Walk.cons hvv' q).support),
          a = v' := by
        intro a ha
        simp only [Finset.mem_filter] at ha
        obtain ⟨⟨_, hva⟩, has⟩ := ha
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at has
        rcases has with has | has
        · exact (Γ.irrefl (has ▸ hva)).elim
        by_contra hav'
        rw [SimpleGraph.Walk.cons_isPath_iff] at hp
        let p2 := SimpleGraph.Walk.cons hva (q.dropUntil a has)
        have hp2 : p2.IsPath := by
          rw [SimpleGraph.Walk.cons_isPath_iff]
          exact ⟨hp.1.dropUntil has, fun hv => hp.2 (q.support_dropUntil_subset has hv)⟩
        have hl2 : p2.length ≤ h := by
          simp only [p2, SimpleGraph.Walk.length_cons]
          have := q.length_dropUntil_le has
          simp only [SimpleGraph.Walk.length_cons] at hpl
          omega
        have := uniq _ _ _ _ hp2 ((SimpleGraph.Walk.cons_isPath_iff _ _).mpr hp) hl2 hpl
        have h1 := congrArg (fun w => w.getVert 1) this
        simp only [p2, getVert_one_cons] at h1
        exact hav' h1
      intro a ha b hb
      rw [key a ha, key b hb]
  have hNsub : ∀ j, j < h → ∀ v ∈ B j, N' j v ⊆ B (j + 1) := by
    intro j hj v hv w hw
    simp only [B, N', Finset.mem_filter] at hv hw ⊢
    obtain ⟨p, hp, hpl⟩ := hv.2
    refine ⟨hw.1.1, SimpleGraph.Walk.cons (hw.1.2.symm) p, ?_, by simp [hpl]⟩
    rw [SimpleGraph.Walk.cons_isPath_iff]
    exact ⟨hp, hw.2 p hp hpl⟩
  have hNdisj : ∀ j, j < h → ∀ v ∈ B j, ∀ v' ∈ B j, v ≠ v' → Disjoint (N' j v) (N' j v') := by
    intro j hj v hv v' hv' hne
    rw [Finset.disjoint_left]
    intro w hw hw'
    simp only [B, N', Finset.mem_filter] at hv hv' hw hw'
    obtain ⟨p, hp, hpl⟩ := hv.2
    obtain ⟨p', hp', hpl'⟩ := hv'.2
    have e := uniq _ _ (SimpleGraph.Walk.cons hw.1.2.symm p) (SimpleGraph.Walk.cons hw'.1.2.symm p')
      ((SimpleGraph.Walk.cons_isPath_iff _ _).mpr ⟨hp, hw.2 p hp hpl⟩)
      ((SimpleGraph.Walk.cons_isPath_iff _ _).mpr ⟨hp', hw'.2 p' hp' hpl'⟩)
      (by simp; omega) (by simp; omega)
    have h1 := congrArg (fun w => w.getVert 1) e
    simp only [getVert_one_cons] at h1
    exact hne h1
  have hNcard : ∀ j, j < h → ∀ v ∈ B j, k - 1 ≤ (N' j v).card := by
    intro j hj v hv
    simp only [B, Finset.mem_filter] at hv
    obtain ⟨p0, hp0, hpl0⟩ := hv.2
    have hC : ((W.filter (Γ.Adj v)).filter
        (fun w => ¬ ∀ p : Γ.Walk v r, p.IsPath → p.length = j → w ∉ p.support)).card ≤ 1 := by
      refine le_trans (Finset.card_le_card ?_) (hA v p0 hp0 (by omega))
      intro w hw
      simp only [Finset.mem_filter] at hw ⊢
      push Not at hw
      obtain ⟨p, hp, hpl, hwp⟩ := hw.2
      refine ⟨hw.1, ?_⟩
      have := uniq _ _ p p0 hp hp0 (by omega) (by omega)
      rw [← this]; exact hwp
    have := Finset.card_filter_add_card_filter_not
      (s := W.filter (Γ.Adj v)) (fun w => ∀ p : Γ.Walk v r, p.IsPath → p.length = j → w ∉ p.support)
    have hk := hdeg v hv.1
    simp only [N']
    omega
  have hgrow : ∀ j, j ≤ h → (k - 1) ^ j ≤ (B j).card := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [pow_zero, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, Finset.card_pos]
      exact ⟨r, by simp only [B, Finset.mem_filter]; exact ⟨hr, SimpleGraph.Walk.nil, by simp, rfl⟩⟩
    | succ j ih =>
      intro hj
      have ih' := ih (by omega)
      calc (k - 1) ^ (j + 1) = (k - 1) ^ j * (k - 1) := pow_succ _ _
        _ ≤ (B j).card * (k - 1) := Nat.mul_le_mul_right _ ih'
        _ = ∑ v ∈ B j, (k - 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ v ∈ B j, (N' j v).card := Finset.sum_le_sum (hNcard j (by omega))
        _ = ((B j).biUnion (N' j)).card := by
            rw [Finset.card_biUnion]
            intro v hv v' hv' hne
            exact hNdisj j (by omega) v hv v' hv' hne
        _ ≤ (B (j + 1)).card := by
            apply Finset.card_le_card
            intro w hw
            rw [Finset.mem_biUnion] at hw
            obtain ⟨v, hv, hw⟩ := hw
            exact hNsub j (by omega) v hv hw
  have := hgrow h le_rfl
  have := Finset.card_le_univ (B h)
  omega

lemma maxcut [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ col : V → Bool, ∀ v, G.degree v ≤
      2 * (Finset.univ.filter (fun w => G.Adj v w ∧ col v ≠ col w)).card := by
  let g : (V → Bool) → V → V → ℤ := fun c a b => if G.Adj a b ∧ c a = c b then 1 else 0
  let Φ : (V → Bool) → ℤ := fun c => ∑ a, ∑ b, g c a b
  obtain ⟨col, -, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (V → Bool)) Φ
    Finset.univ_nonempty
  refine ⟨col, fun v => ?_⟩
  let c' := Function.update col v (!col v)
  let e : V → ℤ := fun x => (if G.Adj v x ∧ col v ≠ col x then 1 else 0) -
    (if G.Adj v x ∧ col v = col x then 1 else 0)
  have hpt : ∀ a b, g c' a b = g col a b + ((if a = v then e b else 0) + (if b = v then e a else 0)) := by
    intro a b
    simp only [g, e, c']
    by_cases ha : a = v <;> by_cases hb : b = v
    · subst ha; subst hb; simp
    · subst ha
      simp only [Function.update_self, Function.update_of_ne hb, if_true, if_neg hb, add_zero]
      cases col a <;> cases col b <;> simp
    · subst hb
      simp only [Function.update_self, Function.update_of_ne ha, if_true, if_neg ha, zero_add]
      simp only [G.adj_comm b a]
      cases col a <;> cases col b <;> simp
    · simp [Function.update_of_ne ha, Function.update_of_ne hb, ha, hb]
  have k1 : ∑ a, ∑ b, (if a = v then e b else 0) = ∑ b, e b := by
    rw [Finset.sum_comm]; simp
  have k2 : ∑ a, ∑ b, (if b = v then e a else 0) = ∑ a, e a := by simp
  have hΦ : Φ c' = Φ col + 2 * ∑ x, e x := by
    simp only [Φ, hpt, Finset.sum_add_distrib, k1, k2]
    ring
  have hle := hmin c' (Finset.mem_univ _)
  have hsum : 0 ≤ ∑ x, e x := by linarith
  simp only [e, Finset.sum_sub_distrib, Finset.sum_boole] at hsum
  have hdeg : G.degree v = (Finset.univ.filter (fun w => G.Adj v w ∧ col v ≠ col w)).card +
      (Finset.univ.filter (fun w => G.Adj v w ∧ col v = col w)).card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
      ← Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (G.Adj v)) (fun w => col v ≠ col w)]
    simp only [Finset.filter_filter, ne_eq, not_not]
  have : ((Finset.univ.filter (fun w => G.Adj v w ∧ col v = col w)).card : ℤ) ≤
      (Finset.univ.filter (fun w => G.Adj v w ∧ col v ≠ col w)).card := by linarith
  omega

open Classical in
lemma deg_sum_erase (Γ : SimpleGraph V) (W : Finset V) (v : V) (hv : v ∈ W) :
    ∑ a ∈ W, (W.filter (Γ.Adj a)).card =
      ∑ a ∈ W.erase v, ((W.erase v).filter (Γ.Adj a)).card + 2 * (W.filter (Γ.Adj v)).card := by
  rw [← Finset.add_sum_erase W _ hv]
  have h1 : ∀ a ∈ W.erase v, (W.filter (Γ.Adj a)).card =
      ((W.erase v).filter (Γ.Adj a)).card + if Γ.Adj a v then 1 else 0 := by
    intro a ha
    conv_lhs => rw [← Finset.insert_erase hv]
    rw [Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem]; simp
    · rfl
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_boole]
  have h2 : ((W.erase v).filter (fun a => Γ.Adj a v)).card = (W.filter (Γ.Adj v)).card := by
    congr 1
    ext a
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨_, ha⟩, h⟩; exact ⟨ha, h.symm⟩
    · rintro ⟨ha, h⟩; exact ⟨⟨fun e => Γ.irrefl (e ▸ h), ha⟩, h.symm⟩
  simp only [Nat.cast_id] at h2 ⊢
  rw [h2]; ring

open Classical in
lemma core (Γ : SimpleGraph V) (Y : Finset V) (m : ℕ)
    (hY : 2 * m * Y.card < ∑ a ∈ Y, (Y.filter (Γ.Adj a)).card) :
    ∃ W ⊆ Y, W.Nonempty ∧ ∀ v ∈ W, m < (W.filter (Γ.Adj v)).card := by
  let cands := Y.powerset.filter (fun W => 2 * m * W.card < ∑ a ∈ W, (W.filter (Γ.Adj a)).card)
  have hY' : Y ∈ cands := by simp [cands, hY]
  obtain ⟨W, hW, hmin⟩ := Finset.exists_min_image cands Finset.card ⟨Y, hY'⟩
  simp only [cands, Finset.mem_filter, Finset.mem_powerset] at hW
  refine ⟨W, hW.1, ?_, ?_⟩
  · rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp at hW
  · intro v hv
    by_contra hlt
    push Not at hlt
    have hid := deg_sum_erase Γ W v hv
    have hc : W.erase v ∈ cands := by
      simp only [cands, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨(Finset.erase_subset _ _).trans hW.1, ?_⟩
      rw [Finset.card_erase_of_mem hv]
      have h2 := hW.2
      have hpos : 1 ≤ W.card := Finset.card_pos.mpr ⟨v, hv⟩
      have : 2 * m * (W.card - 1) + 2 * m = 2 * m * W.card := by
        rw [← Nat.mul_succ]; congr 1; omega
      nlinarith
    have := hmin _ hc
    rw [Finset.card_erase_of_mem hv] at this
    have hpos : 1 ≤ W.card := Finset.card_pos.mpr ⟨v, hv⟩
    omega

lemma parity_walk (Γ : SimpleGraph V) (col : V → Bool) (hcol : ∀ a b, Γ.Adj a b → col a ≠ col b) :
    ∀ {a b : V} (p : Γ.Walk a b), (Even p.length ↔ col a = col b) := by
  intro a b p
  induction p with
  | nil => simp
  | @cons a b' c h q ih =>
    rw [SimpleGraph.Walk.length_cons, Nat.even_add_one, ih]
    have := hcol _ _ h
    cases ha : col a <;> cases hb : col b' <;> cases hc : col c <;> simp_all

lemma support_notMem (Γ : SimpleGraph V) (X : Finset V) (hX : ∀ a b, Γ.Adj a b → a ∉ X ∧ b ∉ X) :
    ∀ {a b : V} (p : Γ.Walk a b), a ∉ X → ∀ x ∈ p.support, x ∉ X := by
  intro a b p
  induction p with
  | nil => intro ha x hx; simp at hx; exact hx ▸ ha
  | cons h q ih =>
    intro ha x hx
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with hx | hx
    · exact hx ▸ ha
    · exact ih (hX _ _ h).2 x hx

lemma start_notMem (Γ : SimpleGraph V) (X : Finset V) (hX : ∀ a b, Γ.Adj a b → a ∉ X ∧ b ∉ X) :
    ∀ {a b : V} (p : Γ.Walk a b), ¬ p.Nil → a ∉ X := by
  intro a b p hp
  cases p with
  | nil => exact absurd SimpleGraph.Walk.Nil.nil hp
  | cons h q => exact (hX _ _ h).1

lemma card_union_supports [Fintype V] (G : SimpleGraph V) (B : ℝ) :
    ∀ Ls : List (Σ u : V, G.Walk u u), (∀ a ∈ Ls, (a.2.support.length : ℝ) ≤ B) →
      ((Finset.univ.filter (fun v => ∃ b ∈ Ls, v ∈ b.2.support)).card : ℝ) ≤ Ls.length * B := by
  intro Ls
  induction Ls with
  | nil => intro _; simp
  | cons a Ls ih =>
    intro hB
    have h1 := ih (fun b hb => hB b (List.mem_cons_of_mem _ hb))
    have h2 := hB a List.mem_cons_self
    have hsub : Finset.univ.filter (fun v => ∃ b ∈ a :: Ls, v ∈ b.2.support) ⊆
        a.2.support.toFinset ∪ Finset.univ.filter (fun v => ∃ b ∈ Ls, v ∈ b.2.support) := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons] at hv
      obtain ⟨b, hb, hvb⟩ := hv
      rcases hb with rfl | hb
      · exact Finset.mem_union_left _ (List.mem_toFinset.mpr hvb)
      · exact Finset.mem_union_right _ (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨b, hb, hvb⟩)
    have h3 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h4 := List.toFinset_card_le a.2.support
    have h5 : ((Finset.univ.filter (fun v => ∃ b ∈ a :: Ls, v ∈ b.2.support)).card : ℝ) ≤
        a.2.support.length + (Finset.univ.filter (fun v => ∃ b ∈ Ls, v ∈ b.2.support)).card := by
      exact_mod_cast h3.trans (Nat.add_le_add_right h4 _)
    rw [List.length_cons]; push_cast
    linarith

open Classical in
lemma new_cycle [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℝ) (hD : 100 ≤ D)
    (hmin : D ≤ (G.minDegree : ℝ)) (hmax : (G.maxDegree : ℝ) ≤ 2 * D) (col : V → Bool)
    (hcol : ∀ v, G.degree v ≤ 2 * (Finset.univ.filter (fun w => G.Adj v w ∧ col v ≠ col w)).card)
    (hn : (101 : ℝ) ≤ Fintype.card V) (hL2 : 2 ≤ Real.log (Fintype.card V))
    (Ls : List (Σ u : V, G.Walk u u))
    (hgood : ∀ a ∈ Ls, (a.2.length : ℝ) ≤ 3 * Real.log (Fintype.card V))
    (hlen : (Ls.length : ℝ) < (Fintype.card V : ℝ) / (100 * Real.log (Fintype.card V))) :
    ∃ a : Σ u : V, G.Walk u u, a.2.IsCycle ∧ Even a.2.length ∧
      (a.2.length : ℝ) ≤ 3 * Real.log (Fintype.card V) ∧
      ∀ b ∈ Ls, List.Disjoint a.2.support b.2.support := by
  set n := Fintype.card V with hn_def
  set L := Real.log (n : ℝ) with hL_def
  have hnpos : (0 : ℝ) < n := by linarith
  have hLpos : 0 < L := by linarith
  set X := Finset.univ.filter (fun v => ∃ b ∈ Ls, v ∈ b.2.support) with hX_def
  have hX : (X.card : ℝ) ≤ Ls.length * (3 * L + 1) := by
    apply card_union_supports G (3 * L + 1) Ls
    intro a ha
    rw [SimpleGraph.Walk.length_support]; push_cast; linarith [hgood a ha]
  have hXn : (X.card : ℝ) < n / 10 := by
    have h1 : (Ls.length : ℝ) * (3 * L + 1) < n / (100 * L) * (3 * L + 1) :=
      mul_lt_mul_of_pos_right hlen (by linarith)
    have h2 : (n : ℝ) / (100 * L) * (3 * L + 1) = 3 * n / 100 + n / (100 * L) := by
      field_simp
    have h3 : (n : ℝ) / (100 * L) ≤ n / 200 :=
      div_le_div_of_nonneg_left hnpos.le (by norm_num) (by linarith)
    linarith
  let Γ : SimpleGraph V :=
    { Adj := fun a b => G.Adj a b ∧ col a ≠ col b ∧ a ∉ X ∧ b ∉ X
      symm := ⟨fun _ _ h => ⟨h.1.symm, Ne.symm h.2.1, h.2.2.2, h.2.2.1⟩⟩
      loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩ }
  have hΓG : Γ ≤ G := fun _ _ h => h.1
  have hΓX : ∀ a b, Γ.Adj a b → a ∉ X ∧ b ∉ X := fun _ _ h => ⟨h.2.2.1, h.2.2.2⟩
  have hΓcol : ∀ a b, Γ.Adj a b → col a ≠ col b := fun _ _ h => h.2.1
  set Y := Xᶜ with hY_def
  have hYX : (Y.card : ℝ) + X.card = n := by
    rw [Finset.card_compl]
    have := Finset.card_le_univ X
    rw [Nat.cast_sub this]; simp [n]
  -- step (i)
  have hi : ∀ a ∈ Y, (Finset.univ.filter (fun w => G.Adj a w ∧ col a ≠ col w)).card ≤
      (Y.filter (Γ.Adj a)).card + (X.filter (G.Adj a)).card := by
    intro a ha
    refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    rw [Finset.mem_union]
    by_cases hwX : w ∈ X
    · exact Or.inr (Finset.mem_filter.mpr ⟨hwX, hw.1⟩)
    · refine Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hwX, ?_⟩)
      exact ⟨hw.1, hw.2, Finset.mem_compl.mp ha, hwX⟩
  -- step (ii)
  have hii : ∑ a ∈ Y, (X.filter (G.Adj a)).card ≤ ∑ x ∈ X, G.degree x := by
    have e1 : ∑ a ∈ Y, (X.filter (G.Adj a)).card = ∑ x ∈ X, (Y.filter (fun a => G.Adj a x)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [e1]
    apply Finset.sum_le_sum
    intro x _
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    apply Finset.card_le_card
    intro a ha
    simp only [Finset.mem_filter] at ha
    exact (SimpleGraph.mem_neighborFinset _ _ _).mpr ha.2.symm
  have hiii : (∑ x ∈ X, G.degree x : ℝ) ≤ X.card * (2 * D) := by
    have : ∀ x ∈ X, (G.degree x : ℝ) ≤ 2 * D := fun x _ =>
      le_trans (by exact_mod_cast G.degree_le_maxDegree x) hmax
    calc (∑ x ∈ X, G.degree x : ℝ) ≤ ∑ x ∈ X, 2 * D := Finset.sum_le_sum this
      _ = X.card * (2 * D) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hiv : (Y.card : ℝ) * D ≤
      2 * ∑ a ∈ Y, ((Finset.univ.filter (fun w => G.Adj a w ∧ col a ≠ col w)).card : ℝ) := by
    rw [Finset.mul_sum]
    calc (Y.card : ℝ) * D = ∑ a ∈ Y, D := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ a ∈ Y, 2 * ((Finset.univ.filter (fun w => G.Adj a w ∧ col a ≠ col w)).card : ℝ) := by
        apply Finset.sum_le_sum
        intro a _
        have h1 := hcol a
        have h2 := G.minDegree_le_degree a
        have : (G.degree a : ℝ) ≤ 2 * (Finset.univ.filter (fun w => G.Adj a w ∧ col a ≠ col w)).card := by
          exact_mod_cast h1
        have : (G.minDegree : ℝ) ≤ G.degree a := by exact_mod_cast h2
        linarith
  have hsumi : (∑ a ∈ Y, ((Finset.univ.filter (fun w => G.Adj a w ∧ col a ≠ col w)).card : ℝ)) ≤
      (∑ a ∈ Y, ((Y.filter (Γ.Adj a)).card : ℝ)) + ∑ a ∈ Y, ((X.filter (G.Adj a)).card : ℝ) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro a ha
    exact_mod_cast hi a ha
  have hii' : (∑ a ∈ Y, ((X.filter (G.Adj a)).card : ℝ)) ≤ ∑ x ∈ X, (G.degree x : ℝ) := by
    exact_mod_cast hii
  have hcore : 2 * 3 * Y.card < ∑ a ∈ Y, (Y.filter (Γ.Adj a)).card := by
    have hYge : (9 : ℝ) * n / 10 < Y.card := by linarith
    have hm1 : (D / 2 - 6) * (9 * n / 10) ≤ (D / 2 - 6) * Y.card :=
      mul_le_mul_of_nonneg_left hYge.le (by linarith)
    have hm2 : D * X.card < D * (n / 10) := mul_lt_mul_of_pos_left hXn (by linarith)
    have hm3 : 100 * (n : ℝ) ≤ D * n := mul_le_mul_of_nonneg_right hD hnpos.le
    have : (2 * 3 * Y.card : ℝ) < ∑ a ∈ Y, ((Y.filter (Γ.Adj a)).card : ℝ) := by nlinarith
    exact_mod_cast this
  obtain ⟨W, hWY, hWne, hWdeg⟩ := core Γ Y 3 (by convert hcore)
  obtain ⟨r, hr⟩ := hWne
  set h := ⌈L⌉₊ with hh_def
  have hhpos : 0 < h := Nat.ceil_pos.mpr hLpos
  have hbig : n < (4 - 1) ^ h := by
    have e1 : (n : ℝ) = Real.exp L := (Real.exp_log hnpos).symm
    have e2 : Real.exp L ≤ Real.exp h := Real.exp_le_exp.mpr (Nat.le_ceil L)
    have e3 : Real.exp (h : ℝ) = Real.exp 1 ^ h := by
      rw [← Real.exp_nat_mul]; ring_nf
    have e4 : Real.exp 1 ^ h < (3 : ℝ) ^ h :=
      pow_lt_pow_left₀ (lt_trans Real.exp_one_lt_d9 (by norm_num)) (Real.exp_pos 1).le hhpos.ne'
    have : (n : ℝ) < (3 : ℝ) ^ h := by linarith
    exact_mod_cast this
  obtain ⟨z, c, hc, hcl⟩ := short_cycle Γ W 4 h r hr (fun v hv => hWdeg v hv) hbig
  refine ⟨⟨z, c.mapLe hΓG⟩, (SimpleGraph.Walk.isCycle_mapLe hΓG).mpr hc, ?_, ?_, ?_⟩
  · simp only [SimpleGraph.Walk.length_mapLe]
    exact (parity_walk Γ col hΓcol c).mpr rfl
  · simp only [SimpleGraph.Walk.length_mapLe]
    have h1 : (h : ℝ) < L + 1 := Nat.ceil_lt_add_one hLpos.le
    have h2 : (c.length : ℝ) ≤ 2 * h := by exact_mod_cast hcl
    linarith
  · intro b hb x hx1 hx2
    simp only [SimpleGraph.Walk.support_mapLe_eq_support] at hx1
    have hz := start_notMem Γ X hΓX c hc.not_nil
    have hxX := support_notMem Γ X hΓX c hz x hx1
    apply hxX
    simp only [X, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨b, hb, hx2⟩
end MHx_GR

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : ℝ) (hD : 100 ≤ D) (hmin : D ≤ (G.minDegree : ℝ)) (hmax : (G.maxDegree : ℝ) ≤ 2 * D) :
    ∃ (t : ℕ) (u : Fin t → V) (c : ∀ i, G.Walk (u i) (u i)),
      (Fintype.card V : ℝ) / (100 * Real.log (Fintype.card V)) ≤ (t : ℝ) ∧
      (∀ i, (c i).IsCycle ∧ Even (c i).length ∧
        ((c i).length : ℝ) ≤ 3 * Real.log (Fintype.card V)) ∧
      ∀ i j, i ≠ j → List.Disjoint (c i).support (c j).support := by
  have hne : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [SimpleGraph.minDegree_of_subsingleton] at hmin
    norm_num at hmin; linarith
  obtain ⟨v0⟩ := hne
  have hn : (101 : ℝ) ≤ Fintype.card V := by
    have h1 := G.minDegree_le_degree v0
    have h2 := G.degree_lt_card_verts v0
    have : (G.minDegree : ℝ) + 1 ≤ Fintype.card V := by exact_mod_cast (by omega : G.minDegree + 1 ≤ Fintype.card V)
    linarith
  have hL2 : 2 ≤ Real.log (Fintype.card V) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have e3 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    have : Real.exp 1 ^ 2 < 3 ^ 2 :=
      pow_lt_pow_left₀ (lt_trans Real.exp_one_lt_d9 (by norm_num)) (Real.exp_pos 1).le (by norm_num)
    linarith
  obtain ⟨col, hcol⟩ := MHx_GR.maxcut G
  set T := ⌈(Fintype.card V : ℝ) / (100 * Real.log (Fintype.card V))⌉₊ with hT
  have build : ∀ m, m ≤ T → ∃ Ls : List (Σ u : V, G.Walk u u), Ls.length = m ∧
      (∀ a ∈ Ls, a.2.IsCycle ∧ Even a.2.length ∧ (a.2.length : ℝ) ≤ 3 * Real.log (Fintype.card V)) ∧
      Ls.Pairwise (fun a b => List.Disjoint a.2.support b.2.support) := by
    intro m
    induction m with
    | zero => intro _; exact ⟨[], rfl, by simp, List.Pairwise.nil⟩
    | succ m ih =>
      intro hm
      obtain ⟨Ls, hlen, hgood, hpw⟩ := ih (by omega)
      have hlt : (Ls.length : ℝ) < (Fintype.card V : ℝ) / (100 * Real.log (Fintype.card V)) := by
        rw [hlen]; exact Nat.lt_ceil.mp (by omega)
      obtain ⟨a, ha1, ha2, ha3, ha4⟩ := MHx_GR.new_cycle G D hD hmin hmax col hcol hn hL2 Ls
        (fun b hb => (hgood b hb).2.2) hlt
      refine ⟨a :: Ls, by simp [hlen], ?_, List.Pairwise.cons ha4 hpw⟩
      intro b hb
      rw [List.mem_cons] at hb
      rcases hb with rfl | hb
      · exact ⟨ha1, ha2, ha3⟩
      · exact hgood b hb
  obtain ⟨Ls, hlen, hgood, hpw⟩ := build T le_rfl
  refine ⟨T, fun i => (Ls.get (Fin.cast hlen.symm i)).1, fun i => (Ls.get (Fin.cast hlen.symm i)).2,
    Nat.le_ceil _, fun i => hgood _ (List.get_mem _ _), ?_⟩
  intro i j hij
  have hij' : Fin.cast hlen.symm i ≠ Fin.cast hlen.symm j := fun h => hij (Fin.cast_injective _ h)
  rcases lt_or_gt_of_ne hij' with h | h
  · exact List.pairwise_iff_get.mp hpw _ _ h
  · exact (List.pairwise_iff_get.mp hpw _ _ h).symm
