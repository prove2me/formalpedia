-- Prove2me | solution 1 for ForgetAlt.lemma_3_15
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:20:22.226028+00:00
-- url     : https://prove2.me/submissions/bcb61e06-47ff-4b42-992d-f1c474dbfc48

import Mathlib
import Definitions.hex_4a.hex_07.Def_ForgetAlt_DoublePathABD
import Theorems.hex_5a.hex_1e.Thm_ForgetAlt_lemma_3_8
namespace ForgetAlt.DU
open BergeMatching.Core SimpleGraph
section general
variable {W : Type} {H : SimpleGraph W} (S : Set (Sym2 W))
def AltOff : ∀ {u v : W}, ℕ → H.Walk u v → Prop
  | _, _, _, .nil => True
  | u, _, c, .cons (v := v) _ q => (s(u, v) ∈ S ↔ c % 2 = 1) ∧ AltOff (c + 1) q
variable {S}
theorem altOff_nil {u : W} (c : ℕ) : AltOff S c (Walk.nil : H.Walk u u) := trivial
theorem altOff_cons {u v w : W} (h : H.Adj u v) (q : H.Walk v w) (c : ℕ) :
    AltOff S c (Walk.cons h q) ↔ (s(u, v) ∈ S ↔ c % 2 = 1) ∧ AltOff S (c + 1) q := Iff.rfl
theorem altOff_congr {u v : W} (p : H.Walk u v) {c c' : ℕ} (hc : c % 2 = c' % 2) :
    AltOff S c p ↔ AltOff S c' p := by
  induction p generalizing c c' with
  | nil => exact Iff.rfl
  | cons h q ih =>
    rw [altOff_cons, altOff_cons, hc, ih (c := c + 1) (c' := c' + 1) (by omega)]
theorem altOff_append {u v w : W} (p : H.Walk u v) (q : H.Walk v w) (c : ℕ) :
    AltOff S c (p.append q) ↔ AltOff S c p ∧ AltOff S (c + p.length) q := by
  induction p generalizing c with
  | nil => simp [AltOff]
  | cons h p ih =>
    rw [Walk.cons_append, altOff_cons, altOff_cons, ih, Walk.length_cons]
    have : c + 1 + p.length = c + (p.length + 1) := by omega
    rw [this, and_assoc]
theorem altOff_concat {u v w : W} (p : H.Walk u v) (h : H.Adj v w) (c : ℕ) :
    AltOff S c (p.concat h) ↔ AltOff S c p ∧ (s(v, w) ∈ S ↔ (c + p.length) % 2 = 1) := by
  rw [Walk.concat_eq_append, altOff_append, altOff_cons]
  simp [AltOff]
theorem altOff_reverse {u v : W} (p : H.Walk u v) (c : ℕ) :
    AltOff S c p.reverse ↔ AltOff S (c + p.length + 1) p := by
  induction p generalizing c with
  | nil => simp [AltOff]
  | @cons a b _ h q ih =>
    rw [Walk.reverse_cons, altOff_append, ih, altOff_cons, Walk.length_reverse, Walk.length_cons]
    simp only [AltOff]
    rw [Sym2.eq_swap]
    constructor
    · rintro ⟨h1, h2, -⟩
      refine ⟨?_, (altOff_congr q (by omega)).1 h1⟩
      rw [h2]; omega
    · rintro ⟨h1, h2⟩
      refine ⟨(altOff_congr q (by omega)).1 h2, ?_, trivial⟩
      rw [h1]; omega
theorem altOff_of_chain {u v : W} (p : H.Walk u v) (c : ℕ)
    (hch : p.edges.IsChain (fun e e' => (e ∈ S ↔ e' ∉ S)))
    (hhd : ∀ e ∈ p.edges.head?, e ∈ S ↔ c % 2 = 1) : AltOff S c p := by
  induction p generalizing c with
  | nil => trivial
  | @cons a b _ h q ih =>
    refine ⟨hhd _ (by simp), ih (c + 1) ?_ ?_⟩
    · rw [Walk.edges_cons] at hch
      exact hch.tail
    · intro e he
      rw [Walk.edges_cons] at hch
      cases hq : q.edges with
      | nil => simp [hq] at he
      | cons e' es =>
        rw [hq] at hch he
        simp only [Option.mem_def, List.head?_cons, Option.some.injEq] at he
        subst he
        have h1 := hhd s(a, b) (by simp)
        have h2 := (List.isChain_cons_cons.1 hch).1
        rw [← not_iff_not, ← h2, h1]
        omega
theorem chain_of_altOff {u v : W} (p : H.Walk u v) (c : ℕ) (h : AltOff S c p) :
    p.edges.IsChain (fun e e' => (e ∈ S ↔ e' ∉ S)) := by
  induction p generalizing c with
  | nil => simp
  | @cons a b _ hab q ih =>
    obtain ⟨h1, h2⟩ := h
    rw [Walk.edges_cons]
    have ihq := ih (c + 1) h2
    cases q with
    | nil => simp
    | @cons b' d _ hbd q' =>
      rw [Walk.edges_cons] at ihq ⊢
      refine List.IsChain.cons_cons ?_ ihq
      obtain ⟨h3, -⟩ := h2
      rw [h1, h3]; omega
theorem isAlternatingWrt_iff_of_head {u v : W} (p : H.Walk u v)
    (hhd : ∀ e ∈ p.edges.head?, e ∉ S) :
    IsAlternatingWrt S p ↔ p.IsTrail ∧ AltOff S 0 p := by
  constructor
  · rintro ⟨ht, hch⟩
    exact ⟨ht, altOff_of_chain p 0 hch (fun e he => by simp [hhd e he])⟩
  · rintro ⟨ht, ha⟩
    exact ⟨ht, chain_of_altOff p 0 ha⟩
theorem isAlternatingWrt_altOff {u v : W} (p : H.Walk u v) (h : IsAlternatingWrt S p) :
    ∃ c, AltOff S c p := by
  by_cases hh : ∃ e ∈ p.edges.head?, e ∈ S
  · obtain ⟨e0, he0, hS0⟩ := hh
    refine ⟨1, altOff_of_chain p _ h.2 (fun e he => ?_)⟩
    rw [Option.mem_def] at he he0; rw [he] at he0; cases he0; simp [hS0]
  · refine ⟨0, altOff_of_chain p _ h.2 (fun e he => ?_)⟩
    simp only [Nat.zero_mod, zero_ne_one, iff_false]
    exact fun hS => hh ⟨e, he, hS⟩
theorem exists_decomp_of_dart {u v : W} (p : H.Walk u v) (d : H.Dart) (hd : d ∈ p.darts) :
    ∃ (p1 : H.Walk u d.fst) (p2 : H.Walk d.snd v), p = p1.append (Walk.cons d.adj p2) := by
  induction p with
  | nil => simp at hd
  | @cons a b c h q ih =>
    rw [Walk.darts_cons, List.mem_cons] at hd
    rcases hd with rfl | hd
    · exact ⟨Walk.nil, q, rfl⟩
    · obtain ⟨p1, p2, rfl⟩ := ih hd
      exact ⟨Walk.cons h p1, p2, rfl⟩
theorem last_entry {u v : W} (T : Set W) (p : H.Walk u v) (hv : v ∈ T) :
    (∀ w ∈ p.support, w ∈ T) ∨
      ∃ (y z : W) (p1 : H.Walk u y) (h : H.Adj y z) (p2 : H.Walk z v),
        p = p1.append (Walk.cons h p2) ∧ y ∉ T ∧ ∀ w ∈ p2.support, w ∈ T := by
  induction p with
  | nil => left; simpa using hv
  | @cons a b c h q ih =>
    rcases ih hv with hq | ⟨y, z, p1, h', p2, rfl, hy, hp2⟩
    · by_cases ha : a ∈ T
      · left; intro w hw
        rw [Walk.support_cons, List.mem_cons] at hw
        rcases hw with rfl | hw
        · exact ha
        · exact hq w hw
      · right; exact ⟨a, b, Walk.nil, h, q, rfl, ha, hq⟩
    · right; exact ⟨y, z, Walk.cons h p1, h', p2, rfl, hy, hp2⟩
end general
variable {V : Type} {G : SimpleGraph V} {M : G.Subgraph}
abbrev EG (G : SimpleGraph V) (M : G.Subgraph) := extGraph G M
abbrev EM (G : SimpleGraph V) (M : G.Subgraph) := extMatching G M
def AP {x : ExtV V} (p : (extGraph G M).Walk .f x) : Prop :=
  p.IsPath ∧ AltOff (extMatching G M) 0 p
theorem f_edge_not_mem {y : ExtV V} : s(ExtV.f, y) ∉ extMatching G M := by
  rintro (⟨a, b, -, h⟩ | ⟨u, -, h⟩) <;> simp at h
theorem isAltPath_iff_AP {x : ExtV V} (p : (extGraph G M).Walk .f x) :
    IsAltPath (extMatching G M) p ↔ AP p := by
  have hhd : ∀ e ∈ p.edges.head?, e ∉ extMatching G M := by
    intro e he
    cases p with
    | nil => simp at he
    | cons h q =>
      simp only [Walk.edges_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at he
      subst he; exact f_edge_not_mem
  unfold IsAltPath AP
  rw [isAlternatingWrt_iff_of_head p hhd]
  exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨h1, h1.isTrail, h3⟩⟩
theorem rho_eq_odd_iff (e : Sym2 (ExtV V)) : rho G M e = .odd ↔ e ∈ extMatching G M := by
  unfold rho; split_ifs with h <;> simp [h]
theorem parityOf_eq_odd_iff (k : ℕ) : parityOf k = .odd ↔ k % 2 = 1 := by
  unfold parityOf; split_ifs with h <;> simp [h]
theorem rho_eq_parityOf_iff (e : Sym2 (ExtV V)) (k : ℕ) :
    rho G M e = parityOf k ↔ (e ∈ extMatching G M ↔ k % 2 = 1) := by
  rw [← rho_eq_odd_iff, ← parityOf_eq_odd_iff]
  cases rho G M e <;> cases parityOf k <;> simp
theorem parity_ne_flip (θ : Parity) : θ ≠ θ.flip := by cases θ <;> simp [Parity.flip]
theorem flip_flip (θ : Parity) : θ.flip.flip = θ := by cases θ <;> rfl
theorem parityOf_succ (k : ℕ) : parityOf (k + 1) = (parityOf k).flip := by
  unfold parityOf Parity.flip; split_ifs <;> first | rfl | omega
theorem parity_eq_or (θ : Parity) (θ' : Parity) (h : θ ≠ θ') : θ' = θ.flip := by
  cases θ <;> cases θ' <;> simp_all [Parity.flip]
theorem AP.isPath {x : ExtV V} {p : (extGraph G M).Walk .f x} (h : AP p) : p.IsPath := h.1
theorem AP_append_left {x y : ExtV V} {p : (extGraph G M).Walk .f x}
    {q : (extGraph G M).Walk x y} (h : AP (p.append q)) : AP p :=
  ⟨h.1.of_append_left, ((altOff_append p q 0).1 h.2).1⟩
theorem AP_concat_iff {x y : ExtV V} (p : (extGraph G M).Walk .f x) (h : (extGraph G M).Adj x y) :
    AP (p.concat h) ↔ AP p ∧ y ∉ p.support ∧ rho G M s(x, y) = parityOf p.length := by
  unfold AP
  rw [altOff_concat, rho_eq_parityOf_iff, Walk.isPath_def, Walk.isPath_def, Walk.support_concat]
  rw [List.nodup_append]
  simp only [zero_add, List.nodup_cons, List.not_mem_nil, not_false_eq_true, List.nodup_nil,
    and_self, List.mem_singleton, true_and]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨h1, h3⟩, fun hy => h2 y hy y rfl rfl, h4⟩
  · rintro ⟨⟨h1, h3⟩, h2, h4⟩
    exact ⟨⟨h1, fun a ha b hb hab => h2 (by subst hb; subst hab; exact ha)⟩, h3, h4⟩
theorem AP_nil : AP (Walk.nil : (extGraph G M).Walk .f .f) := ⟨Walk.IsPath.nil, trivial⟩
theorem iInf_attain {ι : Sort*} {P : ι → Prop} (g : ι → ℕ)
    (h : (⨅ (i : ι) (_ : P i), (g i : ℕ∞)) < ⊤) :
    ∃ i, P i ∧ (g i : ℕ∞) = ⨅ (i : ι) (_ : P i), (g i : ℕ∞) := by
  have hne : ∃ n, ∃ i, P i ∧ g i = n := by
    by_contra hc
    push Not at hc
    apply (lt_irrefl (⊤ : ℕ∞))
    calc (⊤ : ℕ∞) = ⨅ (i : ι) (_ : P i), (g i : ℕ∞) := by
            symm; apply le_antisymm le_top
            refine le_iInf fun i => le_iInf fun hi => ?_
            exact absurd rfl (hc (g i) i hi)
      _ < ⊤ := h
  classical
  obtain ⟨i, hi, hgi⟩ := Nat.find_spec hne
  refine ⟨i, hi, le_antisymm ?_ (iInf₂_le i hi)⟩
  refine le_iInf fun j => le_iInf fun hj => ?_
  rw [hgi]; exact_mod_cast Nat.find_min' hne ⟨j, hj, rfl⟩
theorem dist_def' (θ : Parity) (x : ExtV V) :
    dist G M θ x = ⨅ (p : (extGraph G M).Walk .f x) (_ : AP p ∧ parityOf p.length = θ),
      (p.length : ℕ∞) := by
  unfold dist
  congr 1; funext p
  rw [isAltPath_iff_AP]
theorem dist_le {θ : Parity} {x : ExtV V} (p : (extGraph G M).Walk .f x) (hp : AP p)
    (hθ : parityOf p.length = θ) : dist G M θ x ≤ p.length := by
  rw [dist_def']; exact iInf₂_le p ⟨hp, hθ⟩
theorem dist_attain {θ : Parity} {x : ExtV V} (h : dist G M θ x < ⊤) :
    ∃ p : (extGraph G M).Walk .f x, AP p ∧ parityOf p.length = θ ∧
      (p.length : ℕ∞) = dist G M θ x := by
  rw [dist_def'] at h ⊢
  obtain ⟨p, ⟨h1, h2⟩, h3⟩ := iInf_attain (fun p : (extGraph G M).Walk .f x => p.length) h
  exact ⟨p, h1, h2, h3⟩
theorem dist_parity {θ : Parity} {x : ExtV V} {n : ℕ} (h : dist G M θ x = n) : parityOf n = θ := by
  obtain ⟨p, -, h2, h3⟩ := dist_attain (θ := θ) (x := x) (by rw [h]; exact ENat.natCast_lt_top n)
  rw [h] at h3; norm_cast at h3; rw [← h3]; exact h2
theorem distA_le_dist (θ : Parity) (x : ExtV V) : distA G M x ≤ dist G M θ x := by
  cases θ
  · exact min_le_left _ _
  · exact min_le_right _ _
theorem dist_le_distB (θ : Parity) (x : ExtV V) : dist G M θ x ≤ distB G M x := by
  cases θ
  · exact le_max_left _ _
  · exact le_max_right _ _
theorem distA_le_length {x : ExtV V} (p : (extGraph G M).Walk .f x) (hp : AP p) :
    distA G M x ≤ p.length :=
  (distA_le_dist _ x).trans (dist_le p hp rfl)
theorem dist_alpha (x : ExtV V) : dist G M (alpha G M x) x = distA G M x := by
  unfold alpha distA
  split_ifs with h
  · exact (min_eq_left h.le).symm
  · exact (min_eq_right (not_lt.1 h)).symm
theorem dist_beta (x : ExtV V) : dist G M (beta G M x) x = distB G M x := by
  unfold beta alpha distB
  split_ifs with h
  · exact (max_eq_right h.le).symm
  · exact (max_eq_left (not_lt.1 h)).symm
theorem dist_odd_ne_even {x : ExtV V} (h : dist G M .odd x < ⊤) : dist G M .odd x ≠ dist G M .even x := by
  intro he
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h.ne
  have h1 := dist_parity (G := G) (M := M) (θ := .odd) (x := x) hn.symm
  have h2 := dist_parity (G := G) (M := M) (θ := .even) (x := x) (he ▸ hn.symm)
  rw [h1] at h2; cases h2
theorem distA_lt_distB {x : ExtV V} (h : distA G M x < ⊤) : distA G M x < distB G M x := by
  unfold distA distB at *
  rcases lt_trichotomy (dist G M .odd x) (dist G M .even x) with hl | he | hl
  · rw [min_eq_left hl.le, max_eq_right hl.le]; exact hl
  · exfalso
    rw [he, min_self] at h
    exact dist_odd_ne_even (he ▸ h) he
  · rw [min_eq_right hl.le, max_eq_left hl.le]; exact hl
theorem parity_eq_alpha {x : ExtV V} (p : (extGraph G M).Walk .f x) (hp : AP p)
    (hl : (p.length : ℕ∞) = distA G M x) : parityOf p.length = alpha G M x := by
  by_contra hne
  have h1 : parityOf p.length = beta G M x := parity_eq_or _ _ (Ne.symm hne)
  have h2 := dist_le p hp h1
  rw [dist_beta] at h2
  have h3 : distA G M x < ⊤ := hl ▸ ENat.natCast_lt_top _
  have := distA_lt_distB h3
  rw [← hl] at this
  exact absurd (lt_of_lt_of_le this h2) (lt_irrefl _)
theorem exists_prefix {x w : ExtV V} (p : (extGraph G M).Walk .f x) (hw : w ∈ p.support) :
    ∃ (q : (extGraph G M).Walk .f w) (r : (extGraph G M).Walk w x), p = q.append r := by
  classical
  exact ⟨p.takeUntil w hw, p.dropUntil w hw, (p.take_spec hw).symm⟩
theorem length_append_pos {x w y : ExtV V} (q : (extGraph G M).Walk x w)
    (r : (extGraph G M).Walk w y) (hne : w ≠ y) : q.length < (q.append r).length := by
  rw [Walk.length_append]
  have : r.length ≠ 0 := fun h0 => hne (Walk.eq_of_length_eq_zero h0)
  omega
theorem distA_le_of_mem {x w : ExtV V} (p : (extGraph G M).Walk .f x) (hp : AP p)
    (hw : w ∈ p.support) : distA G M w ≤ p.length := by
  obtain ⟨q, r, rfl⟩ := exists_prefix p hw
  refine (distA_le_length q (AP_append_left hp)).trans ?_
  rw [Walk.length_append]; exact_mod_cast Nat.le_add_right _ _
theorem distA_lt_of_mem {x w : ExtV V} (p : (extGraph G M).Walk .f x) (hp : AP p)
    (hw : w ∈ p.support) (hne : w ≠ x) : distA G M w < p.length := by
  obtain ⟨q, r, rfl⟩ := exists_prefix p hw
  refine (distA_le_length q (AP_append_left hp)).trans_lt ?_
  exact_mod_cast length_append_pos q r hne
theorem dist_odd_f : dist G M .odd (.f : ExtV V) = ⊤ := by
  rw [dist_def']
  refine le_antisymm le_top (le_iInf fun p => le_iInf fun ⟨hp, hpar⟩ => ?_)
  have : p.length = 0 := by
    have := hp.1
    cases p with
    | nil => rfl
    | cons h q =>
      exfalso
      have hm : (ExtV.f : ExtV V) ∈ q.support := q.end_mem_support
      rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons] at this
      exact this.1 hm
  rw [this] at hpar; cases hpar
theorem dist_even_f : dist G M .even (.f : ExtV V) = 0 := by
  apply le_antisymm _ (by simp)
  have := dist_le (G := G) (M := M) (θ := .even) Walk.nil AP_nil rfl
  simpa using this
theorem distB_f : distB G M (.f : ExtV V) = ⊤ := by
  unfold distB; rw [dist_odd_f]; simp
theorem vlevelV_eq (x : ExtV V) : vlevelV G M x = dist G M .odd x + dist G M .even x := by
  unfold vlevelV distA distB
  rcases le_total (dist G M .odd x) (dist G M .even x) with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, add_comm]
theorem vlevelE_mk (y z : ExtV V) :
    vlevelE G M s(y, z) = dist G M (rho G M s(y, z)) y + dist G M (rho G M s(y, z)) z + 1 := rfl
theorem parityOf_eq_iff (a b : ℕ) : parityOf a = parityOf b ↔ a % 2 = b % 2 := by
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> simp [parityOf, ha, hb]
theorem orig_adj {a b : V} (h : G.Adj a b) : (extGraph G M).Adj (.orig a) (.orig b) := h
theorem orig_mem_extMatching {a b : V} :
    s(ExtV.orig a, ExtV.orig b) ∈ extMatching G M ↔ s(a, b) ∈ M.edgeSet := by
  constructor
  · rintro (⟨a', b', h, he⟩ | ⟨u, -, he⟩)
    · rw [Sym2.eq_iff] at he
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [ExtV.orig.injEq] at h1 h2; subst h1; subst h2
        exact (SimpleGraph.Subgraph.mem_edgeSet).2 h
      · simp only [ExtV.orig.injEq] at h1 h2; subst h1; subst h2
        exact (SimpleGraph.Subgraph.mem_edgeSet).2 h.symm
    · rw [Sym2.eq_iff] at he
      rcases he with ⟨h1, -⟩ | ⟨-, h1⟩ <;> cases h1
  · intro h; exact Or.inl ⟨a, b, (SimpleGraph.Subgraph.mem_edgeSet).1 h, rfl⟩
theorem f_not_adj_orig (u : V) : ¬ (extGraph G M).Adj .f (.orig u) := by
  intro h; exact h
theorem exists_pref (u : V) (hu : IsNeutral M u) :
    ∃ p : (extGraph G M).Walk .f (.orig u), AP p ∧ p.length = 2 ∧
      ∀ w ∈ p.support, w = .f ∨ w = .aux u ∨ w = .orig u := by
  have h1 : (extGraph G M).Adj .f (.aux u) := hu
  have h2 : (extGraph G M).Adj (.aux u) (.orig u) := ⟨rfl, hu⟩
  refine ⟨Walk.cons h1 (Walk.cons h2 Walk.nil), ⟨?_, ?_⟩, rfl, ?_⟩
  · rw [Walk.isPath_def]; simp
  · rw [altOff_cons, altOff_cons]
    refine ⟨?_, ?_, altOff_nil _⟩
    · simp only [Nat.zero_mod, zero_ne_one, iff_false]; exact f_edge_not_mem
    · simp only [zero_add, Nat.one_mod, iff_true]; exact Or.inr ⟨u, hu, rfl⟩
  · intro w hw; simp at hw; tauto
theorem exists_pref_aux (u : V) (hu : IsNeutral M u) :
    ∃ p : (extGraph G M).Walk .f (.aux u), AP p ∧ p.length = 1 := by
  have h1 : (extGraph G M).Adj .f (.aux u) := hu
  refine ⟨Walk.cons h1 Walk.nil, ⟨?_, ?_⟩, rfl⟩
  · rw [Walk.isPath_def]; simp
  · rw [altOff_cons]
    refine ⟨?_, altOff_nil _⟩
    simp only [Nat.zero_mod, zero_ne_one, iff_false]; exact f_edge_not_mem
theorem reach_orig_free {u : V} (hu : IsNeutral M u) : Reach G M (.orig u) ∧ distA G M (.orig u) ≤ 2 := by
  obtain ⟨p, hp, hl, -⟩ := exists_pref (G := G) u hu
  have := distA_le_length p hp
  rw [hl] at this
  exact ⟨lt_of_le_of_lt this (by decide), by exact_mod_cast this⟩
theorem reach_aux_free {u : V} (hu : IsNeutral M u) : Reach G M (.aux u) ∧ distA G M (.aux u) ≤ 1 := by
  obtain ⟨p, hp, hl⟩ := exists_pref_aux (G := G) u hu
  have := distA_le_length p hp
  rw [hl] at this
  exact ⟨lt_of_le_of_lt this (by decide), by exact_mod_cast this⟩
theorem cand_spec {u u' : ExtV V} (h : u' ∈ candParents G M u) :
    (extGraph G M).Adj u' u ∧ ∃ q : (extGraph G M).Walk .f u', AP q ∧
      ((q.length + 1 : ℕ) : ℕ∞) = distA G M u ∧ parityOf (q.length + 1) = alpha G M u ∧
      rho G M s(u', u) = parityOf q.length := by
  obtain ⟨q, hadj, hq, hpar, hlen⟩ := h
  rw [isAltPath_iff_AP, AP_concat_iff] at hq
  refine ⟨hadj, q, hq.1, ?_, ?_, hq.2.2⟩
  · rw [← hlen, Walk.length_concat]
  · rwa [Walk.length_concat] at hpar
theorem cand_rho {u u' : ExtV V} (h : u' ∈ candParents G M u) :
    rho G M s(u', u) = (alpha G M u).flip := by
  obtain ⟨-, q, -, -, hpar, hrho⟩ := cand_spec h
  rw [hrho, ← hpar, parityOf_succ, flip_flip]
theorem cand_lt {u u' : ExtV V} (h : u' ∈ candParents G M u) :
    distA G M u' < distA G M u := by
  obtain ⟨-, q, hq, hlen, -, -⟩ := cand_spec h
  refine lt_of_le_of_lt (distA_le_length q hq) ?_
  rw [← hlen]; exact_mod_cast Nat.lt_succ_self _
theorem cand_nonempty {v : ExtV V} (hv : Reach G M v) (hf : v ≠ .f) :
    ∃ w, w ∈ candParents G M v := by
  have h0 : dist G M (alpha G M v) v < ⊤ := by rw [dist_alpha]; exact hv
  obtain ⟨p, hp, hpar, hlen⟩ := dist_attain h0
  rw [dist_alpha] at hlen
  have hnil : ¬ p.Nil := fun hn => hf (Walk.Nil.eq hn).symm
  refine ⟨p.penultimate, p.dropLast, p.adj_penultimate hnil, ?_⟩
  rw [Walk.concat_dropLast]
  exact ⟨(isAltPath_iff_AP p).2 hp, hpar, hlen⟩
theorem cand_orig_free {u : V} (hu : IsNeutral M u) {w : ExtV V}
    (h : w ∈ candParents G M (.orig u)) : w = .aux u := by
  obtain ⟨hadj, q, -, hlen, -, -⟩ := cand_spec h
  have h2 := (reach_orig_free (G := G) hu).2
  rw [← hlen] at h2
  have hq : q.length + 1 ≤ 2 := by exact_mod_cast h2
  cases q with
  | nil => exact absurd hadj (f_not_adj_orig u)
  | cons h1 q' =>
    cases q' with
    | nil =>
      cases w with
      | f => exact absurd h1 ((extGraph G M).irrefl)
      | orig v => exact absurd h1 (f_not_adj_orig v)
      | aux v =>
        have : v = u ∧ IsNeutral M v := hadj
        rw [this.1]
    | cons h2 q'' => simp at hq
theorem cand_aux_free {u : V} (hu : IsNeutral M u) {w : ExtV V}
    (h : w ∈ candParents G M (.aux u)) : w = .f := by
  obtain ⟨-, q, -, hlen, -, -⟩ := cand_spec h
  have h2 := (reach_aux_free (G := G) hu).2
  rw [← hlen] at h2
  have hq : q.length + 1 ≤ 1 := by exact_mod_cast h2
  cases q with
  | nil => rfl
  | cons h1 q' => simp at hq
theorem parT_of_ne {par : ExtV V → ExtV V} {v : ExtV V} (hv : v ≠ .f) : parT par v = par v := by
  cases v with
  | f => exact absurd rfl hv
  | orig _ => rfl
  | aux _ => rfl
theorem iter_free {par : ExtV V → ExtV V} (hT : IsABT G M par) (u : V) (hu : IsNeutral M u) :
    ∀ n, (parT par)^[n] (.orig u) = .orig u ∨ (parT par)^[n] (.orig u) = .aux u ∨
      (parT par)^[n] (.orig u) = .f
  | 0 => Or.inl rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    rcases iter_free hT u hu n with h | h | h <;> rw [h]
    · right; left
      rw [parT_of_ne (by simp)]
      exact cand_orig_free hu (hT _ (by simp) (reach_orig_free hu).1)
    · right; right
      rw [parT_of_ne (by simp)]
      exact cand_aux_free hu (hT _ (by simp) (reach_aux_free hu).1)
    · right; right; rfl
theorem root_unique {par : ExtV V → ExtV V} (hT : IsABT G M par) {u u' : V} (hu : IsNeutral M u)
    (hu' : IsNeutral M u') {v : ExtV V}
    (h1 : InSubtree G M par (.orig u) v) (h2 : InSubtree G M par (.orig u') v) : u = u' := by
  obtain ⟨-, k, hk⟩ := h1
  obtain ⟨-, k', hk'⟩ := h2
  rcases le_total k k' with h | h
  · have : (parT par)^[k' - k] (.orig u) = .orig u' := by
      rw [← hk, ← Function.iterate_add_apply, Nat.sub_add_cancel h, hk']
    rcases iter_free hT u hu (k' - k) with h3 | h3 | h3 <;> rw [h3] at this
    · exact (ExtV.orig.inj this)
    · cases this
    · cases this
  · have : (parT par)^[k - k'] (.orig u') = .orig u := by
      rw [← hk', ← Function.iterate_add_apply, Nat.sub_add_cancel h, hk]
    rcases iter_free hT u' hu' (k - k') with h3 | h3 | h3 <;> rw [h3] at this
    · exact (ExtV.orig.inj this).symm
    · cases this
    · cases this
theorem subtree_child {par : ExtV V → ExtV V} {t v : ExtV V} (hv : Reach G M v) (hf : v ≠ .f)
    (h : InSubtree G M par t (par v)) : InSubtree G M par t v := by
  obtain ⟨-, k, hk⟩ := h
  refine ⟨hv, k + 1, ?_⟩
  rw [Function.iterate_succ_apply, parT_of_ne hf, hk]
theorem exists_root {par : ExtV V → ExtV V} (hT : IsABT G M par) :
    ∀ (n : ℕ) (w : V), distA G M (.orig w) = n →
      ∃ u, IsNeutral M u ∧ InSubtree G M par (.orig u) (.orig w) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hw
    have hR : Reach G M (.orig w) := by unfold Reach; rw [hw]; exact ENat.natCast_lt_top n
    by_cases hn : IsNeutral M w
    · exact ⟨w, hn, hR, 0, rfl⟩
    have hc := hT (.orig w) (by simp) hR
    have hlt := cand_lt hc
    have hadj := (cand_spec hc).1
    generalize hp : par (.orig w) = p at hc hlt hadj
    cases p with
    | f => exact absurd hadj.symm (f_not_adj_orig (M := M) w)
    | aux v =>
      have : v = w ∧ IsNeutral M v := hadj
      exact absurd (this.1 ▸ this.2) hn
    | orig w' =>
      rw [hw] at hlt
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_lt hlt)
      rw [← hm] at hlt
      obtain ⟨u, hu, -, k, hk⟩ := ih m (by exact_mod_cast hlt) w' hm.symm
      refine ⟨u, hu, hR, k + 1, ?_⟩
      rw [Function.iterate_succ_apply, parT_of_ne (by simp), hp, hk]
structure SAPData (G : SimpleGraph V) (M : G.Subgraph) (x : ℕ → V) (L : ℕ) : Prop where
  inj : ∀ i j, i ≤ L → j ≤ L → x i = x j → i = j
  adj : ∀ j, j < L → G.Adj (x j) (x (j + 1))
  mem : ∀ j, j < L → (s(x j, x (j + 1)) ∈ M.edgeSet ↔ j % 2 = 1)
  free0 : IsNeutral M (x 0)
  freeL : IsNeutral M (x L)
  pos : 0 < L
section SAP
variable {x : ℕ → V} {L : ℕ}
theorem SAPData.odd (D : SAPData G M x L) : L % 2 = 1 := by
  have h := D.mem (L - 1) (by have := D.pos; omega)
  rw [Nat.sub_add_cancel D.pos] at h
  have : s(x (L - 1), x L) ∉ M.edgeSet := fun hm => D.freeL _ hm (Sym2.mem_mk_right _ _)
  rw [h] at this
  have := D.pos
  omega
theorem SAPData.rho (D : SAPData G M x L) (j : ℕ) (hj : j < L) :
    rho G M s(.orig (x j), .orig (x (j + 1))) = parityOf j := by
  rw [rho_eq_parityOf_iff, orig_mem_extMatching]; exact D.mem j hj
theorem SAPData.rev (D : SAPData G M x L) : SAPData G M (fun j => x (L - j)) L where
  inj i j hi hj h := by
    have := D.inj _ _ (Nat.sub_le L i) (Nat.sub_le L j) h
    omega
  adj j hj := by
    have h := D.adj (L - (j + 1)) (by omega)
    have e : L - (j + 1) + 1 = L - j := by omega
    rw [e] at h
    exact h.symm
  mem j hj := by
    have h := D.mem (L - (j + 1)) (by omega)
    have e : L - (j + 1) + 1 = L - j := by omega
    rw [e, Sym2.eq_swap] at h
    rw [h]
    have := D.odd
    omega
  free0 := by simpa using D.freeL
  freeL := by simpa using D.free0
  pos := D.pos
theorem SAPData.prefix (D : SAPData G M x L) : ∀ k, k ≤ L →
    ∃ p : (extGraph G M).Walk .f (.orig (x k)), AP p ∧ p.length = k + 2 ∧
      ∀ w ∈ p.support, w = .f ∨ w = .aux (x 0) ∨ ∃ j, j ≤ k ∧ w = .orig (x j)
  | 0, _ => by
    obtain ⟨p, hp, hl, hs⟩ := exists_pref (G := G) (x 0) D.free0
    refine ⟨p, hp, hl, fun w hw => ?_⟩
    rcases hs w hw with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨0, le_refl _, h⟩)
  | k + 1, hk => by
    obtain ⟨p, hp, hl, hs⟩ := D.prefix k (by omega)
    have h := orig_adj (M := M) (D.adj k (by omega))
    refine ⟨p.concat h, (AP_concat_iff p h).2 ⟨hp, ?_, ?_⟩, by simp [hl], ?_⟩
    · intro hm
      rcases hs _ hm with h1 | h1 | ⟨j, hj, h1⟩
      · cases h1
      · cases h1
      · have := D.inj _ _ hk (by omega) (ExtV.orig.inj h1)
        omega
    · rw [D.rho k (by omega), hl, parityOf_eq_iff]; omega
    · intro w hw
      simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at hw
      rcases hw with hw | hw
      · rcases hs w hw with h1 | h1 | ⟨j, hj, h1⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr ⟨j, by omega, h1⟩)
      · exact Or.inr (Or.inr ⟨k + 1, le_refl _, hw⟩)
theorem SAPData.dist_prefix (D : SAPData G M x L) (k : ℕ) (hk : k ≤ L) :
    dist G M (parityOf k) (.orig (x k)) ≤ ((k + 2 : ℕ) : ℕ∞) ∧
      distA G M (.orig (x k)) ≤ ((k + 2 : ℕ) : ℕ∞) := by
  obtain ⟨p, hp, hl, -⟩ := D.prefix k hk
  have h1 := dist_le p hp (θ := parityOf k) (by rw [hl, parityOf_eq_iff]; omega)
  rw [hl] at h1
  exact ⟨h1, (distA_le_dist _ _).trans h1⟩
theorem SAPData.reach (D : SAPData G M x L) (k : ℕ) (hk : k ≤ L) : Reach G M (.orig (x k)) :=
  lt_of_le_of_lt (D.dist_prefix k hk).2 (ENat.natCast_lt_top _)
theorem SAPData.dist_suffix (D : SAPData G M x L) (k : ℕ) (hk : k ≤ L) :
    dist G M (parityOf (L - k)) (.orig (x k)) ≤ ((L - k + 2 : ℕ) : ℕ∞) := by
  have h := (D.rev.dist_prefix (L - k) (Nat.sub_le _ _)).1
  have e : L - (L - k) = k := by omega
  simp only [e] at h
  exact h
theorem SAPData.vlevel_le (D : SAPData G M x L) (j : ℕ) (hj : j < L) :
    vlevelE G M s(.orig (x j), .orig (x (j + 1))) ≤ ((L + 4 : ℕ) : ℕ∞) := by
  rw [vlevelE_mk, D.rho j hj]
  have h1 := (D.dist_prefix j hj.le).1
  have h2 := D.dist_suffix (j + 1) hj
  have e : parityOf (L - (j + 1)) = parityOf j := by
    rw [parityOf_eq_iff]; have := D.odd; omega
  rw [e] at h2
  calc dist G M (parityOf j) (.orig (x j)) + dist G M (parityOf j) (.orig (x (j + 1))) + 1
      ≤ ((j + 2 : ℕ) : ℕ∞) + ((L - (j + 1) + 2 : ℕ) : ℕ∞) + 1 := by gcongr
    _ = ((L + 4 : ℕ) : ℕ∞) := by
      have : j + 2 + (L - (j + 1) + 2) + 1 = L + 4 := by omega
      exact_mod_cast this
end SAP
end ForgetAlt.DU
namespace ForgetAlt.DU
open BergeMatching.Core SimpleGraph
variable {V : Type} {G : SimpleGraph V} {M : G.Subgraph} {x : ℕ → V} {L : ℕ}
theorem SAPData.prefix' (D : SAPData G M x L) (k : ℕ) (hk : k ≤ L) (v : ExtV V)
    (hv : v = .orig (x k)) :
    ∃ p : (extGraph G M).Walk .f v, AP p ∧ p.length = k + 2 ∧
      ∀ w ∈ p.support, w = .f ∨ w = .aux (x 0) ∨ ∃ j, j ≤ k ∧ w = .orig (x j) := by
  subst hv; exact D.prefix k hk
theorem par_aux (k t dn a : ℕ) (h1 : dn % 2 = (k - 1) % 2) (h2 : a < k) (h3 : t + 1 ≤ k - a - 1) :
    (k - (t + 1)) % 2 = (dn + t) % 2 := by omega
theorem SAPData.caseA (D : SAPData G M x L) {a k : ℕ} (hak : a < k) (hkL : k < L)
    (hva : vlevelE G M s(.orig (x a), .orig (x (a + 1))) = ((L + 4 : ℕ) : ℕ∞))
    (hal : alpha G M (.orig (x k)) = parityOf (k - 1))
    (hmin : ∀ j, a + 1 ≤ j → j ≤ k → distA G M (.orig (x k)) ≤ distA G M (.orig (x j))) :
    ExtV.orig (x (k + 1)) ∈ candParents G M (.orig (x k)) ∧
      distA G M (.orig (x (k + 1))) < distA G M (.orig (x k)) := by
  have hL := D.odd
  obtain ⟨dn, hdn⟩ := ENat.ne_top_iff_exists.1 (D.reach k hkL.le).ne
  have h0 : dist G M (alpha G M (.orig (x k))) (.orig (x k)) < ⊤ := by
    rw [dist_alpha]; exact D.reach k hkL.le
  obtain ⟨W, hW, hWpar, hWlen⟩ := dist_attain h0
  rw [dist_alpha, ← hdn] at hWlen
  have hWl : W.length = dn := by exact_mod_cast hWlen
  have hdpar : dn % 2 = (k - 1) % 2 := by
    rw [← parityOf_eq_iff, ← hWl, hWpar, hal]
  have chain : ∀ t, t ≤ k - a - 1 → ∃ p : (extGraph G M).Walk .f (.orig (x (k - t))),
      AP p ∧ p.length = dn + t ∧
      ∀ w ∈ p.support, w ∈ W.support ∨ ∃ j, k - t ≤ j ∧ j ≤ k ∧ w = .orig (x j) := by
    intro t
    induction t with
    | zero => intro _; exact ⟨W, hW, hWl, fun w hw => Or.inl hw⟩
    | succ t ih =>
      intro ht
      obtain ⟨p, hp, hl, hs⟩ := ih (by omega)
      have e : k - t = k - (t + 1) + 1 := by omega
      have hadj : (extGraph G M).Adj (.orig (x (k - t))) (.orig (x (k - (t + 1)))) := by
        have := D.adj (k - (t + 1)) (by omega)
        rw [← e] at this
        exact (orig_adj this).symm
      refine ⟨p.concat hadj, (AP_concat_iff p hadj).2 ⟨hp, ?_, ?_⟩,
        (by rw [Walk.length_concat, hl]; try omega), ?_⟩
      · intro hm
        rcases hs _ hm with h1 | ⟨j, hj1, hj2, h1⟩
        · have hne : (ExtV.orig (x (k - (t + 1))) : ExtV V) ≠ .orig (x k) := by
            intro h2; have := D.inj _ _ (by omega) (by omega) (ExtV.orig.inj h2); omega
          have h3 := distA_lt_of_mem W hW h1 hne
          rw [hWl, hdn] at h3
          have h4 := hmin (k - (t + 1)) (by omega) (by omega)
          exact absurd (lt_of_le_of_lt h4 h3) (lt_irrefl _)
        · have := D.inj _ _ (by omega) (by omega) (ExtV.orig.inj h1); omega
      · have hr := D.rho (k - (t + 1)) (by omega)
        rw [← e, Sym2.eq_swap] at hr
        rw [hr, hl, parityOf_eq_iff]
        exact par_aux k t dn a hdpar (by omega) ht
      · intro w hw
        simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at hw
        rcases hw with hw | hw
        · rcases hs w hw with h1 | ⟨j, hj1, hj2, h1⟩
          · exact Or.inl h1
          · exact Or.inr ⟨j, by omega, hj2, h1⟩
        · exact Or.inr ⟨k - (t + 1), le_refl _, by omega, hw⟩
  obtain ⟨p, hp, hl, -⟩ := chain (k - a - 1) le_rfl
  have e1 : k - (k - a - 1) = a + 1 := by omega
  have hd1 : dist G M (parityOf a) (.orig (x (a + 1))) ≤ ((dn + (k - a - 1) : ℕ) : ℕ∞) := by
    have := dist_le p hp (θ := parityOf a) (by rw [hl, parityOf_eq_iff]; omega)
    rw [hl, e1] at this
    exact this
  have hd0 := (D.dist_prefix a (by omega)).1
  have hra := D.rho a (by omega)
  rw [vlevelE_mk, hra] at hva
  have hsum : ((L + 4 : ℕ) : ℕ∞) ≤ ((a + 2 + (dn + (k - a - 1)) + 1 : ℕ) : ℕ∞) := by
    rw [← hva]
    calc _ ≤ ((a + 2 : ℕ) : ℕ∞) + ((dn + (k - a - 1) : ℕ) : ℕ∞) + 1 := by gcongr
      _ = _ := by norm_cast
  have hsum' : L + 4 ≤ a + 2 + (dn + (k - a - 1)) + 1 := by exact_mod_cast hsum
  have hLk : L - k + 2 ≤ dn := by omega
  obtain ⟨p', hp', hl', hs'⟩ := D.rev.prefix' (L - (k + 1)) (by omega) (.orig (x (k + 1)))
    (by show _ = ExtV.orig (x (L - (L - (k + 1)))); rw [show L - (L - (k + 1)) = k + 1 by omega])
  have hadj : (extGraph G M).Adj (.orig (x (k + 1))) (.orig (x k)) :=
    (orig_adj (D.adj k hkL)).symm
  have hq : AP (p'.concat hadj) := by
    refine (AP_concat_iff p' hadj).2 ⟨hp', ?_, ?_⟩
    · intro hm
      rcases hs' _ hm with h1 | h1 | ⟨j, hj, h1⟩
      · cases h1
      · cases h1
      · have := D.inj _ _ hkL.le (by omega) (ExtV.orig.inj h1); omega
    · rw [Sym2.eq_swap, D.rho k hkL, hl', parityOf_eq_iff]; omega
  have hqlen : (p'.concat hadj).length = L - k + 2 := by
    rw [Walk.length_concat, hl']; try omega
  have hle : ((p'.concat hadj).length : ℕ∞) ≤ distA G M (.orig (x k)) := by
    rw [hqlen, ← hdn]; exact_mod_cast hLk
  have heq : ((p'.concat hadj).length : ℕ∞) = distA G M (.orig (x k)) :=
    le_antisymm hle (distA_le_length _ hq)
  refine ⟨⟨p', hadj, (isAltPath_iff_AP _).2 hq, parity_eq_alpha _ hq heq, heq⟩, ?_⟩
  calc distA G M (.orig (x (k + 1))) ≤ p'.length := distA_le_length p' hp'
    _ < distA G M (.orig (x k)) := by
      rw [hl', ← hdn]; exact_mod_cast (by omega : L - (k + 1) + 2 < dn)
theorem SAPData.claim (D : SAPData G M x L) {a b : ℕ} (hab : a < b) (hbL : b < L)
    (hva : vlevelE G M s(.orig (x a), .orig (x (a + 1))) = ((L + 4 : ℕ) : ℕ∞))
    (hvb : vlevelE G M s(.orig (x b), .orig (x (b + 1))) = ((L + 4 : ℕ) : ℕ∞)) :
    ExtV.orig (x a) ∈ candParents G M (.orig (x (a + 1))) ∨
      ExtV.orig (x (b + 1)) ∈ candParents G M (.orig (x b)) := by
  have hL := D.odd
  obtain ⟨k, hk, hkmin⟩ := (Finset.Icc (a + 1) b).exists_min_image
    (fun j => (distA G M (.orig (x j))).toNat) ⟨a + 1, Finset.mem_Icc.2 ⟨le_rfl, by omega⟩⟩
  rw [Finset.mem_Icc] at hk
  have hfin : ∀ j, j ≤ L → distA G M (.orig (x j)) ≠ ⊤ := fun j hj => (D.reach j hj).ne
  have hmin : ∀ j, a + 1 ≤ j → j ≤ b → distA G M (.orig (x k)) ≤ distA G M (.orig (x j)) := by
    intro j h1 h2
    have := hkmin j (Finset.mem_Icc.2 ⟨h1, h2⟩)
    rw [← ENat.natCast_toNat (hfin k (by omega)), ← ENat.natCast_toNat (hfin j (by omega))]
    exact_mod_cast this
  by_cases h : alpha G M (.orig (x k)) = parityOf (k - 1)
  · obtain ⟨hc, hlt⟩ := D.caseA (a := a) (k := k) (by omega) (by omega) hva h
      (fun j h1 h2 => hmin j h1 (by omega))
    by_cases hkb : k < b
    · exact absurd (lt_of_le_of_lt (hmin (k + 1) (by omega) (by omega)) hlt) (lt_irrefl _)
    · right; rwa [show b = k by omega]
  · have h' : alpha G M (.orig (x k)) = parityOf (L - k - 1) := by
      rw [parity_eq_or _ _ (Ne.symm h), ← parityOf_succ, parityOf_eq_iff]; omega
    have e5 : L - (L - k) = k := by omega
    have e6 : L - (L - k + 1) = k - 1 := by omega
    have := D.rev.caseA (a := L - 1 - b) (k := L - k) (by omega) (by omega)
      (by
        show vlevelE G M s(.orig (x (L - (L - 1 - b))), .orig (x (L - (L - 1 - b + 1)))) = _
        rw [show L - (L - 1 - b) = b + 1 by omega, show L - (L - 1 - b + 1) = b by omega,
          Sym2.eq_swap]
        exact hvb)
      (by show alpha G M (.orig (x (L - (L - k)))) = _; rw [e5]; exact h')
      (by
        intro j h1 h2
        show distA G M (.orig (x (L - (L - k)))) ≤ distA G M (.orig (x (L - j)))
        rw [e5]; exact hmin (L - j) (by omega) (by omega))
    beta_reduce at this
    rw [e5, e6] at this
    obtain ⟨hc, hlt⟩ := this
    by_cases hka : a + 1 < k
    · exact absurd (lt_of_le_of_lt (hmin (k - 1) (by omega) (by omega)) hlt) (lt_irrefl _)
    · left
      rw [show a = k - 1 by omega, show k - 1 + 1 = k by omega]
      exact hc
theorem SAPData.exists_ABT (D : SAPData G M x L) : ∃ par, IsABT G M par ∧
    ∀ j, j < L → InABD G M s(.orig (x j), .orig (x (j + 1))) →
      IsTreeEdge G M par s(.orig (x j), .orig (x (j + 1))) := by
  classical
  have hL := D.odd
  let adjX : ExtV V → ExtV V → Prop :=
    fun v w => ∃ j, j < L ∧ s(v, w) = s(.orig (x j), .orig (x (j + 1)))
  have uniq : ∀ v w w', adjX v w → adjX v w' → w ∈ candParents G M v →
      w' ∈ candParents G M v → w = w' := by
    rintro v w w' ⟨j, hj, hw⟩ ⟨j', hj', hw'⟩ hc hc'
    have r1 := cand_rho hc
    have r2 := cand_rho hc'
    rw [Sym2.eq_swap, hw, D.rho j hj] at r1
    rw [Sym2.eq_swap, hw', D.rho j' hj', ← r1, parityOf_eq_iff] at r2
    rw [Sym2.eq_iff] at hw hw'
    rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hw' with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · have := D.inj _ _ (by omega) (by omega) (ExtV.orig.inj (h1.symm.trans h3))
      subst this; rw [h2, h4]
    · have := D.inj _ _ (by omega) (by omega) (ExtV.orig.inj (h1.symm.trans h3)); omega
    · have := D.inj _ _ (by omega) (by omega) (ExtV.orig.inj (h1.symm.trans h3)); omega
    · have := D.inj _ _ (by omega) (by omega) (ExtV.orig.inj (h1.symm.trans h3))
      have : j = j' := by omega
      subst this; rw [h2, h4]
  have key : ∀ v, ∃ w, ((∃ w', adjX v w' ∧ w' ∈ candParents G M v) →
      adjX v w ∧ w ∈ candParents G M v) ∧
      ((∃ w', w' ∈ candParents G M v) → w ∈ candParents G M v) := by
    intro v
    by_cases h : ∃ w', adjX v w' ∧ w' ∈ candParents G M v
    · obtain ⟨w, hw⟩ := h; exact ⟨w, fun _ => hw, fun _ => hw.2⟩
    · by_cases h' : ∃ w', w' ∈ candParents G M v
      · obtain ⟨w, hw⟩ := h'; exact ⟨w, fun h2 => absurd h2 h, fun _ => hw⟩
      · exact ⟨v, fun h2 => absurd h2 h, fun h2 => absurd h2 h'⟩
  choose par hpar using key
  refine ⟨par, fun v hf hv => (hpar v).2 (cand_nonempty hv hf), ?_⟩
  rintro j hj ⟨u, u', ⟨hu, hc⟩, he⟩
  have hX : adjX u u' := ⟨j, hj, he.symm⟩
  obtain ⟨hX', hc'⟩ := (hpar u).1 ⟨u', hX, hc⟩
  have hpu := uniq u _ _ hX' hX hc' hc
  refine ⟨u, ?_, hu, by rw [hpu]; exact he⟩
  intro hf; subst hf
  rw [Sym2.eq_iff] at he
  rcases he with ⟨h1, -⟩ | ⟨-, h1⟩ <;> cases h1
theorem altOff_getVert {W : Type} {H : SimpleGraph W} {S : Set (Sym2 W)} {u v : W}
    (p : H.Walk u v) (c : ℕ) (h : AltOff S c p) :
    ∀ j, j < p.length → (s(p.getVert j, p.getVert (j + 1)) ∈ S ↔ (c + j) % 2 = 1) := by
  induction p generalizing c with
  | nil => intro j hj; simp at hj
  | @cons a b w hab q ih =>
    intro j hj
    rw [altOff_cons] at h
    obtain ⟨h1, h2⟩ := h
    cases j with
    | zero =>
      rw [Walk.getVert_cons_succ, Walk.getVert_zero, Walk.getVert_zero]
      simpa using h1
    | succ j =>
      rw [Walk.getVert_cons_succ, Walk.getVert_cons_succ]
      rw [ih (c + 1) h2 j (by simp at hj; omega)]
      constructor <;> intro h <;> omega
theorem sapData_of {u₁ u₂ : V} (X : G.Walk u₁ u₂) (hX : IsShortestAugPath M X) :
    SAPData G M (fun j => X.getVert j) X.length ∧ 2 * ell M + 5 = X.length + 4 := by
  obtain ⟨⟨⟨hpath, halt⟩, hne, h1, h2⟩, hlen⟩ := hX
  have hhd : ∀ e ∈ X.edges.head?, e ∉ M.edgeSet := by
    intro e he
    cases X with
    | nil => simp at he
    | cons h q =>
      simp only [Walk.edges_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at he
      subst he; exact fun hm => h1 _ hm (Sym2.mem_mk_left _ _)
  have hA : AltOff M.edgeSet 0 X := ((isAlternatingWrt_iff_of_head X hhd).1 halt).2
  have D : SAPData G M (fun j => X.getVert j) X.length := {
    inj := fun i j hi hj h => by
      rw [Walk.getVert_eq_support_getElem X hi, Walk.getVert_eq_support_getElem X hj] at h
      exact (List.Nodup.getElem_inj_iff ((Walk.isPath_def _).1 hpath)).1 h
    adj := fun j hj => X.adj_getVert_succ hj
    mem := fun j hj => by have := altOff_getVert X 0 hA j hj; simpa using this
    free0 := by simpa using h1
    freeL := by simpa using h2
    pos := by
      rcases Nat.eq_zero_or_pos X.length with h | h
      · exact absurd (Walk.eq_of_length_eq_zero h) hne
      · exact h }
  refine ⟨D, ?_⟩
  have := D.odd
  unfold ell; rw [← hlen, ENat.toNat_natCast]; omega
theorem support_getElem?_iff {u v : V} (X : G.Walk u v) (i : ℕ) (y : V) :
    X.support[i]? = some y ↔ i ≤ X.length ∧ X.getVert i = y := by
  constructor
  · intro h
    by_cases hi : i ≤ X.length
    · rw [← Walk.getVert_eq_support_getElem? X hi] at h
      exact ⟨hi, Option.some.inj h⟩
    · rw [List.getElem?_eq_none (by rw [Walk.length_support]; omega)] at h; cases h
  · rintro ⟨hi, rfl⟩; exact (Walk.getVert_eq_support_getElem? X hi).symm
end ForgetAlt.DU
namespace ForgetAlt.DU
open BergeMatching.Core SimpleGraph
variable {V : Type} {G : SimpleGraph V} {M : G.Subgraph} {x : ℕ → V} {L : ℕ}
theorem SAPData.exists_crossing [Finite V] (hM : M.IsMatching) (D : SAPData G M x L)
    (hA : HasAugPath M) (hell : 2 * ell M + 5 = L + 4) :
    ∃ i, i < L ∧ IsCritical G M s(.orig (x i), .orig (x (i + 1))) ∧
      vlevelE G M s(.orig (x i), .orig (x (i + 1))) = ((L + 4 : ℕ) : ℕ∞) ∧
      InEstar G M (x i) (x (i + 1)) := by
  classical
  obtain ⟨par, hT, htree⟩ := D.exists_ABT
  have hQ0 : InSubtree G M par (.orig (x 0)) (.orig (x 0)) := ⟨D.reach 0 (by omega), 0, rfl⟩
  have hQL : ¬ InSubtree G M par (.orig (x 0)) (.orig (x L)) := by
    intro h
    have := root_unique hT D.free0 D.freeL h ⟨D.reach L le_rfl, 0, rfl⟩
    have := D.inj 0 L (by omega) le_rfl this
    have := D.pos; omega
  have hex : ∃ m, ¬ InSubtree G M par (.orig (x 0)) (.orig (x m)) := ⟨L, hQL⟩
  have hm := Nat.find_spec hex
  have hmL : Nat.find hex ≤ L := Nat.find_min' hex hQL
  have hm0 : Nat.find hex ≠ 0 := fun h => hm (by rw [h]; exact hQ0)
  have hQi : InSubtree G M par (.orig (x 0)) (.orig (x (Nat.find hex - 1))) := by
    by_contra h; exact Nat.find_min hex (by omega : Nat.find hex - 1 < Nat.find hex) h
  have hQi1 : ¬ InSubtree G M par (.orig (x 0)) (.orig (x (Nat.find hex - 1 + 1))) := by
    rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega]; exact hm
  have hiL : Nat.find hex - 1 < L := by omega
  generalize Nat.find hex - 1 = i at hQi hQi1 hiL
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (D.reach (i + 1) hiL).ne
  obtain ⟨u', hu', hsub⟩ := exists_root hT n (x (i + 1)) hn.symm
  have hne : x 0 ≠ u' := fun h => hQi1 (h ▸ hsub)
  have hnt : ¬ IsTreeEdge G M par s(.orig (x i), .orig (x (i + 1))) := by
    rintro ⟨v, hvf, hvR, hv⟩
    rw [Sym2.eq_iff] at hv
    rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h1
      have : InSubtree G M par (.orig u') (.orig (x i)) := subtree_child hvR hvf (by rw [← h2]; exact hsub)
      exact hne (root_unique hT D.free0 hu' hQi this)
    · subst h2
      exact hQi1 (subtree_child hvR hvf (by rw [← h1]; exact hQi))
  have hedge : s(ExtV.orig (x i), ExtV.orig (x (i + 1))) ∈ (extGraph G M).edgeSet :=
    (extGraph G M).mem_edgeSet.2 (orig_adj (D.adj i hiL))
  have hcrit : IsCritical G M s(.orig (x i), .orig (x (i + 1))) :=
    ⟨hedge, fun h => hnt (htree i hiL h)⟩
  have hinc : IsIncoming G M par (.orig u') s(.orig (x i), .orig (x (i + 1))) :=
    ⟨hedge, hnt, .orig (x i), .orig (x (i + 1)), rfl,
      fun h => hne (root_unique hT D.free0 hu' hQi h), hsub⟩
  have h38 := lemma_3_8 G M hM par hT
  have hlow : ((L + 4 : ℕ) : ℕ∞) ≤ vlevelE G M s(.orig (x i), .orig (x (i + 1))) := by
    have := (h38.2 hA u' hu').1
    rw [hell] at this
    refine this.trans ?_
    rw [h38.1 _ (reach_orig_free hu').1]
    exact iInf₂_le _ hinc
  have hv := le_antisymm (D.vlevel_le i hiL) hlow
  refine ⟨i, hiL, hcrit, hv, hcrit, ⟨by rw [hell]; exact hv, par, hT, ?_⟩⟩
  exact ⟨_, _, rfl, x 0, u', hne, D.free0, hu', hQi, hsub⟩
end ForgetAlt.DU
open ForgetAlt BergeMatching.Core
theorem solution {V : Type} [Finite V] (G : SimpleGraph V) (M : G.Subgraph) (hM : M.IsMatching)
    {u₁ u₂ : V} (X : G.Walk u₁ u₂) (hX : IsShortestAugPath M X) :
    ∃ (i : ℕ) (y z : V), X.support[i]? = some y ∧ X.support[i + 1]? = some z ∧
      IsCritical G M s(.orig y, .orig z) ∧
      vlevelE G M s(.orig y, .orig z) = ((2 * ell M + 5 : ℕ) : ℕ∞) ∧ InEstar G M y z ∧
      ∀ (j : ℕ) (w w' : V), j ≠ i → X.support[j]? = some w → X.support[j + 1]? = some w' →
        vlevelE G M s(.orig w, .orig w') = ((2 * ell M + 5 : ℕ) : ℕ∞) →
          ¬ IsCritical G M s(.orig w, .orig w') ∧
          (j < i → ExtV.orig w ∈ candParents G M (.orig w')) ∧
          (i < j → ExtV.orig w' ∈ candParents G M (.orig w)) := by
  obtain ⟨D, hell⟩ := DU.sapData_of X hX
  have hA : HasAugPath M := ⟨u₁, u₂, X, hX.1⟩
  obtain ⟨i, hiL, hcrit, hv, hstar⟩ := D.exists_crossing hM hA hell
  refine ⟨i, X.getVert i, X.getVert (i + 1), (DU.support_getElem?_iff X _ _).2 ⟨by omega, rfl⟩,
    (DU.support_getElem?_iff X _ _).2 ⟨by omega, rfl⟩, hcrit, by rw [hell]; exact hv, hstar, ?_⟩
  intro j w w' hji hw hw' hvol
  obtain ⟨hj, rfl⟩ := (DU.support_getElem?_iff X _ _).1 hw
  obtain ⟨hj', rfl⟩ := (DU.support_getElem?_iff X _ _).1 hw'
  rw [hell] at hvol
  rcases lt_or_gt_of_ne hji with hlt | hgt
  · rcases D.claim hlt hiL hvol hv with h | h
    · exact ⟨fun hc => hc.2 ⟨_, _, ⟨D.reach (j + 1) hj', h⟩, Sym2.eq_swap⟩, fun _ => h,
        fun h' => absurd h' (by omega)⟩
    · exact absurd ⟨_, _, ⟨D.reach i hiL.le, h⟩, rfl⟩ hcrit.2
  · rcases D.claim hgt (by omega) hv hvol with h | h
    · exact absurd ⟨_, _, ⟨D.reach (i + 1) hiL, h⟩, Sym2.eq_swap⟩ hcrit.2
    · exact ⟨fun hc => hc.2 ⟨_, _, ⟨D.reach j hj, h⟩, rfl⟩, fun h' => absurd h' (by omega),
        fun _ => h⟩
