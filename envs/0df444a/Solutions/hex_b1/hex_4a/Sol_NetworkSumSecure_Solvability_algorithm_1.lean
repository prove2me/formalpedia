-- Prove2me | solution 1 for NetworkSumSecure.Solvability.algorithm_1
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T09:40:23.111153+00:00
-- url     : https://prove2.me/submissions/eed1110e-61c7-4d21-88f9-3a63399ca895

import Mathlib
import Definitions.hex_e3.hex_01.Def_NetworkSumSecure_Solvability_encoding
import Definitions.hex_7b.hex_37.Def_NetworkSumSecure_Solvability_network
import Definitions.hex_60.hex_8b.Def_NetworkSumSecure_Solvability_algorithm

section
open Classical

namespace NetworkSumSecure.Solvability
namespace Dev.Com

variable {V E U F : Type} [Field F] [Fintype E] {N : Network V E U} {z : U → ℕ}

/-- The causal traversal is a fixed point of the local rule. -/
theorem exec_fix (C : LocalCode N F z) (m : U → F) (k : Keys F z) (e : E) :
    execute C m k e = localSymbol C m k (execute C m k) e := by
  classical
  set l := List.ofFn C.order.edge with hl
  have hex : execute C m k = l.foldl
      (fun state e => Function.update state e (localSymbol C m k state e)) (fun _ => 0) := by
    unfold execute; rfl
  have hpw : l.Pairwise (fun a b => C.order.edge.symm a < C.order.edge.symm b) := by
    rw [hl, List.pairwise_ofFn]
    intro i j hij
    simpa using hij
  have hmem : e ∈ l := by
    rw [hl, List.mem_ofFn]
    exact ⟨C.order.edge.symm e, by simp⟩
  obtain ⟨l1, l2, h12⟩ := List.append_of_mem hmem
  have keep : ∀ (t : List E) (s : E → F) (x : E), x ∉ t →
      t.foldl (fun state e => Function.update state e (localSymbol C m k state e)) s x = s x := by
    intro t
    induction t with
    | nil => intro s x _; rfl
    | cons a t ih =>
      intro s x hx
      simp only [List.mem_cons, not_or] at hx
      rw [List.foldl_cons, ih _ _ hx.2, Function.update_of_ne hx.1]
  rw [h12] at hpw
  have h2 : ∀ b ∈ l2, C.order.edge.symm e < C.order.edge.symm b := by
    have := (List.pairwise_append.mp hpw).2.1
    exact (List.pairwise_cons.mp this).1
  set s1 := l1.foldl (fun state e => Function.update state e (localSymbol C m k state e))
    (fun _ => 0) with hs1
  set s2 := Function.update s1 e (localSymbol C m k s1 e) with hs2
  have hfin : execute C m k = l2.foldl
      (fun state e => Function.update state e (localSymbol C m k state e)) s2 := by
    rw [hex, h12, List.foldl_append, List.foldl_cons]
  have he2 : e ∉ l2 := fun h => lt_irrefl _ (h2 e h)
  have hval : execute C m k e = localSymbol C m k s1 e := by
    rw [hfin, keep l2 s2 e he2, hs2, Function.update_self]
  rw [hval]
  unfold localSymbol
  split_ifs with h
  · rfl
  · refine Finset.sum_congr rfl (fun d hd => ?_)
    have hd' : N.graph.head d = N.graph.tail e := by
      simpa [incoming] using hd
    have hlt := C.order.before d e hd'
    have hde : d ≠ e := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
    have hd2 : d ∉ l2 := fun h => lt_asymm hlt (h2 d h)
    rw [hfin, keep l2 s2 d hd2, hs2, Function.update_of_ne hde]

theorem col_source (C : LocalCode N F z) (e : E) (i : U) (h : N.graph.tail e = N.user i)
    (c : Coord z) :
    globalColumn C e c = if h' : c.1 = i then C.userCoeff i e (h' ▸ c.2) else 0 := by
  classical
  unfold globalColumn
  rw [exec_fix]
  unfold localSymbol
  have hex : ∃ i, N.graph.tail e = N.user i := ⟨i, h⟩
  rw [dif_pos hex]
  have hi : Classical.choose hex = i :=
    N.users_distinct ((Classical.choose_spec hex).symm.trans h)
  simp only []
  rw [hi]
  obtain ⟨u, o⟩ := c
  dsimp only
  by_cases hu : u = i
  · subst hu
    rw [dif_pos rfl]
    cases o with
    | none =>
      have h1 : ∀ x : Fin (z u), (⟨u, none⟩ : Coord z) ≠ ⟨u, some x⟩ := by
        intro x hx
        simp at hx
      simp [h1]
    | some j =>
      have h1 : (⟨u, some j⟩ : Coord z) ≠ ⟨u, none⟩ := by
        intro hx; simp at hx
      have h2 : ∀ x : Fin (z u), ((⟨u, some j⟩ : Coord z) = ⟨u, some x⟩) = (j = x) := by
        intro x; simp
      simp only [if_neg h1, h2]
      simp
  · rw [dif_neg hu]
    have h1 : (⟨u, o⟩ : Coord z) ≠ ⟨i, none⟩ := fun hx => hu (congrArg Sigma.fst hx)
    have h2 : ∀ x : Fin (z i), (⟨u, o⟩ : Coord z) ≠ ⟨i, some x⟩ :=
      fun x hx => hu (congrArg Sigma.fst hx)
    simp [h1, h2]

theorem col_relay (C : LocalCode N F z) (e : E) (h : ¬ ∃ i, N.graph.tail e = N.user i) :
    globalColumn C e = ∑ d ∈ incoming N (N.graph.tail e), C.relayCoeff d e • globalColumn C d := by
  classical
  funext c
  unfold globalColumn
  rw [exec_fix]
  unfold localSymbol
  rw [dif_neg h]
  simp

/-- Columns are determined by the two local rules. -/
theorem col_unique (C : LocalCode N F z) (g : E → Coord z → F)
    (hs : ∀ e i, N.graph.tail e = N.user i → g e = globalColumn C e)
    (hr : ∀ e, (¬ ∃ i, N.graph.tail e = N.user i) →
      g e = ∑ d ∈ incoming N (N.graph.tail e), C.relayCoeff d e • g d) :
    ∀ e, globalColumn C e = g e := by
  classical
  have key : ∀ n : ℕ, ∀ e : E, (C.order.edge.symm e).val = n → globalColumn C e = g e := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro e he
      by_cases h : ∃ i, N.graph.tail e = N.user i
      · obtain ⟨i, hi⟩ := h
        exact (hs e i hi).symm
      · rw [col_relay C e h, hr e h]
        refine Finset.sum_congr rfl (fun d hd => ?_)
        have hd' : N.graph.head d = N.graph.tail e := by simpa [incoming] using hd
        have hlt := C.order.before d e hd'
        rw [ih _ (he ▸ (Fin.lt_def.mp hlt)) d rfl]
  exact fun e => key _ e rfl

/-- A finite vector space over a finite field is not a union of fewer than `q` proper subspaces. -/
theorem exists_avoid {K W ι : Type*} [Field K] [Fintype K] [AddCommGroup W] [Module K W]
    [Finite W] (s : Finset ι) (P : ι → Submodule K W) (hP : ∀ i ∈ s, P i ≠ ⊤)
    (hs : s.card < Fintype.card K) : ∃ w : W, ∀ i ∈ s, w ∉ P i := by
  classical
  haveI : Fintype W := Fintype.ofFinite W
  by_contra hc
  push Not at hc
  have hcard : ∀ i ∈ s, Fintype.card (P i) * Fintype.card K ≤ Fintype.card W := by
    intro i hi
    have hlt : Module.finrank K (P i) < Module.finrank K W := Submodule.finrank_lt (hP i hi)
    rw [Module.card_eq_pow_finrank (K := K) (V := P i),
      Module.card_eq_pow_finrank (K := K) (V := W), ← pow_succ]
    exact Nat.pow_le_pow_right Fintype.card_pos hlt
  have huniv : (Finset.univ : Finset W) ⊆ s.biUnion (fun i => (Finset.univ.filter (· ∈ P i))) := by
    intro w _
    obtain ⟨i, hi, hw⟩ := hc w
    exact Finset.mem_biUnion.mpr ⟨i, hi, by simpa using hw⟩
  have h1 := (Finset.card_le_card huniv).trans Finset.card_biUnion_le
  have h2 : Fintype.card W * Fintype.card K ≤ s.card * Fintype.card W := by
    calc Fintype.card W * Fintype.card K
        ≤ (∑ i ∈ s, (Finset.univ.filter (· ∈ P i)).card) * Fintype.card K :=
          Nat.mul_le_mul_right _ (by simpa using h1)
      _ = ∑ i ∈ s, Fintype.card (P i) * Fintype.card K := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Fintype.card_subtype]
      _ ≤ ∑ i ∈ s, Fintype.card W := Finset.sum_le_sum hcard
      _ = s.card * Fintype.card W := by simp
  have hW : 0 < Fintype.card W := Fintype.card_pos
  rw [Nat.mul_comm s.card] at h2
  exact absurd (Nat.le_of_mul_le_mul_left h2 hW) (not_le.mpr hs)

end Dev.Com
end NetworkSumSecure.Solvability
end

section
open Classical

namespace NetworkSumSecure.Solvability
namespace Dev.Path

variable {V E U : Type}

theorem path_props (G : AtomicDynRouting.ResidenceTime.Network V E) (w : V) :
    ∀ (l : List E) (u : V), G.IsPathFrom u w l →
      (∀ h : 0 < l.length, G.tail (l[0]) = u) ∧
      (∀ (m : ℕ) (h : m + 1 < l.length), G.head (l[m]) = G.tail (l[m + 1])) ∧
      (∀ h : l ≠ [], G.head (l.getLast h) = w) := by
  intro l
  induction l with
  | nil => intro u _; exact ⟨fun h => by simp at h, fun m h => by simp at h, fun h => absurd rfl h⟩
  | cons e l ih =>
    intro u hp
    obtain ⟨h1, h2⟩ := hp
    obtain ⟨a, b, c⟩ := ih _ h2
    refine ⟨fun _ => h1, ?_, ?_⟩
    · intro m hm
      cases m with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        have : 0 < l.length := by simpa using hm
        exact (a this).symm
      | succ m =>
        simp only [List.getElem_cons_succ]
        exact b m (by simpa using hm)
    · intro _
      by_cases hl : l = []
      · subst hl
        exact h2
      · rw [List.getLast_cons hl]; exact c hl

variable {N : Network V E U}

theorem len_pos (p : UserPath N) : 0 < p.edges.length := List.length_pos_of_ne_nil p.nonempty

theorem tail_zero (p : UserPath N) :
    N.graph.tail (p.edges[0]'(len_pos p)) = N.user p.start :=
  (path_props N.graph N.server p.edges _ p.follows).1 (len_pos p)

theorem head_tail (p : UserPath N) (m : ℕ) (h : m + 1 < p.edges.length) :
    N.graph.head (p.edges[m]) = N.graph.tail (p.edges[m + 1]) :=
  (path_props N.graph N.server p.edges _ p.follows).2.1 m h

theorem head_last (p : UserPath N) : N.graph.head p.last = N.server :=
  (path_props N.graph N.server p.edges _ p.follows).2.2 p.nonempty

theorem first_eq (p : UserPath N) : p.first = p.edges[0]'(len_pos p) := by
  unfold UserPath.first
  rw [List.head_eq_getElem]

theorem tail_first (p : UserPath N) : N.graph.tail p.first = N.user p.start := by
  rw [first_eq]; exact tail_zero p

theorem last_eq (p : UserPath N) :
    p.last = p.edges[p.edges.length - 1]'(by have := len_pos p; omega) := by
  unfold UserPath.last
  rw [List.getLast_eq_getElem]

theorem first_mem (p : UserPath N) : p.first ∈ p.edges := List.head_mem _
theorem last_mem (p : UserPath N) : p.last ∈ p.edges := List.getLast_mem _

theorem tail_succ_not_user (p : UserPath N) (m : ℕ) (h : m + 1 < p.edges.length) :
    ¬ ∃ i, N.graph.tail (p.edges[m + 1]) = N.user i := by
  rintro ⟨i, hi⟩
  rw [← head_tail p m h] at hi
  exact N.no_user_input i _ hi

/-- A topological order of the edges exists. -/
theorem exists_order [Fintype E] (N : Network V E U) : Nonempty (EdgeOrder N) := by
  classical
  let R : E → E → Prop := fun d e => ∃ P, N.graph.IsPathFrom (N.graph.head d) (N.graph.tail e) P
  have app : ∀ (P Q : List E) (a b c : V), N.graph.IsPathFrom a b P → N.graph.IsPathFrom b c Q →
      N.graph.IsPathFrom a c (P ++ Q) := by
    intro P
    induction P with
    | nil => intro Q a b c h1 h2; cases h1; exact h2
    | cons x P ih => intro Q a b c h1 h2; exact ⟨h1.1, ih _ _ _ _ h1.2 h2⟩
  have trans : ∀ a b c, R a b → R b c → R a c := by
    rintro a b c ⟨P, hP⟩ ⟨Q, hQ⟩
    have h2 : N.graph.IsPathFrom (N.graph.tail b) (N.graph.tail c) (b :: Q) := ⟨rfl, hQ⟩
    exact ⟨_, app _ _ _ _ _ hP h2⟩
  have irr : ∀ a, ¬ R a a := by
    rintro a ⟨P, hP⟩
    have h2 : N.graph.IsPathFrom (N.graph.tail a) (N.graph.tail a) (a :: P) := ⟨rfl, hP⟩
    have := N.acyclic _ _ h2
    simp at this
  let μ : E → ℕ := fun e => (Finset.univ.filter (fun d => R d e)).card
  have mono : ∀ d e, R d e → μ d < μ e := by
    intro d e h
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).mpr ⟨d, ?_, ?_⟩)
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact trans _ _ _ hx h
    · simpa using h
    · simpa using irr d
  let key : E → ℕ ×ₗ Fin (Fintype.card E) := fun e => toLex (μ e, Fintype.equivFin E e)
  have kinj : Function.Injective key := by
    intro a b h
    have := congrArg (fun x => (ofLex x).2) h
    exact (Fintype.equivFin E).injective this
  letI : LinearOrder E := LinearOrder.lift' key kinj
  let o := Fintype.orderIsoFinOfCardEq E (k := Fintype.card E) rfl
  refine ⟨⟨o.toEquiv, ?_⟩⟩
  intro d e h
  show o.symm d < o.symm e
  rw [o.symm.lt_iff_lt]
  show key d < key e
  have hR : R d e := ⟨[], h⟩
  exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (mono d e hR))

/-- A path with edges lists is increasing in any topological order, hence has no repeats. -/
theorem order_mono [Fintype E] (O : EdgeOrder N) (p : UserPath N) :
    ∀ (a b : ℕ) (hb : b < p.edges.length) (hab : a < b),
      O.edge.symm (p.edges[a]'(by omega)) < O.edge.symm (p.edges[b]) := by
  intro a b
  induction b with
  | zero => intro _ h; omega
  | succ b ih =>
    intro hb hab
    have step : O.edge.symm (p.edges[b]'(by omega)) < O.edge.symm (p.edges[b + 1]) :=
      O.before _ _ (head_tail p b hb)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hab with h | h
    · exact lt_trans (ih (by omega) h) step
    · subst h; exact step

end Dev.Path
end NetworkSumSecure.Solvability
end

section
open Classical
open scoped BigOperators

namespace NetworkSumSecure.Solvability
namespace Dev.Alg

variable {V E U F : Type} [Field F] [Fintype E] [Fintype U]
variable {N : Network V E U} {n : ℕ} {D : PathData N n}

theorem exists_init (D : PathData N n) : Nonempty (Initialization D) := by
  classical
  have hemb : ∀ i : U, Nonempty ({j : Fin n // (D.Q j).start = i} ↪ Option (Fin (pathKeys D.Q i))) := by
    intro i
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_subtype, Fintype.card_option, Fintype.card_fin]
    unfold pathKeys pathCount
    omega
  have f := fun i => Classical.choice (hemb i)
  have key : ∀ (i i' : U) (x : {j : Fin n // (D.Q j).start = i})
      (y : {j : Fin n // (D.Q j).start = i'}),
      (⟨i, f i x⟩ : Coord (pathKeys D.Q)) = ⟨i', f i' y⟩ → x.val = y.val := by
    intro i i' x y h
    have h1 : i = i' := congrArg Sigma.fst h
    subst h1
    have h2 := eq_of_heq (Sigma.mk.inj_iff.mp h).2
    exact congrArg Subtype.val ((f i).injective h2)
  refine ⟨⟨fun j => ⟨(D.Q j).start, f (D.Q j).start ⟨j, rfl⟩⟩, fun _ => rfl, ?_, ?_⟩⟩
  · intro a b h
    exact key _ _ _ _ h
  · rintro ⟨i, c⟩ hc
    have hbij : Function.Surjective (f i) := by
      refine ((Fintype.bijective_iff_injective_and_card (f i)).mpr ⟨(f i).injective, ?_⟩).2
      rw [Fintype.card_subtype, Fintype.card_option, Fintype.card_fin]
      have : 0 < pathCount D.Q i := hc
      unfold pathKeys pathCount at *
      omega
    obtain ⟨⟨j, hj⟩, hjc⟩ := hbij c
    refine ⟨j, ?_⟩
    subst hj
    exact congrArg (Sigma.mk (β := fun i => Option (Fin (pathKeys D.Q i))) _) hjc

noncomputable def lab (I : Initialization D) (j : Fin n) : ActiveCoord D :=
  ⟨I.label j, by
    show 0 < pathCount D.Q (I.label j).1
    rw [I.own_user]
    unfold pathCount
    exact Finset.card_pos.mpr ⟨j, by simp⟩⟩

theorem lab_bij (I : Initialization D) : Function.Bijective (lab I) := by
  constructor
  · intro a b h
    exact I.injective (congrArg Subtype.val h)
  · rintro ⟨c, hc⟩
    obtain ⟨j, hj⟩ := I.covers c hc
    exact ⟨j, Subtype.ext hj⟩

/-- Processed edges after `t` steps of the traversal. -/
def Done (D : PathData N n) (O : EdgeOrder N) (t : ℕ) (e : E) : Prop :=
  (∃ i, N.graph.tail e = N.user i) ∨ e ∈ (relayTraversal D O).take t

theorem mem_trav (O : EdgeOrder N) (e : E) :
    e ∈ relayTraversal D O ↔ usedEdge D e ∧ ¬ ∃ i, N.graph.tail e = N.user i := by
  unfold relayTraversal
  rw [List.mem_filter, List.mem_ofFn]
  constructor
  · rintro ⟨-, h⟩; simpa using h
  · intro h; exact ⟨⟨O.edge.symm e, by simp⟩, by simpa using h⟩

theorem trav_pairwise (O : EdgeOrder N) :
    (relayTraversal D O).Pairwise (fun a b => O.edge.symm a < O.edge.symm b) := by
  unfold relayTraversal
  apply List.Pairwise.filter
  rw [List.pairwise_ofFn]
  intro i j hij
  simpa using hij

theorem trav_lt (O : EdgeOrder N) (a b : ℕ) (ha : a < (relayTraversal D O).length)
    (hb : b < (relayTraversal D O).length) :
    O.edge.symm ((relayTraversal D O)[a]) < O.edge.symm ((relayTraversal D O)[b]) ↔ a < b := by
  have hp := List.pairwise_iff_getElem.mp (trav_pairwise (D := D) O)
  constructor
  · intro h
    rcases lt_trichotomy a b with h1 | h1 | h1
    · exact h1
    · subst h1; exact absurd h (lt_irrefl _)
    · exact absurd h (lt_asymm (hp b a hb ha h1))
  · exact fun h => hp a b ha hb h

theorem mem_take_iff (O : EdgeOrder N) (t : ℕ) (ht : t < (relayTraversal D O).length) (x : E) :
    x ∈ (relayTraversal D O).take t ↔ x ∈ relayTraversal D O ∧
      O.edge.symm x < O.edge.symm ((relayTraversal D O)[t]) := by
  constructor
  · intro h
    obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp h
    rw [List.getElem_take]
    have hat : a < t := by simp at ha; omega
    exact ⟨List.getElem_mem _, (trav_lt O a t (by omega) ht).mpr hat⟩
  · rintro ⟨h, hlt⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp h
    rw [trav_lt O a t ha ht] at hlt
    exact List.mem_iff_getElem.mpr ⟨a, by simp; omega, by simp⟩

theorem done_succ (O : EdgeOrder N) (t : ℕ) (ht : t < (relayTraversal D O).length) (x : E) :
    Done D O (t + 1) x ↔ Done D O t x ∨ x = (relayTraversal D O)[t] := by
  unfold Done
  rw [List.take_add_one, List.getElem?_eq_getElem ht]
  simp only [Option.toList_some, List.mem_append, List.mem_singleton, or_assoc]

theorem not_done (O : EdgeOrder N) (t : ℕ) (ht : t < (relayTraversal D O).length) :
    ¬ Done D O t ((relayTraversal D O)[t]) := by
  rintro (h | h)
  · exact ((mem_trav O _).mp (List.getElem_mem ht)).2 h
  · rw [mem_take_iff O t ht] at h
    exact lt_irrefl _ h.2

/-- The current edge of a used path has a processed predecessor on it. -/
theorem pred_done (O : EdgeOrder N) (t : ℕ) (ht : t < (relayTraversal D O).length)
    (p : UserPath N) (hp : ∀ x ∈ p.edges, usedEdge D x)
    (he : (relayTraversal D O)[t] ∈ p.edges) :
    ∃ (m : ℕ) (h : m + 1 < p.edges.length), p.edges[m + 1] = (relayTraversal D O)[t] ∧
      Done D O t (p.edges[m]'(by omega)) ∧
      N.graph.head (p.edges[m]'(by omega)) = N.graph.tail ((relayTraversal D O)[t]) := by
  obtain ⟨a, ha, hae⟩ := List.mem_iff_getElem.mp he
  have hnu := ((mem_trav (D := D) O _).mp (List.getElem_mem ht)).2
  cases a with
  | zero =>
    exfalso
    apply hnu
    rw [← hae]
    exact ⟨_, Dev.Path.tail_zero p⟩
  | succ m =>
    have hht := Dev.Path.head_tail p m ha
    rw [hae] at hht
    refine ⟨m, ha, hae, ?_, hht⟩
    by_cases hu : ∃ i, N.graph.tail (p.edges[m]'(by omega)) = N.user i
    · exact Or.inl hu
    · refine Or.inr ((mem_take_iff O t ht _).mpr ⟨(mem_trav O _).mpr ⟨hp _ (List.getElem_mem _), hu⟩, ?_⟩)
      exact O.before _ _ hht

structure Inv (D : PathData N n) (O : EdgeOrder N) (t : ℕ) (s : AlgorithmState D F) : Prop where
  front : ∀ j, ∃ (k : ℕ) (hk : k < (D.Q j).edges.length), s.frontier j = (D.Q j).edges[k] ∧
    ∀ (m : ℕ) (hm : m < (D.Q j).edges.length), Done D O t ((D.Q j).edges[m]) ↔ m ≤ k
  indep : LinearIndependent F (fun j => activeProjection D (s.columns (s.frontier j)))
  aux : ∀ i : {i : U // pathCount D.Q i = 0}, ∀ x ∈ (D.auxiliary i).edges, Done D O t x →
    (fun c : Option (Fin (pathKeys D.Q i.val)) => s.columns x ⟨i.val, c⟩) ≠ 0
  unused : ∀ e, ¬ usedEdge D e → s.columns e = 0
  real : ∀ x, (¬ ∃ i, N.graph.tail x = N.user i) → (Done D O t x ∨ ¬ usedEdge D x) →
    s.columns x ∈ columnSpan s.columns (incoming N (N.graph.tail x))
  src : ∀ e i, N.graph.tail e = N.user i → ∀ c : Coord (pathKeys D.Q), c.1 ≠ i → s.columns e c = 0

theorem used_Q (j : Fin n) : ∀ x ∈ (D.Q j).edges, usedEdge D x := fun _ h => Or.inl ⟨j, h⟩
theorem used_aux (i : {i : U // pathCount D.Q i = 0}) :
    ∀ x ∈ (D.auxiliary i).edges, usedEdge D x := fun _ h => Or.inr ⟨i, h⟩

theorem start_ne (i : {i : U // pathCount D.Q i = 0}) (j : Fin n) : (D.Q j).start ≠ i.val := by
  intro h
  have : 0 < pathCount D.Q i.val := by
    unfold pathCount
    exact Finset.card_pos.mpr ⟨j, by simpa using h⟩
  have := i.2
  omega

theorem Q_edge_unique (j k : Fin n) (e : E) (hj : e ∈ (D.Q j).edges) (hk : e ∈ (D.Q k).edges) :
    j = k := by
  by_contra h
  exact D.disjoint j k h e hj hk

theorem first_ne (i : {i : U // pathCount D.Q i = 0}) (j : Fin n) :
    (D.auxiliary i).first ≠ (D.Q j).first := by
  intro h
  have h1 := Dev.Path.tail_first (D.auxiliary i)
  have h2 := Dev.Path.tail_first (D.Q j)
  rw [h, h2, D.auxiliary_start] at h1
  exact start_ne i j (N.users_distinct h1)

theorem inv_init (O : EdgeOrder N) (I : Initialization D) :
    Inv D O 0 (initialState (F := F) I) := by
  classical
  have done0 : ∀ x, Done D O 0 x ↔ ∃ i, N.graph.tail x = N.user i := by
    intro x; unfold Done; simp
  have done_path : ∀ (p : UserPath N) (m : ℕ) (hm : m < p.edges.length),
      Done D O 0 (p.edges[m]) ↔ m = 0 := by
    intro p m hm
    rw [done0]
    cases m with
    | zero => exact ⟨fun _ => rfl, fun _ => ⟨_, Dev.Path.tail_zero p⟩⟩
    | succ m => exact ⟨fun h => absurd h (Dev.Path.tail_succ_not_user p m hm), fun h => by omega⟩
  have hcol : ∀ (e : E) (c : Coord (pathKeys D.Q)), (initialState (F := F) I).columns e c =
      (∑ j : Fin n, if (D.Q j).first = e ∧ I.label j = c then (1 : F) else 0) +
      ∑ i : {i : U // pathCount D.Q i = 0},
        if (D.auxiliary i).first = e ∧ c = ⟨i.val, none⟩ then (1 : F) else 0 := by
    intro e c
    unfold initialState
    dsimp only
    try congr!
  have hfr : ∀ j, (initialState (F := F) I).frontier j = (D.Q j).first := fun _ => rfl
  have colQ : ∀ j c, (initialState (F := F) I).columns (D.Q j).first c
      = if I.label j = c then (1 : F) else 0 := by
    intro j c
    rw [hcol]
    have h2 : (∑ i : {i : U // pathCount D.Q i = 0},
        if (D.auxiliary i).first = (D.Q j).first ∧ c = ⟨i.val, none⟩ then (1 : F) else 0) = 0 :=
      Finset.sum_eq_zero (fun i _ => by rw [if_neg]; rintro ⟨h, -⟩; exact first_ne i j h)
    rw [h2, add_zero, Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      rw [if_neg]
      rintro ⟨h, -⟩
      apply hk
      exact Q_edge_unique k j (D.Q j).first (h ▸ Dev.Path.first_mem (D.Q k))
        (Dev.Path.first_mem (D.Q j))
    · simp
  constructor
  · intro j
    refine ⟨0, Dev.Path.len_pos _, ?_, ?_⟩
    · rw [hfr, Dev.Path.first_eq]
    · intro m hm
      rw [done_path]
      omega
  · have : (fun j => activeProjection D ((initialState (F := F) I).columns
        ((initialState (F := F) I).frontier j)))
        = (Pi.basisFun F (ActiveCoord D)) ∘ (lab I) := by
      funext j ⟨c, hc⟩
      simp only [activeProjection, Function.comp_apply, Pi.basisFun_apply, hfr, colQ,
        Pi.single_apply, lab, Subtype.mk.injEq]
      simp only [eq_comm]
    rw [this]
    exact (Pi.basisFun F (ActiveCoord D)).linearIndependent.comp _ (lab_bij I).injective
  · intro i x hx hd h
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [done_path _ m hm] at hd
    subst hd
    have hf : (D.auxiliary i).edges[0] = (D.auxiliary i).first := (Dev.Path.first_eq _).symm
    have := congrFun h none
    simp only [Pi.zero_apply] at this
    rw [hf, hcol] at this
    have h1 : (∑ j : Fin n, if (D.Q j).first = (D.auxiliary i).first ∧
        I.label j = ⟨i.val, none⟩ then (1 : F) else 0) = 0 :=
      Finset.sum_eq_zero (fun j _ => by rw [if_neg]; rintro ⟨h, -⟩; exact first_ne i j h.symm)
    rw [h1, zero_add, Finset.sum_eq_single i] at this
    · simp at this
    · intro k _ hk
      rw [if_neg]
      rintro ⟨h, -⟩
      apply hk
      have a := Dev.Path.tail_first (D.auxiliary k)
      have b := Dev.Path.tail_first (D.auxiliary i)
      rw [h, b, D.auxiliary_start, D.auxiliary_start] at a
      exact Subtype.ext (N.users_distinct a).symm
    · simp
  · intro e he
    funext c
    rw [hcol, Pi.zero_apply, Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
    · intro i _
      rw [if_neg]
      rintro ⟨h, -⟩
      exact he (used_aux i e (h ▸ Dev.Path.first_mem _))
    · intro j _
      rw [if_neg]
      rintro ⟨h, -⟩
      exact he (used_Q j e (h ▸ Dev.Path.first_mem _))
  · intro x hx h
    rcases h with h | h
    · exact absurd ((done0 x).mp h) hx
    · have : (initialState (F := F) I).columns x = 0 := by
        funext c
        rw [hcol, Pi.zero_apply, Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
        · intro i _
          rw [if_neg]
          rintro ⟨h', -⟩
          exact h (used_aux i x (h' ▸ Dev.Path.first_mem _))
        · intro j _
          rw [if_neg]
          rintro ⟨h', -⟩
          exact h (used_Q j x (h' ▸ Dev.Path.first_mem _))
      rw [this]; exact Submodule.zero_mem _
  · intro e i hi c hc
    rw [hcol, Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
    · intro k _
      rw [if_neg]
      rintro ⟨h, h'⟩
      have a := Dev.Path.tail_first (D.auxiliary k)
      rw [h, hi, D.auxiliary_start] at a
      apply hc
      rw [h']
      exact (N.users_distinct a).symm
    · intro j _
      rw [if_neg]
      rintro ⟨h, h'⟩
      have a := Dev.Path.tail_first (D.Q j)
      rw [h, hi] at a
      apply hc
      rw [← h', I.own_user]
      exact (N.users_distinct a).symm

theorem exists_selection [Fintype F] (hq : Fintype.card U + 1 < Fintype.card F)
    (O : EdgeOrder N) (t : ℕ) (ht : t < (relayTraversal D O).length)
    (s : AlgorithmState D F) (hs : Inv D O t s) :
    ∃ v, LegalSelection s ((relayTraversal D O)[t]) v := by
  classical
  set e := (relayTraversal D O)[t] with he
  set Vs := columnSpan s.columns (incoming N (N.graph.tail e)) with hVs
  have hmemV : ∀ d, N.graph.head d = N.graph.tail e → s.columns d ∈ Vs := by
    intro d hd
    exact Submodule.subset_span ⟨⟨d, by simpa [incoming] using hd⟩, rfl⟩
  let proj : (Coord (pathKeys D.Q) → F) →ₗ[F] (ActiveCoord D → F) :=
    { toFun := activeProjection D
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let blk : (i : U) → (Coord (pathKeys D.Q) → F) →ₗ[F] (Option (Fin (pathKeys D.Q i)) → F) :=
    fun i =>
    { toFun := fun v c => v ⟨i, c⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let J : Finset (Fin n) := Finset.univ.filter (fun j => e ∈ (D.Q j).edges)
  let K : Finset {i : U // pathCount D.Q i = 0} :=
    Finset.univ.filter (fun i => e ∈ (D.auxiliary i).edges)
  let P : (Fin n ⊕ {i : U // pathCount D.Q i = 0}) → Submodule F Vs := fun x => match x with
    | Sum.inl j => (frontierSpan s j).comap (proj.comp Vs.subtype)
    | Sum.inr i => LinearMap.ker ((blk i.val).comp Vs.subtype)
  have hP : ∀ x ∈ J.disjSum K, P x ≠ ⊤ := by
    intro x hx htop
    rcases x with j | i
    · have hj : e ∈ (D.Q j).edges := by simpa [J] using hx
      obtain ⟨m, hm, hme, hdone, hhead⟩ := pred_done O t ht (D.Q j) (used_Q j) (he ▸ hj)
      obtain ⟨k, hk, hfk, hiff⟩ := hs.front j
      have h1 : m ≤ k := (hiff m (by omega)).mp hdone
      have h2 : ¬ (m + 1 ≤ k) := by
        intro h
        have := (hiff (m + 1) hm).mpr h
        rw [hme] at this
        exact not_done O t ht this
      have hmk : m = k := by omega
      subst hmk
      have hv := hmemV _ hhead
      have : (⟨_, hv⟩ : Vs) ∈ P (Sum.inl j) := by rw [htop]; trivial
      have h3 : activeProjection D (s.columns (s.frontier j)) ∈ frontierSpan s j := by
        rw [hfk]; exact this
      have h4 := hs.indep.notMem_span_image (s := {k | k ≠ j}) (x := j) (by simp)
      apply h4
      unfold frontierSpan at h3
      refine Submodule.span_mono ?_ h3
      rintro _ ⟨⟨k', hk'⟩, rfl⟩
      exact ⟨k', hk', rfl⟩
    · have hi : e ∈ (D.auxiliary i).edges := by simpa [K] using hx
      obtain ⟨m, hm, hme, hdone, hhead⟩ := pred_done O t ht (D.auxiliary i) (used_aux i) (he ▸ hi)
      have hv := hmemV _ hhead
      have : (⟨_, hv⟩ : Vs) ∈ P (Sum.inr i) := by rw [htop]; trivial
      exact hs.aux i _ (List.getElem_mem _) hdone this
  have hcard : (J.disjSum K).card < Fintype.card F := by
    rw [Finset.card_disjSum]
    have h1 : J.card ≤ 1 := by
      refine Finset.card_le_one.mpr (fun a ha b hb => ?_)
      have ha' : e ∈ (D.Q a).edges := by simpa [J] using ha
      have hb' : e ∈ (D.Q b).edges := by simpa [J] using hb
      exact Q_edge_unique a b e ha' hb'
    have h2 : K.card ≤ Fintype.card U :=
      (Finset.card_le_univ K).trans (Fintype.card_subtype_le _)
    omega
  obtain ⟨v, hv⟩ := Dev.Com.exists_avoid (J.disjSum K) P hP hcard
  refine ⟨v.val, v.2, ?_, ?_⟩
  · intro j hj h
    have : Sum.inl j ∈ J.disjSum K := by simp [J, hj]
    exact hv _ this h
  · intro i hi h
    have : Sum.inr i ∈ J.disjSum K := by simp [K, hi]
    exact hv _ this h

theorem indep_update {M : Type*} [AddCommGroup M] [Module F M] (f g : Fin n → M)
    (hf : LinearIndependent F f) (j : Fin n) (hg : ∀ k, k ≠ j → g k = f k)
    (hv : g j ∉ Submodule.span F (Set.range (fun k : {k : Fin n // k ≠ j} => f k.val))) :
    LinearIndependent F g := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsplit := Finset.add_sum_erase Finset.univ (fun k => c k • g k) (Finset.mem_univ j)
  rw [hc] at hsplit
  have hrest : ∑ k ∈ Finset.univ.erase j, c k • g k
      ∈ Submodule.span F (Set.range (fun k : {k : Fin n // k ≠ j} => f k.val)) := by
    refine Submodule.sum_mem _ (fun k hk => Submodule.smul_mem _ _ ?_)
    have hk' := Finset.ne_of_mem_erase hk
    rw [hg k hk']
    exact Submodule.subset_span ⟨⟨k, hk'⟩, rfl⟩
  have hcj : c j = 0 := by
    by_contra h
    apply hv
    have h1 : c j • g j = - ∑ k ∈ Finset.univ.erase j, c k • g k := eq_neg_of_add_eq_zero_left hsplit
    have h2 : c j • g j ∈ Submodule.span F (Set.range (fun k : {k : Fin n // k ≠ j} => f k.val)) := by
      rw [h1]; exact Submodule.neg_mem _ hrest
    exact (Submodule.smul_mem_iff _ h).mp h2
  have : ∑ k, c k • f k = 0 := by
    rw [← hc]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    by_cases hk : k = j
    · subst hk; simp [hcj]
    · rw [hg k hk]
  exact Fintype.linearIndependent_iff.mp hf c this

theorem inv_step (O : EdgeOrder N) (t : ℕ) (ht : t < (relayTraversal D O).length)
    (s : AlgorithmState D F) (hs : Inv D O t s) (v : Coord (pathKeys D.Q) → F)
    (hv : LegalSelection s ((relayTraversal D O)[t]) v) :
    Inv D O (t + 1) (advance s ((relayTraversal D O)[t]) v) := by
  classical
  set e := (relayTraversal D O)[t] with he
  have hetr := (mem_trav (D := D) O e).mp (List.getElem_mem ht)
  have hcol : (advance s e v).columns = Function.update s.columns e v := rfl
  have hfr : ∀ j, (advance s e v).frontier j = if e ∈ (D.Q j).edges then e else s.frontier j := by
    intro j; unfold advance; dsimp only; try congr
  have hds : ∀ x, Done D O (t + 1) x ↔ Done D O t x ∨ x = e := fun x => done_succ O t ht x
  have hfmem : ∀ j, s.frontier j ∈ (D.Q j).edges := by
    intro j
    obtain ⟨k, hk, h, -⟩ := hs.front j
    rw [h]; exact List.getElem_mem _
  have hfdone : ∀ j, Done D O t (s.frontier j) := by
    intro j
    obtain ⟨k, hk, h, hiff⟩ := hs.front j
    rw [h]; exact (hiff k hk).mpr le_rfl
  have hfne : ∀ j, s.frontier j ≠ e := fun j h => not_done O t ht (by rw [← he, ← h]; exact hfdone j)
  have hfcol : ∀ j, (advance s e v).columns (s.frontier j) = s.columns (s.frontier j) := by
    intro j; rw [hcol, Function.update_of_ne (hfne j)]
  have hinc : ∀ x, (Done D O (t + 1) x ∨ ¬ usedEdge D x) → (¬ ∃ i, N.graph.tail x = N.user i) →
      usedEdge D x → e ∉ incoming N (N.graph.tail x) := by
    intro x hx hxu hused h
    have hhead : N.graph.head e = N.graph.tail x := by simpa [incoming] using h
    have hlt := O.before e x hhead
    have hx' : Done D O (t + 1) x := hx.resolve_right (not_not_intro hused)
    rcases (hds x).mp hx' with h1 | h1
    · rcases h1 with h1 | h1
      · exact hxu h1
      · rw [mem_take_iff O t ht] at h1
        exact lt_asymm hlt h1.2
    · rw [h1] at hlt; exact lt_irrefl _ hlt
  constructor
  · intro j
    obtain ⟨k, hk, hfk, hiff⟩ := hs.front j
    by_cases hj : e ∈ (D.Q j).edges
    · obtain ⟨m, hm, hme, hdone, -⟩ := pred_done O t ht (D.Q j) (used_Q j) (he ▸ hj)
      have h1 : m ≤ k := (hiff m (by omega)).mp hdone
      have h2 : ¬ (m + 1 ≤ k) := by
        intro h
        have := (hiff (m + 1) hm).mpr h
        rw [hme] at this
        exact not_done O t ht this
      have hmk : m = k := by omega
      subst hmk
      refine ⟨m + 1, hm, ?_, ?_⟩
      · rw [hfr, if_pos hj, hme]
      · intro a ha
        rw [hds, hiff a ha]
        constructor
        · rintro (h | h)
          · omega
          · have : (D.Q j).edges[a] = (D.Q j).edges[m + 1] := by rw [h, hme]
            rcases lt_trichotomy a (m + 1) with h3 | h3 | h3
            · omega
            · omega
            · have := Dev.Path.order_mono O (D.Q j) (m + 1) a ha h3
              rw [‹(D.Q j).edges[a] = (D.Q j).edges[m + 1]›] at this
              exact absurd this (lt_irrefl _)
        · intro h
          rcases Nat.lt_or_ge a (m + 1) with h3 | h3
          · exact Or.inl (by omega)
          · have : a = m + 1 := by omega
            subst this
            exact Or.inr hme
    · refine ⟨k, hk, by rw [hfr, if_neg hj, hfk], fun a ha => ?_⟩
      rw [hds, ← hiff a ha]
      constructor
      · rintro (h | h)
        · exact h
        · exact absurd (h ▸ List.getElem_mem ha) hj
      · exact Or.inl
  · by_cases h : ∃ j, e ∈ (D.Q j).edges
    · obtain ⟨j, hj⟩ := h
      refine indep_update _ _ hs.indep j ?_ ?_
      · intro k hk
        have hk' : e ∉ (D.Q k).edges := fun h => hk (Q_edge_unique k j e h hj)
        simp only [hfr, if_neg hk', hfcol]
      · have : (advance s e v).columns ((advance s e v).frontier j) = v := by
          rw [hfr, if_pos hj, hcol, Function.update_self]
        simp only [this]
        exact hv.2.1 j hj
    · push Not at h
      have : (fun j => activeProjection D ((advance s e v).columns ((advance s e v).frontier j)))
          = fun j => activeProjection D (s.columns (s.frontier j)) := by
        funext j
        rw [hfr, if_neg (h j), hfcol]
      rw [this]; exact hs.indep
  · intro i x hx hd
    rw [hcol]
    by_cases hxe : x = e
    · subst hxe
      rw [Function.update_self]
      exact hv.2.2 i hx
    · rw [Function.update_of_ne hxe]
      exact hs.aux i x hx (((hds x).mp hd).resolve_right hxe)
  · intro x hx
    have hxe : x ≠ e := fun h => hx (h ▸ hetr.1)
    rw [hcol, Function.update_of_ne hxe]
    exact hs.unused x hx
  · intro x hxu hx
    by_cases hused : usedEdge D x
    swap
    · have hxe : x ≠ e := fun h => hused (h ▸ hetr.1)
      rw [hcol, Function.update_of_ne hxe, hs.unused x hused]
      exact Submodule.zero_mem _
    have hni := hinc x hx hxu hused
    have hsp : columnSpan (advance s e v).columns (incoming N (N.graph.tail x))
        = columnSpan s.columns (incoming N (N.graph.tail x)) := by
      unfold columnSpan
      congr 2
      funext d
      rw [hcol, Function.update_of_ne]
      intro h
      exact hni (h ▸ d.2)
    rw [hsp, hcol]
    by_cases hxe : x = e
    · subst hxe
      rw [Function.update_self]
      exact hv.1
    · rw [Function.update_of_ne hxe]
      have hx' : Done D O (t + 1) x := hx.resolve_right (not_not_intro hused)
      exact hs.real x hxu (Or.inl (((hds x).mp hx').resolve_right hxe))
  · intro e' i hi c hc
    have hne : e' ≠ e := fun h => hetr.2 ⟨i, h ▸ hi⟩
    rw [hcol, Function.update_of_ne hne]
    exact hs.src e' i hi c hc

theorem inv_prefix (O : EdgeOrder N) (I : Initialization D) (t : ℕ)
    (trace : ℕ → AlgorithmState D F) (h : LegalPrefix O I t trace) : Inv D O t (trace t) := by
  obtain ⟨hlen, h0, hstep⟩ := h
  have : ∀ a, a ≤ t → Inv D O a (trace a) := by
    intro a
    induction a with
    | zero => intro _; rw [h0]; exact inv_init O I
    | succ a ih =>
      intro ha
      have ha' : a < (relayTraversal D O).length := by omega
      obtain ⟨v, hv, htr⟩ := hstep ⟨a, ha'⟩ (by simpa using Nat.lt_of_succ_le ha)
      simp only at htr hv
      rw [htr]
      exact inv_step O a ha' _ (ih (by omega)) v hv
  exact this t le_rfl

theorem extend [Fintype F] (hq : Fintype.card U + 1 < Fintype.card F)
    (O : EdgeOrder N) (I : Initialization D) (t : ℕ) (trace : ℕ → AlgorithmState D F)
    (h : LegalPrefix O I t trace) (ht : t < (relayTraversal D O).length) :
    ∃ trace' : ℕ → AlgorithmState D F,
      LegalPrefix O I (t + 1) trace' ∧ ∀ j, j ≤ t → trace' j = trace j := by
  classical
  obtain ⟨v, hv⟩ := exists_selection hq O t ht _ (inv_prefix O I t trace h)
  set tr' := Function.update trace (t + 1) (advance (trace t) ((relayTraversal D O)[t]) v) with htr'
  have heq : ∀ j, j ≤ t → tr' j = trace j := by
    intro j hj
    rw [htr', Function.update_of_ne (by omega)]
  refine ⟨tr', ⟨by omega, ?_, ?_⟩, heq⟩
  · rw [heq 0 (by omega)]; exact h.2.1
  · intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | hj'
    · obtain ⟨w, hw, he⟩ := h.2.2 j hj'
      refine ⟨w, ?_, ?_⟩
      · rw [heq _ (by omega)]; exact hw
      · rw [heq _ (by omega), heq _ (by omega)]; exact he
    · refine ⟨v, ?_, ?_⟩
      · rw [heq _ (by omega)]
        simp only [List.get_eq_getElem, hj']
        exact hv
      · rw [heq j.val (by omega), htr']
        simp only [List.get_eq_getElem, hj', Function.update_self]

theorem output [Fintype F] {r : ℕ} {D : PathData N (r + 1)} (O : EdgeOrder N)
    (I : Initialization D) (s : AlgorithmState D F)
    (hs : Inv D O (relayTraversal D O).length s) : AlgorithmOutput D s := by
  classical
  have alldone : ∀ x, usedEdge D x → Done D O (relayTraversal D O).length x := by
    intro x hx
    by_cases h : ∃ i, N.graph.tail x = N.user i
    · exact Or.inl h
    · refine Or.inr ?_
      rw [List.take_length]
      exact (mem_trav O x).mpr ⟨hx, h⟩
  have hfront : ∀ j, s.frontier j = (D.Q j).last := by
    intro j
    obtain ⟨k, hk, h, hiff⟩ := hs.front j
    have hlen := Dev.Path.len_pos (D.Q j)
    have h1 : (D.Q j).edges.length - 1 ≤ k :=
      (hiff _ (by omega)).mp (alldone _ (used_Q j _ (List.getElem_mem _)))
    have hk' : k = (D.Q j).edges.length - 1 := by omega
    rw [h, Dev.Path.last_eq]
    simp only [hk']
  have hind : LinearIndependent F (fun j => activeProjection D (s.columns (D.Q j).last)) := by
    have := hs.indep
    simpa only [hfront] using this
  have haux : ∀ i : {i : U // pathCount D.Q i = 0},
      (fun c : Option (Fin (pathKeys D.Q i.val)) =>
        s.columns (D.auxiliary i).last ⟨i.val, c⟩) ≠ 0 :=
    fun i => hs.aux i _ (Dev.Path.last_mem _)
      (alldone _ (used_aux i _ (Dev.Path.last_mem _)))
  have hrank : Module.finrank F (Submodule.span F (Set.range (fun j : Fin (r + 1) =>
      activeProjection D (s.columns (D.Q j).last)))) = r + 1 := by
    rw [finrank_span_eq_card hind, Fintype.card_fin]
  have hreal : ∀ x, (¬ ∃ i, N.graph.tail x = N.user i) →
      s.columns x ∈ columnSpan s.columns (incoming N (N.graph.tail x)) := by
    intro x hx
    refine hs.real x hx ?_
    by_cases h : usedEdge D x
    · exact Or.inl (alldone x h)
    · exact Or.inr h
  have hcoef : ∀ x, ∃ c : E → F, (¬ ∃ i, N.graph.tail x = N.user i) →
      s.columns x = ∑ d ∈ incoming N (N.graph.tail x), c d • s.columns d := by
    intro x
    by_cases hx : ∃ i, N.graph.tail x = N.user i
    · exact ⟨0, fun h => absurd hx h⟩
    · have := hreal x hx
      unfold columnSpan at this
      rw [Submodule.mem_span_range_iff_exists_fun] at this
      obtain ⟨c, hc⟩ := this
      refine ⟨fun d => if h : d ∈ incoming N (N.graph.tail x) then c ⟨d, h⟩ else 0, fun _ => ?_⟩
      rw [← hc, ← Finset.sum_coe_sort (incoming N (N.graph.tail x))]
      refine Finset.sum_congr rfl (fun d _ => ?_)
      simp only [dif_pos d.2, Subtype.coe_eta]
  choose coef hcoef using hcoef
  let C : LocalCode N F (pathKeys D.Q) :=
    { order := O
      userCoeff := fun i e c => s.columns e ⟨i, c⟩
      relayCoeff := fun d e => coef e d }
  have hC : ∀ e, globalColumn C e = s.columns e := by
    refine Dev.Com.col_unique C s.columns ?_ ?_
    · intro e i hi
      funext c
      rw [Dev.Com.col_source C e i hi]
      obtain ⟨u, o⟩ := c
      dsimp only
      by_cases h : u = i
      · subst h
        rw [dif_pos rfl]
      · rw [dif_neg h]
        exact hs.src e i hi ⟨u, o⟩ h
    · intro e he
      exact hcoef e he
  have hGC : globalColumn C = s.columns := funext hC
  have hlast : ∀ p : UserPath N, p.last ∈ incoming N N.server := by
    intro p
    simp [incoming, Dev.Path.head_last]
  refine ⟨hs.unused, haux, hrank, C, hC, ?_, ?_⟩
  · rw [hGC]
    let proj : (Coord (pathKeys D.Q) → F) →ₗ[F] (ActiveCoord D → F) :=
      { toFun := activeProjection D
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hle : Submodule.span F (Set.range (fun j : Fin (r + 1) =>
        activeProjection D (s.columns (D.Q j).last)))
        ≤ (columnSpan s.columns (incoming N N.server)).map proj := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact ⟨s.columns (D.Q j).last, Submodule.subset_span ⟨⟨_, hlast _⟩, rfl⟩, rfl⟩
    have := (Submodule.finrank_mono hle).trans (Submodule.finrank_map_le proj _)
    rw [hrank] at this
    exact this
  · intro i
    rw [hGC]
    have key : ∃ e ∈ incoming N N.server,
        (fun c : Option (Fin (pathKeys D.Q i)) => s.columns e ⟨i, c⟩) ≠ 0 := by
      by_cases hi : pathCount D.Q i = 0
      · exact ⟨_, hlast _, haux ⟨i, hi⟩⟩
      · by_contra hc
        push Not at hc
        have hact : active D i := Nat.pos_of_ne_zero hi
        have hcard : Fintype.card (Fin (r + 1)) = Module.finrank F (ActiveCoord D → F) := by
          rw [Module.finrank_pi, ← Fintype.card_of_bijective (lab_bij I)]
        have htop := hind.span_eq_top_of_card_eq_finrank hcard
        let c0 : ActiveCoord D := ⟨⟨i, none⟩, hact⟩
        have hle : Submodule.span F (Set.range (fun j : Fin (r + 1) =>
            activeProjection D (s.columns (D.Q j).last)))
            ≤ LinearMap.ker (LinearMap.proj (R := F) (φ := fun _ : ActiveCoord D => F) c0) := by
          rw [Submodule.span_le]
          rintro _ ⟨j, rfl⟩
          have := congrFun (hc _ (hlast (D.Q j))) none
          exact this
        rw [htop] at hle
        have := hle (Submodule.mem_top (x := Pi.single c0 1))
        simp at this
    obtain ⟨e, he, hne⟩ := key
    unfold userRank
    rw [Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero, Submodule.span_eq_bot]
    intro h
    exact hne (h _ ⟨⟨e, he⟩, rfl⟩)

end Dev.Alg

theorem chk_algorithm_1 {V E U F : Type} [Fintype V] [Fintype E] [Fintype U]
    [Field F] [Fintype F] (N : Network V E U) (r : ℕ)
    (D : PathData N (r + 1)) (hq : Fintype.card U + 1 < Fintype.card F) :
    (∃ (O : EdgeOrder N) (I : Initialization D) (trace : ℕ → AlgorithmState D F),
      LegalPrefix O I (relayTraversal D O).length trace) ∧
    (∀ (O : EdgeOrder N) (I : Initialization D) (t : ℕ)
      (trace : ℕ → AlgorithmState D F), LegalPrefix O I t trace →
      t < (relayTraversal D O).length →
      ∃ trace' : ℕ → AlgorithmState D F,
        LegalPrefix O I (t + 1) trace' ∧ ∀ j, j ≤ t → trace' j = trace j) ∧
    (∀ (O : EdgeOrder N) (I : Initialization D) (trace : ℕ → AlgorithmState D F),
      LegalPrefix O I (relayTraversal D O).length trace →
      AlgorithmOutput D (trace (relayTraversal D O).length)) := by
  refine ⟨?_, fun O I t trace h ht => Dev.Alg.extend hq O I t trace h ht,
    fun O I trace h => Dev.Alg.output O I _ (Dev.Alg.inv_prefix O I _ _ h)⟩
  obtain ⟨O⟩ := Dev.Path.exists_order N
  obtain ⟨I⟩ := Dev.Alg.exists_init D
  have : ∀ t, t ≤ (relayTraversal D O).length →
      ∃ trace : ℕ → AlgorithmState D F, LegalPrefix O I t trace := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨fun _ => initialState I, Nat.zero_le _, rfl, fun j hj => by omega⟩
    | succ t ih =>
      intro ht
      obtain ⟨tr, h⟩ := ih (by omega)
      obtain ⟨tr', h', -⟩ := Dev.Alg.extend hq O I t tr h (by omega)
      exact ⟨tr', h'⟩
  obtain ⟨tr, h⟩ := this _ le_rfl
  exact ⟨O, I, tr, h⟩

end NetworkSumSecure.Solvability
end

theorem solution : type_of% @NetworkSumSecure.Solvability.chk_algorithm_1 := @NetworkSumSecure.Solvability.chk_algorithm_1
