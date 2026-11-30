-- Prove2me | solution 1 for PaceSSSP517.Certified.local_exact
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:34:55.129064+00:00
-- url     : https://prove2.me/submissions/3689f257-936f-4c6b-be95-0fd79c124ffd

import Definitions.hex_72.hex_80.Def_PaceSSSP517_Certified_Resources
set_option autoImplicit false
open scoped ENNReal NNReal
open Classical
namespace PaceSSSP517.Certified
section LE
variable {n : ℕ} (G : WeightedGraph n)
theorem le_pathCost_nil : pathCost G [] = 0 := by simp [pathCost]
theorem le_pathCost_single (a : Fin n) : pathCost G [a] = 0 := by simp [pathCost]
theorem le_pathCost_cc (a b : Fin n) (l : List (Fin n)) :
    pathCost G (a :: b :: l) = G.weight (edge a b) + pathCost G (b :: l) := by
  simp [pathCost]
theorem le_pathCost_split (x : Fin n) (m : List (Fin n)) :
    ∀ l : List (Fin n), pathCost G (l ++ x :: m) = pathCost G (l ++ [x]) + pathCost G (x :: m)
  | [] => by simp [le_pathCost_single]
  | [a] => by simp [le_pathCost_cc, le_pathCost_single]
  | a :: b :: l => by
    have ih := le_pathCost_split x m (b :: l)
    simp only [List.cons_append] at ih ⊢
    rw [le_pathCost_cc, le_pathCost_cc, ih]; ring
theorem le_edge_comm (u v : Fin n) : edge u v = edge v u := by
  unfold edge
  by_cases h1 : u ≤ v <;> by_cases h2 : v ≤ u
  · have : u = v := le_antisymm h1 h2
    subst this; simp
  · simp [h1, h2]
  · simp [h1, h2]
  · exact absurd (le_of_lt (lt_of_not_ge h1)) h2
theorem le_adj_comm (K : Finset (Edge n)) (u v : Fin n) : Adj K u v ↔ Adj K v u := by
  unfold Adj; rw [le_edge_comm]
theorem le_pathCost_snoc (l : List (Fin n)) (y x : Fin n) :
    pathCost G (l ++ [y, x]) = pathCost G (l ++ [y]) + G.weight (edge y x) := by
  rw [le_pathCost_split G y [x] l, le_pathCost_cc, le_pathCost_single]; ring
theorem le_pathCost_reverse : ∀ l : List (Fin n), pathCost G l.reverse = pathCost G l
  | [] => rfl
  | [a] => rfl
  | a :: b :: l => by
    have ih := le_pathCost_reverse (b :: l)
    rw [List.reverse_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      le_pathCost_split, ← List.reverse_cons, ih, le_pathCost_cc, le_pathCost_cc,
      le_pathCost_single, le_edge_comm]; ring
theorem le_pathCost_nonneg (K : Finset (Edge n)) (hK : K ⊆ G.edges) :
    ∀ l : List (Fin n), l.IsChain (Adj K) → 0 ≤ pathCost G l
  | [] => fun _ => by simp [le_pathCost_nil]
  | [a] => fun _ => by simp [le_pathCost_single]
  | a :: b :: l => fun h => by
    rw [List.isChain_cons_cons] at h
    rw [le_pathCost_cc]
    have h1 := G.positive _ (hK h.1)
    have h2 := le_pathCost_nonneg K hK (b :: l) h.2
    linarith
variable {G}
theorem le_walk_reverse {K : Finset (Edge n)} {u v : Fin n} {p : List (Fin n)}
    (h : IsWalk K u v p) : IsWalk K v u p.reverse := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simpa [List.head?_reverse] using h2, by simpa [List.getLast?_reverse] using h1, ?_⟩
  rw [List.isChain_reverse]
  exact h3.imp (fun a b hab => (le_adj_comm K a b).1 hab)
theorem le_walk_append {K : Finset (Edge n)} {u v w : Fin n} {p q : List (Fin n)}
    (hp : IsWalk K u v p) (hq : IsWalk K v w q) :
    IsWalk K u w (p ++ q.tail) ∧ pathCost G (p ++ q.tail) = pathCost G p + pathCost G q := by
  obtain ⟨hp1, hp2, hp3⟩ := hp
  obtain ⟨hq1, hq2, hq3⟩ := hq
  obtain ⟨q', rfl⟩ : ∃ q', q = v :: q' := by
    cases q with
    | nil => simp at hq1
    | cons a q' => simp at hq1; exact ⟨q', by rw [hq1]⟩
  have hpne : p ≠ [] := by rintro rfl; simp at hp1
  have hpd : p = p.dropLast ++ [v] := by
    have := List.dropLast_append_getLast hpne
    rw [List.getLast?_eq_some_getLast hpne] at hp2
    simp only [Option.some.injEq] at hp2
    rw [hp2] at this; exact this.symm
  simp only [List.tail_cons]
  have key : p ++ q' = p.dropLast ++ v :: q' := by
    conv_lhs => rw [hpd]
    simp
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [List.head?_append, hp1]; rfl
  · cases q' with
    | nil => simp at hq2; subst hq2; simpa using hp2
    | cons c q'' =>
      rw [List.getLast?_append]
      simp only [List.getLast?_cons_cons] at hq2 ⊢
      rw [hq2]; simp
  · rw [key, List.isChain_split]
    exact ⟨by rw [← hpd]; exact hp3, hq3⟩
  · rw [key, le_pathCost_split, ← hpd]
theorem le_walk_snoc {K : Finset (Edge n)} {u y x : Fin n} {p : List (Fin n)}
    (hp : IsWalk K u y p) (hyx : Adj K y x) :
    IsWalk K u x (p ++ [x]) ∧ pathCost G (p ++ [x]) = pathCost G p + G.weight (edge y x) := by
  have hq : IsWalk K y x [y, x] := ⟨rfl, rfl, by simp [hyx]⟩
  have := le_walk_append (G := G) hp hq
  simpa [le_pathCost_cc, le_pathCost_single] using this
theorem le_walk_decomp {K : Finset (Edge n)} {u v : Fin n} {p : List (Fin n)}
    (h : IsWalk K u v p) (huv : u ≠ v) :
    ∃ p' y, p = p' ++ [v] ∧ IsWalk K u y p' ∧ Adj K y v := by
  obtain ⟨h1, h2, h3⟩ := h
  have hpne : p ≠ [] := by rintro rfl; simp at h1
  have hpd : p = p.dropLast ++ [v] := by
    have := List.dropLast_append_getLast hpne
    rw [List.getLast?_eq_some_getLast hpne] at h2
    simp only [Option.some.injEq] at h2
    rw [h2] at this; exact this.symm
  have hdne : p.dropLast ≠ [] := by
    intro hd; rw [hd] at hpd; rw [hpd] at h1; simp at h1; exact huv h1.symm
  refine ⟨p.dropLast, p.dropLast.getLast hdne, hpd, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [hpd, List.head?_append] at h1
    rw [List.head?_eq_some_head hdne] at h1 ⊢; simpa using h1
  · exact List.getLast?_eq_some_getLast hdne
  · rw [hpd] at h3; exact h3.left_of_append
  · rw [hpd] at h3
    have := h3.rel_getLast_head_of_append hdne (by simp)
    simpa using this
theorem le_not_nodup_decomp {α : Type*} : ∀ l : List α, ¬ l.Nodup →
    ∃ a l₁ l₂ l₃, l = l₁ ++ a :: (l₂ ++ a :: l₃)
  | [] => fun h => absurd List.nodup_nil h
  | x :: t => fun h => by
    rw [List.nodup_cons] at h
    by_cases hx : x ∈ t
    · obtain ⟨s, r, rfl⟩ := List.append_of_mem hx
      exact ⟨x, [], s, r, by simp⟩
    · have : ¬ t.Nodup := fun ht => h ⟨hx, ht⟩
      obtain ⟨a, l₁, l₂, l₃, rfl⟩ := le_not_nodup_decomp t this
      exact ⟨a, x :: l₁, l₂, l₃, by simp⟩
theorem le_shorten (K : Finset (Edge n)) (hK : K ⊆ G.edges) (u v : Fin n) :
    ∀ (m : ℕ) (p : List (Fin n)), p.length ≤ m → IsWalk K u v p →
      ∃ q, IsWalk K u v q ∧ q.length ≤ n ∧ pathCost G q ≤ pathCost G p
  | 0, p, hl, hp => ⟨p, hp, by omega, le_refl _⟩
  | m + 1, p, hl, hp => by
    by_cases hpn : p.length ≤ n
    · exact ⟨p, hp, hpn, le_refl _⟩
    have hnd : ¬ p.Nodup := by
      intro hnd; have := hnd.length_le_card; simp at this; omega
    obtain ⟨a, l₁, l₂, l₃, rfl⟩ := le_not_nodup_decomp p hnd
    obtain ⟨h1, h2, h3⟩ := hp
    have hw : IsWalk K u v (l₁ ++ a :: l₃) := by
      refine ⟨?_, ?_, ?_⟩
      · cases l₁ with
        | nil => simpa using h1
        | cons b l => simpa using h1
      · rw [List.getLast?_append] at h2 ⊢
        rw [List.getLast?_cons] at h2 ⊢
        rw [List.getLast?_append] at h2
        rw [List.getLast?_cons] at h2
        simp at h2 ⊢
        exact h2
      · rw [List.isChain_split] at h3 ⊢
        refine ⟨h3.1, ?_⟩
        have := h3.2
        rw [← List.cons_append, List.isChain_split] at this
        exact this.2
    have hlen : (l₁ ++ a :: l₃).length ≤ m := by simp at hl ⊢; omega
    obtain ⟨q, hq, hql, hqc⟩ := le_shorten K hK u v m _ hlen hw
    refine ⟨q, hq, hql, le_trans hqc ?_⟩
    have e1 := le_pathCost_split G a l₃ l₁
    have e2 := le_pathCost_split G a (l₂ ++ a :: l₃) l₁
    have e3 : pathCost G (a :: (l₂ ++ a :: l₃)) = pathCost G (a :: l₂ ++ [a]) + pathCost G (a :: l₃) := by
      rw [← List.cons_append, le_pathCost_split]
    have hc : (a :: l₂ ++ [a]).IsChain (Adj K) := by
      rw [List.isChain_split] at h3
      have := h3.2
      rw [← List.cons_append, List.isChain_split] at this
      exact this.1
    have := le_pathCost_nonneg G K hK _ hc
    rw [e1, e2, e3]; linarith
theorem le_edist_le {K : Finset (Edge n)} {u v : Fin n} {p : List (Fin n)} (h : IsWalk K u v p) :
    edistance G K u v ≤ ENNReal.ofReal (pathCost G p) := by
  unfold edistance; exact iInf₂_le p h
theorem le_edist_mono {K₁ K₂ : Finset (Edge n)} (h : K₁ ⊆ K₂) (u v : Fin n) :
    edistance G K₂ u v ≤ edistance G K₁ u v := by
  unfold edistance
  refine le_iInf₂ fun p hp => iInf₂_le p ⟨hp.1, hp.2.1, hp.2.2.imp fun a b hab => h hab⟩
theorem le_min_walk {K : Finset (Edge n)} (hK : K ⊆ G.edges) (u v : Fin n)
    (hc : ∃ p, IsWalk K u v p) :
    ∃ p, IsWalk K u v p ∧ p.length ≤ n ∧ edistance G K u v = ENNReal.ofReal (pathCost G p) ∧
      0 ≤ pathCost G p := by
  let S : Set (List (Fin n)) := {p | p.length ≤ n ∧ IsWalk K u v p}
  have hfin : S.Finite := (List.finite_length_le (Fin n) n).subset (fun p hp => hp.1)
  obtain ⟨p, hp⟩ := hc
  obtain ⟨q, hq, hql, -⟩ := le_shorten K hK u v p.length p le_rfl hp
  obtain ⟨p₀, hp₀, hmin⟩ := Set.exists_min_image S (pathCost G) hfin ⟨q, hql, hq⟩
  refine ⟨p₀, hp₀.2, hp₀.1, le_antisymm (le_edist_le hp₀.2) ?_,
    le_pathCost_nonneg G K hK p₀ hp₀.2.2.2⟩
  unfold edistance
  refine le_iInf₂ fun r hr => ?_
  obtain ⟨r', hr', hr'l, hr'c⟩ := le_shorten K hK u v r.length r le_rfl hr
  exact ENNReal.ofReal_le_ofReal (le_trans (hmin r' ⟨hr'l, hr'⟩) hr'c)
theorem le_edge_self_of_mem {K : Finset (Edge n)} (hK : K ⊆ G.edges) {e : Edge n} (he : e ∈ K) :
    edge e.1 e.2 = e ∧ edge e.2 e.1 = e := by
  have h := G.ordered e (hK he)
  unfold edge
  constructor
  · rw [if_pos (le_of_lt h)]
  · rw [if_neg (not_le.2 h)]
theorem le_ne_of_adj {K : Finset (Edge n)} (hK : K ⊆ G.edges) {y v : Fin n} (h : Adj K y v) :
    y ≠ v := by
  rintro rfl
  have := G.ordered _ (hK h)
  unfold edge at this; simp at this
theorem le_edge_eq {a b c d : Fin n} (h : edge a b = edge c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  unfold edge at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> tauto
theorem le_relax_val {K : Finset (Edge n)} (hK : K ⊆ G.edges) (d : Fin n → ℝ≥0∞) {y v : Fin n}
    (h : Adj K y v) :
    (if (edge y v).1 = v then d (edge y v).2 + ENNReal.ofReal (G.weight (edge y v))
      else if (edge y v).2 = v then d (edge y v).1 + ENNReal.ofReal (G.weight (edge y v)) else ⊤) =
      d y + ENNReal.ofReal (G.weight (edge y v)) := by
  have hne := le_ne_of_adj hK h
  by_cases hyv : y ≤ v
  · have : edge y v = (y, v) := by unfold edge; rw [if_pos hyv]
    rw [this]; simp [hne]
  · have : edge y v = (v, y) := by unfold edge; rw [if_neg hyv]
    rw [this]; simp
theorem le_bellman_succ_le (K : Finset (Edge n)) (s₀ : Fin n) (j : ℕ) (v : Fin n) :
    bellman G K s₀ (j + 1) v ≤ bellman G K s₀ j v := by
  show relax G K (bellman G K s₀ j) v ≤ _
  unfold relax; exact min_le_left _ _
theorem le_bellman_le_zero (K : Finset (Edge n)) (s₀ : Fin n) :
    ∀ j v, bellman G K s₀ j v ≤ bellman G K s₀ 0 v
  | 0, v => le_rfl
  | j + 1, v => le_trans (le_bellman_succ_le K s₀ j v) (le_bellman_le_zero K s₀ j v)
section Conn
variable {K : Finset (Edge n)} (hK : K ⊆ G.edges) (hc : Connected K)
include hK hc
theorem le_step (s₀ : Fin n) {y x : Fin n} (h : Adj K y x) :
    edistance G K s₀ x ≤ edistance G K s₀ y + ENNReal.ofReal (G.weight (edge y x)) := by
  obtain ⟨p, hp, -, he, hnn⟩ := le_min_walk hK s₀ y (hc s₀ y)
  have hw := le_walk_snoc (G := G) hp h
  rw [he, ← ENNReal.ofReal_add hnn (le_of_lt (G.positive _ (hK h))), ← hw.2]
  exact le_edist_le hw.1
theorem le_bellman_lower (s₀ : Fin n) : ∀ j v, edistance G K s₀ v ≤ bellman G K s₀ j v
  | 0, v => by
    simp only [bellman]
    split_ifs with h
    · subst h
      have := le_edist_le (G := G) (K := K) (p := [v]) ⟨rfl, rfl, List.isChain_singleton _⟩
      simpa [le_pathCost_single] using this
    · exact le_top
  | j + 1, v => by
    show _ ≤ relax G K (bellman G K s₀ j) v
    unfold relax
    refine le_min (le_bellman_lower s₀ j v) (Finset.le_inf fun e he => ?_)
    have hee := le_edge_self_of_mem hK he
    split_ifs with h1 h2
    · subst h1
      have hadj : Adj K e.2 e.1 := by unfold Adj; rw [hee.2]; exact he
      have := le_step hK hc s₀ hadj
      rw [hee.2] at this
      exact le_trans this (add_le_add_left (le_bellman_lower s₀ j e.2) _)
    · subst h2
      have hadj : Adj K e.1 e.2 := by unfold Adj; rw [hee.1]; exact he
      have := le_step hK hc s₀ hadj
      rw [hee.1] at this
      exact le_trans this (add_le_add_left (le_bellman_lower s₀ j e.1) _)
    · exact le_top
theorem le_bellman_upper (s₀ : Fin n) : ∀ j v p, IsWalk K s₀ v p → p.length ≤ j + 1 →
    bellman G K s₀ j v ≤ ENNReal.ofReal (pathCost G p)
  | 0, v, p, hp, hl => by
    obtain ⟨h1, h2, -⟩ := hp
    cases p with
    | nil => simp at h1
    | cons a t =>
      have ht : t = [] := by
        cases t with
        | nil => rfl
        | cons b t' => simp at hl
      subst ht
      simp at h1 h2
      subst h1; subst h2
      simp [bellman]
  | j + 1, v, p, hp, hl => by
    by_cases hl' : p.length ≤ j + 1
    · exact le_trans (le_bellman_succ_le K s₀ j v) (le_bellman_upper s₀ j v p hp hl')
    by_cases hv : s₀ = v
    · subst hv
      refine le_trans (le_bellman_le_zero K s₀ (j + 1) s₀) ?_
      simp [bellman]
    obtain ⟨p', y, rfl, hp', hadj⟩ := le_walk_decomp hp hv
    have hl2 : p'.length ≤ j + 1 := by simp at hl; omega
    have ih := le_bellman_upper s₀ j y p' hp' hl2
    have hw := le_walk_snoc (G := G) hp' hadj
    rw [hw.2, ENNReal.ofReal_add (le_pathCost_nonneg G K hK p' hp'.2.2)
      (le_of_lt (G.positive _ (hK hadj)))]
    show relax G K (bellman G K s₀ j) v ≤ _
    unfold relax
    refine le_trans (min_le_right _ _) (le_trans (Finset.inf_le hadj) ?_)
    rw [le_relax_val hK _ hadj]
    exact add_le_add_left ih _
theorem le_bellman_eq (s₀ : Fin n) (v : Fin n) :
    bellman G K s₀ (n - 1) v = edistance G K s₀ v := by
  obtain ⟨p, hp, hpl, he, -⟩ := le_min_walk hK s₀ v (hc s₀ v)
  have hn : 0 < n := s₀.pos
  refine le_antisymm ?_ (le_bellman_lower hK hc s₀ (n - 1) v)
  rw [he]; exact le_bellman_upper hK hc s₀ (n - 1) v p hp (by omega)
theorem le_edist_ne_top (u v : Fin n) : edistance G K u v ≠ ⊤ := by
  obtain ⟨p, -, -, he, -⟩ := le_min_walk hK u v (hc u v)
  rw [he]; exact ENNReal.ofReal_ne_top
theorem le_parent_spec (s₀ v : Fin n) (hv : v ≠ s₀) :
    edge (parent G K s₀ v) v ∈ K ∧
      distance G K s₀ (parent G K s₀ v) + G.weight (edge (parent G K s₀ v) v) =
        distance G K s₀ v := by
  have hb : ∀ x, bellman G K s₀ (n - 1) x = edistance G K s₀ x := le_bellman_eq hK hc s₀
  have key : edge (parent G K s₀ v) v ∈ K ∧
      bellman G K s₀ (n - 1) (parent G K s₀ v) +
        ENNReal.ofReal (G.weight (edge (parent G K s₀ v) v)) = bellman G K s₀ (n - 1) v := by
    unfold parent
    dsimp only
    split_ifs with h
    · have := Finset.min'_mem _ h
      rw [Finset.mem_filter] at this
      exact this.2
    · exfalso; apply h
      obtain ⟨p, hp, -, he, hnn⟩ := le_min_walk hK s₀ v (hc s₀ v)
      obtain ⟨p', y, rfl, hp', hadj⟩ := le_walk_decomp hp (Ne.symm hv)
      refine ⟨y, ?_⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, hadj, ?_⟩
      rw [hb, hb]
      have hw := le_walk_snoc (G := G) hp' hadj
      have hwpos := le_of_lt (G.positive _ (hK hadj))
      have hnn' := le_pathCost_nonneg G K hK p' hp'.2.2
      rw [hw.2, ENNReal.ofReal_add hnn' hwpos] at he
      refine le_antisymm ?_ (le_step hK hc s₀ hadj)
      rw [he]
      exact add_le_add_left (le_edist_le hp') _
  refine ⟨key.1, ?_⟩
  have h2 := key.2
  rw [hb, hb] at h2
  unfold distance
  rw [← h2, ENNReal.toReal_add (le_edist_ne_top hK hc _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (le_of_lt (G.positive _ (hK key.1)))]
theorem le_dist_self (s₀ : Fin n) : distance G K s₀ s₀ = 0 := by
  unfold distance
  have := le_edist_le (G := G) (K := K) (p := [s₀]) (u := s₀) (v := s₀)
    ⟨rfl, rfl, List.isChain_singleton _⟩
  rw [le_pathCost_single, ENNReal.ofReal_zero, nonpos_iff_eq_zero] at this
  rw [this]; rfl
theorem le_tree_walk (s₀ : Fin n) :
    ∀ m x, (Finset.univ.filter (fun y => distance G K s₀ y < distance G K s₀ x)).card = m →
      ∃ p, IsWalk (shortestTree G K s₀) s₀ x p ∧ pathCost G p = distance G K s₀ x := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro x hm
    by_cases hx : x = s₀
    · subst hx
      exact ⟨[x], ⟨rfl, rfl, List.isChain_singleton _⟩, by rw [le_pathCost_single, le_dist_self hK hc]⟩
    obtain ⟨hpk, hpd⟩ := le_parent_spec hK hc s₀ x hx
    set u := parent G K s₀ x
    have hw : 0 < G.weight (edge u x) := G.positive _ (hK hpk)
    have hlt : distance G K s₀ u < distance G K s₀ x := by linarith
    have hcard : (Finset.univ.filter (fun y => distance G K s₀ y < distance G K s₀ u)).card < m := by
      rw [← hm]
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨u, by simp [hlt], by simp⟩
      · intro y hy; simp at hy ⊢; linarith
    obtain ⟨p, hp, hpc⟩ := ih _ hcard u rfl
    have hadj : Adj (shortestTree G K s₀) u x := by
      unfold Adj shortestTree
      exact Finset.mem_image_of_mem _ (by simp [hx])
    have hw2 := le_walk_snoc (G := G) hp hadj
    exact ⟨_, hw2.1, by rw [hw2.2, hpc, hpd]⟩
theorem le_shortest_tree (s₀ : Fin n) : IsShortestTree G K s₀ (shortestTree G K s₀) := by
  have hsub : shortestTree G K s₀ ⊆ K := by
    intro e he
    unfold shortestTree at he
    rw [Finset.mem_image] at he
    obtain ⟨v, hv, rfl⟩ := he
    exact (le_parent_spec hK hc s₀ v (Finset.ne_of_mem_erase hv)).1
  have hwalk : ∀ x, ∃ p, IsWalk (shortestTree G K s₀) s₀ x p ∧ pathCost G p = distance G K s₀ x :=
    fun x => le_tree_walk hK hc s₀ _ x rfl
  refine ⟨hsub, ?_, ?_, ?_⟩
  · intro u v
    obtain ⟨p, hp, -⟩ := hwalk u
    obtain ⟨q, hq, -⟩ := hwalk v
    exact ⟨_, (le_walk_append (G := G) (le_walk_reverse hp) hq).1⟩
  · have hn : 0 < n := s₀.pos
    unfold shortestTree
    rw [Finset.card_image_of_injOn, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
    · omega
    · intro v hv v' hv' heq
      have hv0 := Finset.ne_of_mem_erase (Finset.mem_coe.1 hv)
      have hv0' := Finset.ne_of_mem_erase (Finset.mem_coe.1 hv')
      have h1 := le_parent_spec hK hc s₀ v hv0
      have h2 := le_parent_spec hK hc s₀ v' hv0'
      have hw1 := G.positive _ (hK h1.1)
      have hw2 := G.positive _ (hK h2.1)
      rcases le_edge_eq heq with ⟨-, h⟩ | ⟨ha, hb⟩
      · exact h
      · exfalso
        rw [ha] at h1; rw [← hb] at h2
        have := G.positive _ (hK h1.1); have := G.positive _ (hK h2.1)
        linarith [h1.2, h2.2]
  · intro x
    refine le_antisymm ?_ (le_edist_mono hsub s₀ x)
    obtain ⟨p, hp, hpc⟩ := hwalk x
    refine le_trans (le_edist_le hp) ?_
    rw [hpc]; unfold distance
    rw [ENNReal.ofReal_toReal (le_edist_ne_top hK hc _ _)]
end Conn
end LE
end PaceSSSP517.Certified
open PaceSSSP517.Certified in
theorem solution {n : ℕ} (G : WeightedGraph n) (K : Finset (Edge n)) (s₀ : Fin n)
    (hK : K ⊆ G.edges) (hc : Connected K) :
    (∀ u v, edistance G K u v ≠ ⊤ ∧ edistance G K u v = edistance G K v u ∧
      ∃ p, IsWalk K u v p ∧ pathCost G p = distance G K u v) ∧
    (∀ x, localProfile G K s₀ x = distance G K s₀ x) ∧
    localProfile G K s₀ s₀ = 0 ∧
    (∀ u v, localProfile G K s₀ v ≤ localProfile G K s₀ u + distance G K u v) ∧
    IsShortestTree G K s₀ (shortestTree G K s₀) := by
  have hlp : ∀ x, localProfile G K s₀ x = distance G K s₀ x := fun x => by
    unfold localProfile distance; rw [le_bellman_eq hK hc s₀ x]
  refine ⟨fun u v => ⟨le_edist_ne_top hK hc u v, ?_, ?_⟩, hlp, ?_, ?_, le_shortest_tree hK hc s₀⟩
  · obtain ⟨p, hp, -, he, -⟩ := le_min_walk hK v u (hc v u)
    obtain ⟨q, hq, -, he', -⟩ := le_min_walk hK u v (hc u v)
    apply le_antisymm
    · rw [he, ← le_pathCost_reverse G p]; exact le_edist_le (le_walk_reverse hp)
    · rw [he', ← le_pathCost_reverse G q]; exact le_edist_le (le_walk_reverse hq)
  · obtain ⟨p, hp, -, he, hnn⟩ := le_min_walk hK u v (hc u v)
    refine ⟨p, hp, ?_⟩
    unfold distance; rw [he, ENNReal.toReal_ofReal hnn]
  · rw [hlp]; exact le_dist_self hK hc s₀
  · intro u v
    rw [hlp, hlp]
    obtain ⟨p, hp, -, he, hnn⟩ := le_min_walk hK s₀ u (hc s₀ u)
    obtain ⟨q, hq, -, he', hnn'⟩ := le_min_walk hK u v (hc u v)
    have hw := le_walk_append (G := G) hp hq
    have h1 : distance G K s₀ u = pathCost G p := by unfold distance; rw [he, ENNReal.toReal_ofReal hnn]
    have h2 : distance G K u v = pathCost G q := by unfold distance; rw [he', ENNReal.toReal_ofReal hnn']
    rw [h1, h2, ← hw.2]
    exact ENNReal.toReal_le_of_le_ofReal (by rw [hw.2]; linarith) (le_edist_le hw.1)
