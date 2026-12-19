-- Prove2me | solution 1 for Romero2026Rel.thm_theta
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-19T13:41:33.012211+00:00
-- url     : https://prove2.me/submissions/cf3ffc92-0e96-40f4-bc05-b342f568a5e1

import Definitions.hex_54.hex_13.Def_Romero2026Rel_Defs
import Mathlib

open Finset Romero2026Rel
open scoped Classical

private lemma deg_eq_degree {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    deg G v = G.degree v := by
  unfold deg
  rw [Set.ncard_eq_toFinset_card', ← SimpleGraph.card_neighborFinset_eq_degree]
  rfl

private lemma edgeSet_ncard_eq {n : ℕ} (G : SimpleGraph (Fin n)) :
    G.edgeSet.ncard = G.edgeFinset.card := by
  rw [Set.ncard_eq_toFinset_card']
  rfl

private lemma sym2_mem_and_ne {n : ℕ} {v u w v' u' w' : Fin n}
    (hu : v ≠ u) (_hw : v ≠ w) (huw : u ≠ w)
    (hu' : v' ≠ u') (hw' : v' ≠ w') (huw' : u' ≠ w')
    (heq : ({s(v, u), s(v, w)} : Finset (Sym2 (Fin n))) = {s(v', u'), s(v', w')}) :
    v = v' ∧ ({u, w} : Finset (Fin n)) = {u', w'} := by
  have hv1 : s(v, u) ∈ ({s(v', u'), s(v', w')} : Finset (Sym2 (Fin n))) := by
    rw [← heq]; simp
  have hv2 : s(v, w) ∈ ({s(v', u'), s(v', w')} : Finset (Sym2 (Fin n))) := by
    rw [← heq]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hv1 hv2
  rcases hv1 with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
  rcases hv2 with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
  try (exfalso; first | exact hu h1 | exact hu h1.symm
                      | exact hu' h1 | exact hu' h1.symm | exact hw' h1 | exact hw' h1.symm
                      | exact hu h2 | exact hu h2.symm
                      | exact hu' h2 | exact hu' h2.symm | exact hw' h2 | exact hw' h2.symm
                      | exact huw h2 | exact huw h2.symm | exact huw' h2 | exact huw' h2.symm
                      | exact huw h1 | exact huw h1.symm | exact huw' h1 | exact huw' h1.symm
                      | exact huw (h1.symm.trans h2) | exact huw' (h1.symm.trans h2)
                      | exact hu (h1.trans h2.symm))
  · exact ⟨rfl, by subst h2; rfl⟩
  · exact ⟨rfl, by subst h2; exact Finset.pair_comm _ _⟩

private lemma numShocks2_eq_sum_choose_local {n : ℕ} (G : SimpleGraph (Fin n)) :
    numShocks2 G = ∑ v : Fin n, (deg G v).choose 2 := by
  unfold numShocks2
  have hcard : ∀ v : Fin n, (deg G v).choose 2 = ((G.neighborFinset v).powersetCard 2).card := by
    intro v
    rw [Finset.card_powersetCard, SimpleGraph.card_neighborFinset_eq_degree, deg_eq_degree]
  simp_rw [hcard]
  rw [← Finset.card_sigma]
  symm
  refine Finset.card_bij (fun (p : Σ _ : Fin n, Finset (Fin n)) _ =>
      p.snd.image (fun w => s(p.fst, w))) ?_ ?_ ?_
  · rintro ⟨v, s⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_powersetCard] at hp
    rcases Finset.card_eq_two.mp hp.2 with ⟨u, w, huw, rfl⟩
    have hu : G.Adj v u := (SimpleGraph.mem_neighborFinset G v u).mp (hp.1 (by simp))
    have hw : G.Adj v w := (SimpleGraph.mem_neighborFinset G v w).mp (hp.1 (by simp))
    simp only [shocks2, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨s(v, u), s(v, w), hu, hw, ?_, ⟨v, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩, ?_⟩
    · intro h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact huw h2
      · exact hw.ne h1
    · simp [Finset.image_insert, Finset.image_singleton]
  · rintro ⟨v1, s1⟩ hp1 ⟨v2, s2⟩ hp2 heq
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_powersetCard] at hp1 hp2
    rcases Finset.card_eq_two.mp hp1.2 with ⟨u1, w1, huw1, rfl⟩
    rcases Finset.card_eq_two.mp hp2.2 with ⟨u2, w2, huw2, rfl⟩
    have hu1 : v1 ≠ u1 := ((SimpleGraph.mem_neighborFinset G v1 u1).mp (hp1.1 (by simp))).ne
    have hw1 : v1 ≠ w1 := ((SimpleGraph.mem_neighborFinset G v1 w1).mp (hp1.1 (by simp))).ne
    have hu2 : v2 ≠ u2 := ((SimpleGraph.mem_neighborFinset G v2 u2).mp (hp2.1 (by simp))).ne
    have hw2 : v2 ≠ w2 := ((SimpleGraph.mem_neighborFinset G v2 w2).mp (hp2.1 (by simp))).ne
    have heq' : ({s(v1, u1), s(v1, w1)} : Finset (Sym2 (Fin n))) = {s(v2, u2), s(v2, w2)} := by
      simpa [Finset.image_insert, Finset.image_singleton] using heq
    rcases sym2_mem_and_ne hu1 hw1 huw1 hu2 hw2 huw2 heq' with ⟨rfl, hs⟩
    simp [hs]
  · intro S hS
    simp only [shocks2, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    rcases hS with ⟨e, f, he, hf, hef, ⟨v, hve, hvf⟩, rfl⟩
    obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.mp hve
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hvf
    have hu : G.Adj v u := he
    have hw : G.Adj v w := hf
    have huw : u ≠ w := fun h => hef (by rw [h])
    refine ⟨⟨v, {u, w}⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_powersetCard]
      refine ⟨?_, Finset.card_pair huw⟩
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> rw [SimpleGraph.mem_neighborFinset] <;> assumption
    · simp [Finset.image_insert, Finset.image_singleton]

private lemma two_mul_choose_two_local : ∀ d : ℕ, 2 * d.choose 2 = d * (d - 1)
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
    have ih : 2 * (k + 1).choose 2 = (k + 1) * k := two_mul_choose_two_local (k + 1)
    have hrec : (k + 2).choose 2 = (k + 1).choose 1 + (k + 1).choose 2 := Nat.choose_succ_succ (k + 1) 1
    rw [hrec, Nat.choose_one_right]
    change 2 * (k + 1 + (k + 1).choose 2) = (k + 2) * (k + 1)
    linarith

private lemma choose_two_int_identity2 (d : ℕ) :
    2 * ((d.choose 2 : ℕ) : ℤ) = 4 * (d : ℤ) - 6 + ((d : ℤ) - 2) * ((d : ℤ) - 3) := by
  have h2 := two_mul_choose_two_local d
  cases d with
  | zero => simp
  | succ k =>
    have hk : 2 * (k + 1).choose 2 = (k + 1) * k := by simpa using h2
    have hkz : (2 : ℤ) * (((k + 1).choose 2 : ℕ) : ℤ) = ((k + 1 : ℕ) : ℤ) * (k : ℤ) := by
      exact_mod_cast hk
    push_cast at hkz ⊢
    linarith

private lemma quad_two_three_nonneg (d : ℕ) : 0 ≤ ((d : ℤ) - 2) * ((d : ℤ) - 3) := by
  rcases d with _ | _ | _ | k
  · norm_num
  · norm_num
  · norm_num
  · have hk : (0 : ℤ) ≤ (k : ℤ) := Nat.cast_nonneg k
    push_cast
    nlinarith

private lemma hand2_degree_iff {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G ∈ ConnClass n (n + 1)) :
    n + 4 ≤ numShocks2 G ∧ (numShocks2 G = n + 4 ↔ ∀ v : Fin n, G.degree v = 2 ∨ G.degree v = 3) := by
  have hsum_deg : ∑ v : Fin n, deg G v = 2 * (n + 1) := by
    simp_rw [deg_eq_degree]
    rw [G.sum_degrees_eq_twice_card_edges, ← edgeSet_ncard_eq, hG.2]
  have hsum_deg_z : ∑ v : Fin n, (deg G v : ℤ) = 2 * ((n : ℤ) + 1) := by
    exact_mod_cast hsum_deg
  have hshock : 2 * (numShocks2 G : ℤ) =
      2 * ((n : ℤ) + 4) + ∑ v : Fin n, ((deg G v : ℤ) - 2) * ((deg G v : ℤ) - 3) := by
    rw [numShocks2_eq_sum_choose_local]
    push_cast
    rw [Finset.mul_sum]
    simp_rw [choose_two_int_identity2]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_deg_z]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hsum_nonneg : 0 ≤ ∑ v : Fin n, ((deg G v : ℤ) - 2) * ((deg G v : ℤ) - 3) :=
    Finset.sum_nonneg fun v _ => quad_two_three_nonneg (deg G v)
  refine ⟨by omega, ?_⟩
  constructor
  · intro heq v
    have hzero : ∑ u : Fin n, ((deg G u : ℤ) - 2) * ((deg G u : ℤ) - 3) = 0 := by omega
    have hv := (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => quad_two_three_nonneg (deg G u))).mp
      hzero v (Finset.mem_univ v)
    rw [← deg_eq_degree]
    rcases mul_eq_zero.mp hv with h1 | h2
    · left; omega
    · right; omega
  · intro hall
    have hzero : ∑ u : Fin n, ((deg G u : ℤ) - 2) * ((deg G u : ℤ) - 3) = 0 := by
      apply Finset.sum_eq_zero
      intro u _
      rw [deg_eq_degree]
      rcases hall u with h | h <;> simp [h]
    omega

/-! ### Part 2: Walk neighbor counts (backward direction) -/

private def walkNbrs {n : ℕ} {G : SimpleGraph (Fin n)} {a b : Fin n} (W : G.Walk a b)
    (w : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun x => s(w, x) ∈ W.edges

private lemma mem_walkNbrs_iff {n : ℕ} {G : SimpleGraph (Fin n)} {a b : Fin n}
    (W : G.Walk a b) (w x : Fin n) :
    x ∈ walkNbrs W w ↔ s(w, x) ∈ W.edges := by
  simp [walkNbrs]

private lemma walkNbrs_nil {n : ℕ} {G : SimpleGraph (Fin n)} (a w : Fin n) :
    walkNbrs (SimpleGraph.Walk.nil : G.Walk a a) w = ∅ := by
  ext x; simp [walkNbrs]

private lemma walkNbrs_cons {n : ℕ} {G : SimpleGraph (Fin n)} {a c b : Fin n}
    (h : G.Adj a c) (Q : G.Walk c b) (w : Fin n) :
    walkNbrs (SimpleGraph.Walk.cons h Q) w =
      (if w = a then {c} else if w = c then {a} else ∅) ∪ walkNbrs Q w := by
  ext x
  simp only [walkNbrs, SimpleGraph.Walk.edges_cons, List.mem_cons, Finset.mem_filter,
             Finset.mem_univ, true_and, Finset.mem_union]
  by_cases hwa : w = a
  · subst hwa
    simp [h.ne]
  · by_cases hwc : w = c
    · subst hwc
      simp [hwa]
    · simp [hwa, hwc]

private lemma walkNbrs_eq_empty_of_not_mem {n : ℕ} {G : SimpleGraph (Fin n)} {a b : Fin n}
    (W : G.Walk a b) {w : Fin n} (hw : w ∉ W.support) : walkNbrs W w = ∅ := by
  ext x
  simp only [mem_walkNbrs_iff, Finset.notMem_empty, iff_false]
  intro he
  exact hw (W.fst_mem_support_of_mem_edges he)

private lemma path_walkNbrs_card {n : ℕ} {G : SimpleGraph (Fin n)} :
    ∀ {a b : Fin n} (P : G.Walk a b), P.IsPath → a ≠ b → ∀ w : Fin n,
      (walkNbrs P w).card =
        if w ∉ P.support then 0
        else if w = a ∨ w = b then 1
        else 2
  | a, _, .nil, _, hab, _ => False.elim (hab rfl)
  | a, b, @SimpleGraph.Walk.cons _ _ _ c _ h Q, hP, _, w => by
    have ha_not : a ∉ Q.support := by
      have hnd := hP.support_nodup
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    have hQ : Q.IsPath := hP.of_cons
    have hQempty : walkNbrs Q a = ∅ := walkNbrs_eq_empty_of_not_mem Q ha_not
    rw [walkNbrs_cons]
    cases Q with
    | nil =>
      rw [walkNbrs_nil, Finset.union_empty]
      by_cases hwa : w = a
      · subst w
        simp [SimpleGraph.Walk.support_cons]
      · by_cases hwb : w = b
        · subst w
          simp [hwa, SimpleGraph.Walk.support_cons]
        · simp [hwa, hwb, SimpleGraph.Walk.support_cons]
    | @cons _ d _ h2 Q' =>
      have hne_cb : c ≠ b := by
        intro heq
        subst heq
        have hnd := hQ.support_nodup
        rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1 (SimpleGraph.Walk.end_mem_support _)
      have ih := path_walkNbrs_card (SimpleGraph.Walk.cons h2 Q') hQ hne_cb w
      by_cases hwa : w = a
      · subst w
        simp [hQempty, SimpleGraph.Walk.support_cons]
      · by_cases hwc : w = c
        · subst w
          have ha_not_Q : a ∉ walkNbrs (SimpleGraph.Walk.cons h2 Q') c := by
            rw [mem_walkNbrs_iff]
            intro he
            exact ha_not (SimpleGraph.Walk.snd_mem_support_of_mem_edges _ he)
          have hcard_Q : (walkNbrs (SimpleGraph.Walk.cons h2 Q') c).card = 1 := by
            simpa [SimpleGraph.Walk.start_mem_support] using ih
          have hc_mem : c ∈ (SimpleGraph.Walk.cons h (SimpleGraph.Walk.cons h2 Q')).support := by
            simp [SimpleGraph.Walk.support_cons]
          rw [if_neg hwa, if_pos rfl, Finset.singleton_union, Finset.card_insert_of_notMem ha_not_Q,
              hcard_Q, if_neg (not_not.mpr hc_mem), if_neg (by push Not; exact ⟨hwa, hne_cb⟩)]
        · rw [if_neg hwa, if_neg hwc, Finset.empty_union, ih]
          have hmem_iff : w ∈ (SimpleGraph.Walk.cons h (SimpleGraph.Walk.cons h2 Q')).support ↔
              w ∈ (SimpleGraph.Walk.cons h2 Q').support := by
            simp [SimpleGraph.Walk.support_cons, hwa]
          simp [hwa, hwc]

private lemma cycle_walkNbrs_card {n : ℕ} {G : SimpleGraph (Fin n)} {a : Fin n}
    (C : G.Walk a a) (hC : C.IsCycle) (w : Fin n) :
    (walkNbrs C w).card = if w ∈ C.support then 2 else 0 := by
  cases C with
  | nil => exact False.elim (hC.ne_nil rfl)
  | @cons _ c _ h Q =>
    have hQpath : Q.IsPath := by
      rw [SimpleGraph.Walk.isPath_def]
      have hnd := hC.support_nodup
      simpa [SimpleGraph.Walk.support_cons] using hnd
    have hne_ca : c ≠ a := h.ne.symm
    have hnot_edge : s(a, c) ∉ Q.edges := by
      have hend := hC.edges_nodup
      rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hend
      exact hend.1
    have hQcard := path_walkNbrs_card Q hQpath hne_ca w
    rw [walkNbrs_cons]
    have hmem_iff : w ∈ (SimpleGraph.Walk.cons h Q).support ↔ w ∈ Q.support := by
      rw [SimpleGraph.Walk.support_cons, List.mem_cons]
      exact ⟨fun h' => h'.elim (fun hwa => hwa ▸ Q.end_mem_support) id, Or.inr⟩
    by_cases hwa : w = a
    · subst hwa
      have hc_not : c ∉ walkNbrs Q w := by
        rw [mem_walkNbrs_iff]; exact hnot_edge
      have hw_mem : w ∈ Q.support := Q.end_mem_support
      have h1 : (walkNbrs Q w).card = 1 := by simpa [hw_mem] using hQcard
      rw [if_pos rfl, Finset.singleton_union, Finset.card_insert_of_notMem hc_not, h1,
          if_pos (hmem_iff.mpr hw_mem)]
    · by_cases hwc : w = c
      · subst hwc
        have ha_not : a ∉ walkNbrs Q w := by
          rw [mem_walkNbrs_iff, Sym2.eq_swap]; exact hnot_edge
        have hw_mem : w ∈ Q.support := Q.start_mem_support
        have h1 : (walkNbrs Q w).card = 1 := by simpa [hw_mem] using hQcard
        rw [if_neg hwa, if_pos rfl, Finset.singleton_union, Finset.card_insert_of_notMem ha_not, h1,
            if_pos (hmem_iff.mpr hw_mem)]
      · simp only [hwa, hwc, ↓reduceIte, Finset.empty_union, hQcard, hmem_iff]
        by_cases hwQ : w ∈ Q.support
        · simp [hwQ]
        · simp [hwQ]

private lemma degree_of_three_walks {n : ℕ} (G : SimpleGraph (Fin n))
    {a1 b1 a2 b2 a3 b3 : Fin n}
    (W1 : G.Walk a1 b1) (W2 : G.Walk a2 b2) (W3 : G.Walk a3 b3)
    (h12 : ∀ e, e ∈ W1.edges → e ∉ W2.edges)
    (h13 : ∀ e, e ∈ W1.edges → e ∉ W3.edges)
    (h23 : ∀ e, e ∈ W2.edges → e ∉ W3.edges)
    (hcov : ∀ e, e ∈ G.edgeSet ↔ e ∈ W1.edges ∨ e ∈ W2.edges ∨ e ∈ W3.edges)
    (w : Fin n) :
    G.degree w = (walkNbrs W1 w).card + (walkNbrs W2 w).card + (walkNbrs W3 w).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hunion : G.neighborFinset w = walkNbrs W1 w ∪ (walkNbrs W2 w ∪ walkNbrs W3 w) := by
    ext x
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, mem_walkNbrs_iff]
    exact hcov s(w, x)
  have hd1 : Disjoint (walkNbrs W1 w) (walkNbrs W2 w ∪ walkNbrs W3 w) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx23
    rw [mem_walkNbrs_iff] at hx1
    rw [Finset.mem_union, mem_walkNbrs_iff, mem_walkNbrs_iff] at hx23
    rcases hx23 with hx2 | hx3
    · exact h12 _ hx1 hx2
    · exact h13 _ hx1 hx3
  have hd23 : Disjoint (walkNbrs W2 w) (walkNbrs W3 w) := by
    rw [Finset.disjoint_left]
    intro x hx2 hx3
    rw [mem_walkNbrs_iff] at hx2 hx3
    exact h23 _ hx2 hx3
  rw [hunion, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd23]
  omega

private lemma degrees_of_theta {n : ℕ} (G : SimpleGraph (Fin n)) (h : IsThetaGraph G) :
    ∀ w : Fin n, G.degree w = 2 ∨ G.degree w = 3 := by
  rcases h with ⟨u, v, P, Q, R, ⟨huv, hP, hQ, hR, hPQ, hPR, hQR, hePQ, hePR, heQR⟩, hverts, hedges⟩
  intro w
  rw [degree_of_three_walks G P Q R hePQ hePR heQR hedges w]
  rw [path_walkNbrs_card P hP huv w, path_walkNbrs_card Q hQ huv w, path_walkNbrs_card R hR huv w]
  by_cases hwu : w = u
  · subst hwu; right; simp [P.start_mem_support, Q.start_mem_support, R.start_mem_support]
  · by_cases hwv : w = v
    · subst hwv; right; simp [P.end_mem_support, Q.end_mem_support, R.end_mem_support]
    · left
      rcases hverts w with hwP | hwQ | hwR
      · have hwQ : w ∉ Q.support := fun h => by rcases hPQ w hwP h with rfl | rfl <;> contradiction
        have hwR : w ∉ R.support := fun h => by rcases hPR w hwP h with rfl | rfl <;> contradiction
        simp [hwP, hwQ, hwR, hwu, hwv]
      · have hwP : w ∉ P.support := fun h => by rcases hPQ w h hwQ with rfl | rfl <;> contradiction
        have hwR : w ∉ R.support := fun h => by rcases hQR w hwQ h with rfl | rfl <;> contradiction
        simp [hwP, hwQ, hwR, hwu, hwv]
      · have hwP : w ∉ P.support := fun h => by rcases hPR w h hwR with rfl | rfl <;> contradiction
        have hwQ : w ∉ Q.support := fun h => by rcases hQR w h hwR with rfl | rfl <;> contradiction
        simp [hwP, hwQ, hwR, hwu, hwv]

private lemma degrees_of_barbell {n : ℕ} (G : SimpleGraph (Fin n)) (h : IsBarbellGraph G) :
    ∀ w : Fin n, G.degree w = 2 ∨ G.degree w = 3 := by
  rcases h with ⟨a, b, C1, C2, P, hC1, hC2, hP, h12, hP1, hP2, hverts, hedges⟩
  have hab : a ≠ b := fun heq => h12 a C1.start_mem_support (heq ▸ C2.start_mem_support)
  have he12 : ∀ e, e ∈ C1.edges → e ∉ C2.edges := by
    intro e h1 h2
    induction e using Sym2.ind with
    | _ x y => exact h12 x (C1.fst_mem_support_of_mem_edges h1) (C2.fst_mem_support_of_mem_edges h2)
  have he1P : ∀ e, e ∈ C1.edges → e ∉ P.edges := by
    intro e h1 h2
    induction e using Sym2.ind with
    | _ x y =>
      have hx1 : x ∈ C1.support := C1.fst_mem_support_of_mem_edges h1
      have hy1 : y ∈ C1.support := C1.snd_mem_support_of_mem_edges h1
      have hxP : x ∈ P.support := P.fst_mem_support_of_mem_edges h2
      have hyP : y ∈ P.support := P.snd_mem_support_of_mem_edges h2
      have hxa : x = a := hP1 x hxP hx1
      have hya : y = a := hP1 y hyP hy1
      have hadj : G.Adj x y := C1.adj_of_mem_edges h1
      exact hadj.ne (hxa.trans hya.symm)
  have he2P : ∀ e, e ∈ C2.edges → e ∉ P.edges := by
    intro e h1 h2
    induction e using Sym2.ind with
    | _ x y =>
      have hx2 : x ∈ C2.support := C2.fst_mem_support_of_mem_edges h1
      have hy2 : y ∈ C2.support := C2.snd_mem_support_of_mem_edges h1
      have hxP : x ∈ P.support := P.fst_mem_support_of_mem_edges h2
      have hyP : y ∈ P.support := P.snd_mem_support_of_mem_edges h2
      have hxb : x = b := hP2 x hxP hx2
      have hyb : y = b := hP2 y hyP hy2
      have hadj : G.Adj x y := C2.adj_of_mem_edges h1
      exact hadj.ne (hxb.trans hyb.symm)
  intro w
  rw [degree_of_three_walks G C1 C2 P he12 he1P he2P hedges w]
  rw [cycle_walkNbrs_card C1 hC1 w, cycle_walkNbrs_card C2 hC2 w, path_walkNbrs_card P hP hab w]
  by_cases hwa : w = a
  · subst hwa
    have hw2 : w ∉ C2.support := h12 w C1.start_mem_support
    right
    simp [C1.start_mem_support, hw2, P.start_mem_support]
  · by_cases hwb : w = b
    · subst hwb
      have hw1 : w ∉ C1.support := fun h => h12 w h C2.start_mem_support
      right
      simp [hw1, C2.start_mem_support, P.end_mem_support]
    · left
      rcases hverts w with hw1 | hw2 | hwP
      · have hw2 : w ∉ C2.support := h12 w hw1
        have hwP : w ∉ P.support := fun h => hwa (hP1 w h hw1)
        simp [hw1, hw2, hwP]
      · have hw1 : w ∉ C1.support := fun h => h12 w h hw2
        have hwP : w ∉ P.support := fun h => hwb (hP2 w h hw2)
        simp [hw1, hw2, hwP]
      · have hw1 : w ∉ C1.support := fun h => hwa (hP1 w hwP h)
        have hw2 : w ∉ C2.support := fun h => hwb (hP2 w hwP h)
        simp [hw1, hw2, hwP, hwa, hwb]

/-! ### Part 3: Forward direction — thread tracer and classification -/

private structure GoodThread {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) (a b : Fin n) where
  walk : G.Walk a b
  ha : a = u ∨ a = v
  hb : b = u ∨ b = v
  hlen : 0 < walk.length
  hcyc : ∀ (h : a = b), (h ▸ walk).IsCycle
  hpath : a ≠ b → walk.IsPath
  hint : ∀ (i : ℕ), 0 < i → (hi : i + 1 < walk.support.length) →
    walk.support[i]'(by omega) ≠ u ∧ walk.support[i]'(by omega) ≠ v

private lemma walk_support_adj_succ {n : ℕ} {G : SimpleGraph (Fin n)} {a b : Fin n}
    (p : G.Walk a b) (i : ℕ) (hi : i + 1 < p.support.length) :
    G.Adj p.support[i] p.support[i + 1] :=
  List.isChain_iff_getElem.mp p.isChain_adj_support i hi

private lemma walk_support_edge_succ {n : ℕ} {G : SimpleGraph (Fin n)} {a b : Fin n}
    (p : G.Walk a b) (i : ℕ) (hi : i + 1 < p.support.length) :
    s(p.support[i], p.support[i + 1]) ∈ p.edges := by
  induction p generalizing i with
  | nil => simp at hi
  | cons h q ih =>
    cases i with
    | zero =>
      simp [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.edges_cons]
    | succ j =>
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.edges_cons, List.getElem_cons_succ,
                 List.mem_cons]
      right
      exact ih j (by simpa [SimpleGraph.Walk.support_cons] using hi)

private lemma walk_support_getElem_last {n : ℕ} {G : SimpleGraph (Fin n)} {a b : Fin n}
    (p : G.Walk a b) (i : ℕ) (hi : i + 1 = p.support.length) :
    p.support[i]'(by omega) = b := by
  have hlast := p.getLast_support
  rw [List.getLast_eq_getElem] at hlast
  have heq : i = p.support.length - 1 := by omega
  subst heq
  exact hlast

private lemma other_neighbor {n : ℕ} (G : SimpleGraph (Fin n)) {z prev : Fin n}
    (hdeg : G.degree z = 2) (hadj : G.Adj prev z) :
    ∃ nxt : Fin n, G.Adj z nxt ∧ nxt ≠ prev ∧ G.neighborFinset z = {prev, nxt} := by
  have hmem : prev ∈ G.neighborFinset z := (SimpleGraph.mem_neighborFinset G z prev).mpr hadj.symm
  have hcard : (G.neighborFinset z).card = 2 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg]
  have hne : (G.neighborFinset z \ {prev}).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff,
        Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hmem),
        Finset.card_singleton, hcard]
    omega
  obtain ⟨nxt, hnxt⟩ := hne
  rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_singleton] at hnxt
  refine ⟨nxt, hnxt.1, hnxt.2, ?_⟩
  have hsub : ({prev, nxt} : Finset (Fin n)) ⊆ G.neighborFinset z := by
    intro x hx
    rw [SimpleGraph.mem_neighborFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hadj.symm
    · exact hnxt.1
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_pair (Ne.symm hnxt.2)])).symm

private lemma goodThread_internal_edges {n : ℕ} {G : SimpleGraph (Fin n)} {u v a b : Fin n}
    (hdeg2 : ∀ w, w ≠ u → w ≠ v → G.degree w = 2)
    (T : GoodThread G u v a b)
    {z : Fin n} (hz : z ∈ T.walk.support) (hzu : z ≠ u) (hzv : z ≠ v) :
    ∀ y, G.Adj z y → s(z, y) ∈ T.walk.edges := by
  have hcard : (walkNbrs T.walk z).card = 2 := by
    by_cases hab : a = b
    · subst hab
      rw [cycle_walkNbrs_card T.walk (T.hcyc rfl) z]
      simp [hz]
    · rw [path_walkNbrs_card T.walk (T.hpath hab) hab z]
      have hza : z ≠ a := by rcases T.ha with rfl | rfl <;> assumption
      have hzb : z ≠ b := by rcases T.hb with rfl | rfl <;> assumption
      simp [hz, hza, hzb]
  have hsub : walkNbrs T.walk z ⊆ G.neighborFinset z := by
    intro y hy
    rw [mem_walkNbrs_iff] at hy
    rw [SimpleGraph.mem_neighborFinset]
    exact T.walk.adj_of_mem_edges hy
  have heq : walkNbrs T.walk z = G.neighborFinset z := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg2 z hzu hzv, hcard]
  intro y hy
  have : y ∈ walkNbrs T.walk z := by
    rw [heq, SimpleGraph.mem_neighborFinset]
    exact hy
  exact (mem_walkNbrs_iff T.walk z y).mp this

private lemma path_internal_edges {n : ℕ} {G : SimpleGraph (Fin n)} {u v a cur : Fin n}
    (hdeg2 : ∀ w, w ≠ u → w ≠ v → G.degree w = 2)
    (P : G.Walk a cur) (hP : P.IsPath)
    (hint : ∀ (i : ℕ), 0 < i → (hi : i + 1 < P.support.length) →
      P.support[i]'(by omega) ≠ u ∧ P.support[i]'(by omega) ≠ v)
    (j : ℕ) (hj0 : 0 < j) (hj1 : j + 1 < P.support.length) :
    G.neighborFinset (P.support[j]'(by omega)) =
      {P.support[j - 1]'(by omega), P.support[j + 1]'(by omega)} := by
  have hz := hint j hj0 hj1
  have h1 : G.Adj (P.support[j - 1]'(by omega)) (P.support[j]'(by omega)) := by
    have := walk_support_adj_succ P (j - 1) (by omega)
    simpa [Nat.sub_add_cancel hj0] using this
  have h2 : G.Adj (P.support[j]'(by omega)) (P.support[j + 1]'(by omega)) :=
    walk_support_adj_succ P j hj1
  have hne : P.support[j - 1]'(by omega) ≠ P.support[j + 1]'(by omega) := by
    intro heq
    have := hP.support_nodup.getElem_inj_iff.mp heq
    omega
  have hsub : ({P.support[j - 1]'(by omega), P.support[j + 1]'(by omega)} : Finset (Fin n)) ⊆
      G.neighborFinset (P.support[j]'(by omega)) := by
    intro x hx
    rw [SimpleGraph.mem_neighborFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h1.symm
    · exact h2
  have hcard : (G.neighborFinset (P.support[j]'(by omega))).card ≤
      ({P.support[j - 1]'(by omega), P.support[j + 1]'(by omega)} : Finset (Fin n)).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg2 _ hz.1 hz.2, Finset.card_pair hne]
  exact (Finset.eq_of_subset_of_card_le hsub hcard).symm

private lemma extend_path_to_thread {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (hdeg2 : ∀ w, w ≠ u → w ≠ v → G.degree w = 2) :
    ∀ fuel : ℕ, ∀ {a cur : Fin n} (P : G.Walk a cur),
      (a = u ∨ a = v) → P.IsPath → (hlen : 0 < P.length) →
      (∀ (i : ℕ), 0 < i → (hi : i + 1 < P.support.length) →
        P.support[i]'(by omega) ≠ u ∧ P.support[i]'(by omega) ≠ v) →
      n - P.support.length ≤ fuel →
      ∃ (b : Fin n) (T : GoodThread G u v a b),
        T.walk.support[1]'(by have := T.hlen; simp [SimpleGraph.Walk.length_support]; omega) =
          P.support[1]'(by simp [SimpleGraph.Walk.length_support]; omega)
  | fuel, a, cur, P, ha, hP, hlen, hint, hfuel => by
    by_cases hcur : cur = u ∨ cur = v
    · have hne : a ≠ cur := by
        intro heq; subst heq
        have hlen0 : P.length = 0 := by
          cases P with
          | nil => rfl
          | cons h Q =>
            have hnd := hP.support_nodup
            rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
            exact False.elim (hnd.1 Q.end_mem_support)
        omega
      exact ⟨cur, ⟨P, ha, hcur, hlen, fun heq => False.elim (hne heq), fun _ => hP, hint⟩, rfl⟩
    · have hcu : cur ≠ u := fun h => hcur (Or.inl h)
      have hcv : cur ≠ v := fun h => hcur (Or.inr h)
      have hsupp_len : P.support.length = P.length + 1 := P.length_support
      have hlast : P.support[P.length]'(by omega) = cur :=
        walk_support_getElem_last P P.length (by omega)
      have hprev_adj : G.Adj (P.support[P.length - 1]'(by omega)) cur := by
        have := walk_support_adj_succ P (P.length - 1) (by omega)
        simpa [Nat.sub_add_cancel hlen, hlast] using this
      obtain ⟨nxt, hnxt_adj, hnxt_ne_prev, _⟩ := other_neighbor G (hdeg2 cur hcu hcv) hprev_adj
      by_cases hmem : nxt ∈ P.support
      · obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hmem
        have hj_not_last : j ≠ P.length := by
          intro h; subst h; exact hnxt_adj.ne (hlast.symm.trans hj_eq)
        have hj_not_prev : j ≠ P.length - 1 := by
          intro h; subst h; exact hnxt_ne_prev hj_eq.symm
        have hj0 : j = 0 := by
          by_contra hjpos
          have hnf := path_internal_edges hdeg2 P hP hint j (by omega) (by omega)
          have hcur_mem : cur ∈ G.neighborFinset (P.support[j]'hj) := by
            rw [SimpleGraph.mem_neighborFinset, hj_eq]
            exact hnxt_adj.symm
          rw [hnf] at hcur_mem
          simp only [Finset.mem_insert, Finset.mem_singleton] at hcur_mem
          rcases hcur_mem with h1 | h2
          · have := hP.support_nodup.getElem_inj_iff.mp (hlast.trans h1); omega
          · have := hP.support_nodup.getElem_inj_iff.mp (hlast.trans h2); omega
        subst hj0
        have ha_eq_nxt : a = nxt := by simpa using hj_eq
        subst ha_eq_nxt
        have hlen2 : 2 ≤ P.length := by
          by_contra hlt
          have h1 : P.length = 1 := by omega
          have hprev0 : P.support[P.length - 1]'(by omega) = a := by
            have : P.length - 1 = 0 := by omega
            simp [this]
          exact hnxt_ne_prev hprev0.symm
        let C : G.Walk a a := P.concat hnxt_adj
        have hC_cyc : C.IsCycle := by
          have hnot_mem : s(cur, a) ∉ P.edges := by
            intro he
            cases P with
            | nil => simp at hlen
            | @cons _ x _ hax Q =>
              rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
              rcases he with h1 | h2
              · rw [Sym2.eq_iff] at h1
                rcases h1 with ⟨rfl, rfl⟩ | ⟨hca, _⟩
                · exact hnxt_adj.ne rfl
                · have hlenQ : Q.length = 0 := by
                    cases Q with
                    | nil => rfl
                    | cons h2' Q' =>
                      have hnd := hP.support_nodup
                      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
                      have hnd2 := hnd.2
                      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd2
                      exact False.elim (hnd2.1 (hca ▸ Q'.end_mem_support))
                  simp [hlenQ] at hlen2
              · have ha_mem_Q : a ∈ Q.support := Q.snd_mem_support_of_mem_edges h2
                have hnd := hP.support_nodup
                rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
                exact hnd.1 ha_mem_Q
          rw [SimpleGraph.Walk.isCycle_def]
          refine ⟨⟨?_⟩, ?_, ?_⟩
          · rw [SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.nodup_append]
            refine ⟨hP.edges_nodup, List.nodup_singleton _, ?_⟩
            intro e he1 f hf2
            rw [List.mem_singleton] at hf2
            subst hf2
            exact fun hef => hnot_mem (hef ▸ he1)
          · intro hnil
            have := congrArg SimpleGraph.Walk.length hnil
            simp [C] at this
          · have hsupp_eq : C.support = P.support ++ [a] := P.support_concat hnxt_adj
            rw [hsupp_eq]
            have hP_cons : P.support = a :: P.support.tail := by
              cases P with
              | nil => simp
              | cons _ _ => simp
            have hndP : P.support.Nodup := hP.support_nodup
            rw [hP_cons, List.nodup_cons] at hndP
            rw [hP_cons, List.cons_append, List.tail_cons, List.nodup_append]
            refine ⟨hndP.2, List.nodup_singleton _, ?_⟩
            intro x hx1 y hy2
            rw [List.mem_singleton] at hy2
            subst hy2
            exact fun hxy => hndP.1 (hxy ▸ hx1)
        have hC_supp : C.support = P.support ++ [a] := P.support_concat hnxt_adj
        have hC_int : ∀ (i : ℕ), 0 < i → (hi1 : i + 1 < C.support.length) →
            C.support[i]'(by omega) ≠ u ∧ C.support[i]'(by omega) ≠ v := by
          intro i hi0 hi1
          have hiP : i < P.support.length := by rw [hC_supp] at hi1; simp at hi1; omega
          have hget : C.support[i]'(by omega) = P.support[i]'hiP := by
            simp [hC_supp, List.getElem_append_left hiP]
          rw [hget]
          by_cases hlast_i : i + 1 = P.support.length
          · have : P.support[i]'hiP = cur := walk_support_getElem_last P i hlast_i
            rw [this]; exact ⟨hcu, hcv⟩
          · exact hint i hi0 (by omega)
        refine ⟨a, ⟨C, ha, ha, by simp [C], fun _ => hC_cyc, fun hne => False.elim (hne rfl), hC_int⟩, ?_⟩
        simp [hC_supp, List.getElem_append_left (show 1 < P.support.length by omega)]
      · cases fuel with
        | zero =>
          have hcard_P : P.support.length < n := by
            have hlt : P.support.toFinset.card < (Finset.univ : Finset (Fin n)).card := by
              apply Finset.card_lt_card
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨Finset.subset_univ _, ?_⟩
              intro heq
              have : nxt ∈ P.support.toFinset := by rw [heq]; exact Finset.mem_univ _
              exact hmem (List.mem_toFinset.mp this)
            rw [List.toFinset_card_of_nodup hP.support_nodup, Finset.card_univ, Fintype.card_fin] at hlt
            exact hlt
          omega
        | succ fuel' =>
          let P' : G.Walk a nxt := P.concat hnxt_adj
          have hP'_path : P'.IsPath := hP.concat hmem hnxt_adj
          have hP'_supp : P'.support = P.support ++ [nxt] := P.support_concat hnxt_adj
          have hP'_int : ∀ (i : ℕ), 0 < i → (hi1 : i + 1 < P'.support.length) →
              P'.support[i]'(by omega) ≠ u ∧ P'.support[i]'(by omega) ≠ v := by
            intro i hi0 hi1
            have hiP : i < P.support.length := by rw [hP'_supp] at hi1; simp at hi1; omega
            have hget : P'.support[i]'(by omega) = P.support[i]'hiP := by
              simp [hP'_supp, List.getElem_append_left hiP]
            rw [hget]
            by_cases hlast_i : i + 1 = P.support.length
            · have : P.support[i]'hiP = cur := walk_support_getElem_last P i hlast_i
              rw [this]; exact ⟨hcu, hcv⟩
            · exact hint i hi0 (by omega)
          have hfuel' : n - P'.support.length ≤ fuel' := by
            rw [hP'_supp]; simp; omega
          obtain ⟨b, T, hT1⟩ := extend_path_to_thread hdeg2 fuel' P' ha hP'_path (by simp [P']) hP'_int hfuel'
          refine ⟨b, T, ?_⟩
          rw [hT1]
          simp [hP'_supp, List.getElem_append_left (show 1 < P.support.length by omega)]

private lemma exists_thread_from_nbr {n : ℕ} {G : SimpleGraph (Fin n)} {u v a x : Fin n}
    (hdeg2 : ∀ w, w ≠ u → w ≠ v → G.degree w = 2)
    (ha : a = u ∨ a = v) (hax : G.Adj a x) :
    ∃ (b : Fin n) (T : GoodThread G u v a b),
      T.walk.support[1]'(by have := T.hlen; simp [SimpleGraph.Walk.length_support]; omega) = x := by
  let P : G.Walk a x := SimpleGraph.Walk.cons hax SimpleGraph.Walk.nil
  have hP : P.IsPath := SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hax.ne])
  have hint : ∀ (i : ℕ), 0 < i → (hi : i + 1 < P.support.length) →
      P.support[i]'(by omega) ≠ u ∧ P.support[i]'(by omega) ≠ v := by
    intro i hi0 hi1; simp [P] at hi1; omega
  obtain ⟨b, T, hT1⟩ := extend_path_to_thread hdeg2 n P ha hP (by simp [P]) hint (by omega)
  exact ⟨b, T, by simpa [P] using hT1⟩

private lemma goodThread_first_edge {n : ℕ} {G : SimpleGraph (Fin n)} {u v a b : Fin n}
    (T : GoodThread G u v a b) :
    s(a, T.walk.support[1]'(by have := T.hlen; simp [SimpleGraph.Walk.length_support]; omega)) ∈ T.walk.edges := by
  have h := walk_support_edge_succ T.walk 0 (by have := T.hlen; simp [SimpleGraph.Walk.length_support]; omega)
  simpa using h



private lemma walk_avoid_thread_aux {n : ℕ} {G : SimpleGraph (Fin n)} {u v a1 b1 : Fin n}
    (hdeg2 : ∀ w, w ≠ u → w ≠ v → G.degree w = 2)
    (T1 : GoodThread G u v a1 b1) :
    ∀ {x b2 : Fin n} (Q : G.Walk x b2),
      (x ∈ T1.walk.support → x = u ∨ x = v) →
      (∀ (i : ℕ), (hi : i + 1 < Q.support.length) →
        Q.support[i]'(by omega) ≠ u ∧ Q.support[i]'(by omega) ≠ v) →
      (∀ w ∈ Q.support, w ∈ T1.walk.support → w = u ∨ w = v) ∧
      (∀ e ∈ Q.edges, e ∉ T1.walk.edges)
  | x, _, .nil, hx, _ => by
    refine ⟨?_, ?_⟩
    · intro w hw h1
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
      subst hw
      exact hx h1
    · intro e he; simp at he
  | x, b2, @SimpleGraph.Walk.cons _ _ _ x' _ h Q', hx, hint => by
    have hx_not_uv : x ≠ u ∧ x ≠ v := by
      have := hint 0 (by simp [SimpleGraph.Walk.support_cons])
      simpa using this
    have hx_not_T1 : x ∉ T1.walk.support := by
      intro hmem
      rcases hx hmem with rfl | rfl
      · exact hx_not_uv.1 rfl
      · exact hx_not_uv.2 rfl
    have he_not : s(x, x') ∉ T1.walk.edges := by
      intro he
      exact hx_not_T1 (T1.walk.fst_mem_support_of_mem_edges he)
    have hx'_ok : x' ∈ T1.walk.support → x' = u ∨ x' = v := by
      intro hmem
      by_contra hnot
      have hxu : x' ≠ u := fun h' => hnot (Or.inl h')
      have hxv : x' ≠ v := fun h' => hnot (Or.inr h')
      have hin := goodThread_internal_edges hdeg2 T1 hmem hxu hxv x h.symm
      rw [Sym2.eq_swap] at hin
      exact he_not hin
    have hint' : ∀ (i : ℕ), (hi : i + 1 < Q'.support.length) →
        Q'.support[i]'(by omega) ≠ u ∧ Q'.support[i]'(by omega) ≠ v := by
      intro i hi
      have := hint (i + 1) (by simpa [SimpleGraph.Walk.support_cons] using hi)
      simpa [SimpleGraph.Walk.support_cons] using this
    have ⟨hvQ', heQ'⟩ := walk_avoid_thread_aux hdeg2 T1 Q' hx'_ok hint'
    refine ⟨?_, ?_⟩
    · intro w hw h1
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
      rcases hw with rfl | hw'
      · exact hx h1
      · exact hvQ' w hw' h1
    · intro e he
      simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
      rcases he with rfl | he'
      · exact he_not
      · exact heQ' e he'

private lemma goodThread_disjoint_of_first_edge_not_mem {n : ℕ} {G : SimpleGraph (Fin n)}
    {u v a1 b1 a2 b2 : Fin n}
    (hdeg2 : ∀ w, w ≠ u → w ≠ v → G.degree w = 2)
    (T1 : GoodThread G u v a1 b1) (T2 : GoodThread G u v a2 b2)
    (hfirst : s(a2, T2.walk.support[1]'(by have := T2.hlen; simp [SimpleGraph.Walk.length_support]; omega)) ∉
      T1.walk.edges) :
    (∀ w, w ∈ T2.walk.support → w ∈ T1.walk.support → w = u ∨ w = v) ∧
    (∀ e, e ∈ T2.walk.edges → e ∉ T1.walk.edges) := by
  cases hW2 : T2.walk with
  | nil =>
    have := T2.hlen; simp [hW2] at this
  | @cons _ x _ h Q =>
    have hfirst' : s(a2, x) ∉ T1.walk.edges := by
      simpa [hW2, SimpleGraph.Walk.support_cons] using hfirst
    have hx_ok : x ∈ T1.walk.support → x = u ∨ x = v := by
      intro hmem
      by_contra hnot
      have hxu : x ≠ u := fun h' => hnot (Or.inl h')
      have hxv : x ≠ v := fun h' => hnot (Or.inr h')
      have hin := goodThread_internal_edges hdeg2 T1 hmem hxu hxv a2 h.symm
      rw [Sym2.eq_swap] at hin
      exact hfirst' hin
    have hintQ : ∀ (i : ℕ), (hi : i + 1 < Q.support.length) →
        Q.support[i]'(by omega) ≠ u ∧ Q.support[i]'(by omega) ≠ v := by
      intro i hi
      have hsuppQ := Q.length_support
      have := T2.hint (i + 1) (by omega) (by simp [hW2, SimpleGraph.Walk.support_cons]; omega)
      simpa [hW2, SimpleGraph.Walk.support_cons] using this
    have ⟨hvQ, heQ⟩ := walk_avoid_thread_aux hdeg2 T1 Q hx_ok hintQ
    refine ⟨?_, ?_⟩
    · intro w hw h1
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
      rcases hw with rfl | hw'
      · exact T2.ha
      · exact hvQ w hw' h1
    · intro e he
      simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
      rcases he with rfl | he'
      · exact hfirst'
      · exact heQ e he'

private lemma walk_mem_closed {n : ℕ} {G : SimpleGraph (Fin n)} (S : Set (Fin n))
    (hclosed : ∀ a b, a ∈ S → G.Adj a b → b ∈ S) :
    ∀ {a b : Fin n} (_ : G.Walk a b), a ∈ S → b ∈ S
  | _, _, .nil, ha => ha
  | _, _, .cons hadj q, ha => walk_mem_closed S hclosed q (hclosed _ _ ha hadj)

private lemma three_threads_cover {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (hconn : G.Connected) (hdegu : G.degree u = 3) (hdegv : G.degree v = 3)
    (hdeg2 : ∀ w, w ≠ u → w ≠ v → G.degree w = 2)
    {a1 b1 a2 b2 a3 b3 : Fin n}
    (T1 : GoodThread G u v a1 b1) (T2 : GoodThread G u v a2 b2) (T3 : GoodThread G u v a3 b3)
    (h12 : ∀ e, e ∈ T1.walk.edges → e ∉ T2.walk.edges)
    (h13 : ∀ e, e ∈ T1.walk.edges → e ∉ T3.walk.edges)
    (h23 : ∀ e, e ∈ T2.walk.edges → e ∉ T3.walk.edges)
    (hu_cov : (walkNbrs T1.walk u).card + (walkNbrs T2.walk u).card + (walkNbrs T3.walk u).card = 3)
    (hv_cov : (walkNbrs T1.walk v).card + (walkNbrs T2.walk v).card + (walkNbrs T3.walk v).card = 3)
    (hu_mem : u ∈ T1.walk.support ∨ u ∈ T2.walk.support ∨ u ∈ T3.walk.support) :
    (∀ w : Fin n, w ∈ T1.walk.support ∨ w ∈ T2.walk.support ∨ w ∈ T3.walk.support) ∧
    (∀ e, e ∈ G.edgeSet ↔ e ∈ T1.walk.edges ∨ e ∈ T2.walk.edges ∨ e ∈ T3.walk.edges) := by
  have hall_edges_at : ∀ w, (w ∈ T1.walk.support ∨ w ∈ T2.walk.support ∨ w ∈ T3.walk.support) →
      ∀ y, G.Adj w y → s(w, y) ∈ T1.walk.edges ∨ s(w, y) ∈ T2.walk.edges ∨ s(w, y) ∈ T3.walk.edges := by
    intro w hw y hy
    by_cases hwu : w = u
    · subst w
      have hsub : walkNbrs T1.walk u ∪ (walkNbrs T2.walk u ∪ walkNbrs T3.walk u) ⊆ G.neighborFinset u := by
        intro x hx
        rw [SimpleGraph.mem_neighborFinset]
        simp only [Finset.mem_union, mem_walkNbrs_iff] at hx
        rcases hx with h1 | h2 | h3
        · exact T1.walk.adj_of_mem_edges h1
        · exact T2.walk.adj_of_mem_edges h2
        · exact T3.walk.adj_of_mem_edges h3
      have hd1 : Disjoint (walkNbrs T1.walk u) (walkNbrs T2.walk u ∪ walkNbrs T3.walk u) := by
        rw [Finset.disjoint_left]; intro x hx1 hx23
        rw [mem_walkNbrs_iff] at hx1; simp only [Finset.mem_union, mem_walkNbrs_iff] at hx23
        rcases hx23 with h2 | h3
        · exact h12 _ hx1 h2
        · exact h13 _ hx1 h3
      have hd23 : Disjoint (walkNbrs T2.walk u) (walkNbrs T3.walk u) := by
        rw [Finset.disjoint_left]; intro x hx2 hx3
        rw [mem_walkNbrs_iff] at hx2 hx3; exact h23 _ hx2 hx3
      have hcard_eq : (walkNbrs T1.walk u ∪ (walkNbrs T2.walk u ∪ walkNbrs T3.walk u)).card =
          (G.neighborFinset u).card := by
        rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd23,
            SimpleGraph.card_neighborFinset_eq_degree, hdegu]
        omega
      have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
      have hym : y ∈ walkNbrs T1.walk u ∪ (walkNbrs T2.walk u ∪ walkNbrs T3.walk u) := by
        rw [heq, SimpleGraph.mem_neighborFinset]; exact hy
      simpa [Finset.mem_union, mem_walkNbrs_iff] using hym
    · by_cases hwv : w = v
      · subst w
        have hsub : walkNbrs T1.walk v ∪ (walkNbrs T2.walk v ∪ walkNbrs T3.walk v) ⊆ G.neighborFinset v := by
          intro x hx
          rw [SimpleGraph.mem_neighborFinset]
          simp only [Finset.mem_union, mem_walkNbrs_iff] at hx
          rcases hx with h1 | h2 | h3
          · exact T1.walk.adj_of_mem_edges h1
          · exact T2.walk.adj_of_mem_edges h2
          · exact T3.walk.adj_of_mem_edges h3
        have hd1 : Disjoint (walkNbrs T1.walk v) (walkNbrs T2.walk v ∪ walkNbrs T3.walk v) := by
          rw [Finset.disjoint_left]; intro x hx1 hx23
          rw [mem_walkNbrs_iff] at hx1; simp only [Finset.mem_union, mem_walkNbrs_iff] at hx23
          rcases hx23 with h2 | h3
          · exact h12 _ hx1 h2
          · exact h13 _ hx1 h3
        have hd23 : Disjoint (walkNbrs T2.walk v) (walkNbrs T3.walk v) := by
          rw [Finset.disjoint_left]; intro x hx2 hx3
          rw [mem_walkNbrs_iff] at hx2 hx3; exact h23 _ hx2 hx3
        have hcard_eq : (walkNbrs T1.walk v ∪ (walkNbrs T2.walk v ∪ walkNbrs T3.walk v)).card =
            (G.neighborFinset v).card := by
          rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd23,
              SimpleGraph.card_neighborFinset_eq_degree, hdegv]
          omega
        have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
        have hym : y ∈ walkNbrs T1.walk v ∪ (walkNbrs T2.walk v ∪ walkNbrs T3.walk v) := by
          rw [heq, SimpleGraph.mem_neighborFinset]; exact hy
        simpa [Finset.mem_union, mem_walkNbrs_iff] using hym
      · rcases hw with h1 | h2 | h3
        · exact Or.inl (goodThread_internal_edges hdeg2 T1 h1 hwu hwv y hy)
        · exact Or.inr (Or.inl (goodThread_internal_edges hdeg2 T2 h2 hwu hwv y hy))
        · exact Or.inr (Or.inr (goodThread_internal_edges hdeg2 T3 h3 hwu hwv y hy))
  have hverts : ∀ w : Fin n, w ∈ T1.walk.support ∨ w ∈ T2.walk.support ∨ w ∈ T3.walk.support := by
    intro w
    obtain ⟨q⟩ := hconn u w
    refine walk_mem_closed {x | x ∈ T1.walk.support ∨ x ∈ T2.walk.support ∨ x ∈ T3.walk.support} ?_ q hu_mem
    intro a b ha hab
    rcases hall_edges_at a ha b hab with h1 | h2 | h3
    · exact Or.inl (T1.walk.snd_mem_support_of_mem_edges h1)
    · exact Or.inr (Or.inl (T2.walk.snd_mem_support_of_mem_edges h2))
    · exact Or.inr (Or.inr (T3.walk.snd_mem_support_of_mem_edges h3))
  refine ⟨hverts, fun e => ?_⟩
  induction e using Sym2.ind with
  | _ x y =>
    constructor
    · intro hxy
      exact hall_edges_at x (hverts x) y hxy
    · rintro (h1 | h2 | h3)
      · exact T1.walk.adj_of_mem_edges h1
      · exact T2.walk.adj_of_mem_edges h2
      · exact T3.walk.adj_of_mem_edges h3

private lemma goodThread_not_mem_other_end {n : ℕ} {G : SimpleGraph (Fin n)} {u v a : Fin n}
    (huv : u ≠ v) (T : GoodThread G u v a a) :
    (a = u → v ∉ T.walk.support) ∧ (a = v → u ∉ T.walk.support) := by
  constructor
  · rintro rfl hv
    obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem hv
    by_cases hi0 : i = 0
    · subst hi0; simp at hi_eq; exact huv hi_eq
    · by_cases hilast : i + 1 = T.walk.support.length
      · have := walk_support_getElem_last T.walk i hilast
        exact huv (this.symm.trans hi_eq)
      · exact (T.hint i (by omega) (by omega)).2 hi_eq
  · rintro rfl hu
    obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem hu
    by_cases hi0 : i = 0
    · subst hi0; simp at hi_eq; exact huv hi_eq.symm
    · by_cases hilast : i + 1 = T.walk.support.length
      · have := walk_support_getElem_last T.walk i hilast
        exact huv (hi_eq.symm.trans this)
      · exact (T.hint i (by omega) (by omega)).1 hi_eq

private lemma barbell_from_cycle_at_u {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (hconn : G.Connected) (huv : u ≠ v) (hdegu : G.degree u = 3) (hdegv : G.degree v = 3)
    (hdeg2 : ∀ w, w ≠ u → w ≠ v → G.degree w = 2)
    (C1 : GoodThread G u v u u) :
    IsBarbellGraph G := by
  have hC1_cyc : C1.walk.IsCycle := C1.hcyc rfl
  have hC1_nbrs : (walkNbrs C1.walk u).card = 2 := by
    rw [cycle_walkNbrs_card C1.walk hC1_cyc u]; simp [C1.walk.start_mem_support]
  have hsub_u : walkNbrs C1.walk u ⊆ G.neighborFinset u := by
    intro x hx; rw [SimpleGraph.mem_neighborFinset]
    exact C1.walk.adj_of_mem_edges ((mem_walkNbrs_iff _ _ _).mp hx)
  have hrem_u : (G.neighborFinset u \ walkNbrs C1.walk u).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub_u,
        SimpleGraph.card_neighborFinset_eq_degree, hdegu, hC1_nbrs]
    omega
  obtain ⟨x3, hx3⟩ := hrem_u
  rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, mem_walkNbrs_iff] at hx3
  obtain ⟨b3, P, hP1⟩ := exists_thread_from_nbr hdeg2 (Or.inl rfl) hx3.1
  have hP_first : s(u, P.walk.support[1]'(by have := P.hlen; simp [SimpleGraph.Walk.length_support]; omega)) ∉
      C1.walk.edges := by rw [hP1]; exact hx3.2
  have ⟨hPC1_v, hPC1_e⟩ := goodThread_disjoint_of_first_edge_not_mem hdeg2 C1 P hP_first
  have hb3 : b3 = v := by
    rcases P.hb with hb | hb
    · subst b3
      exfalso
      have hP_cyc : P.walk.IsCycle := P.hcyc rfl
      have hP_nbrs : (walkNbrs P.walk u).card = 2 := by
        rw [cycle_walkNbrs_card P.walk hP_cyc u]; simp [P.walk.start_mem_support]
      have hdisj : Disjoint (walkNbrs C1.walk u) (walkNbrs P.walk u) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        rw [mem_walkNbrs_iff] at h1 h2; exact hPC1_e _ h2 h1
      have hsub_both : walkNbrs C1.walk u ∪ walkNbrs P.walk u ⊆ G.neighborFinset u := by
        intro x hx; rw [Finset.mem_union] at hx
        rcases hx with h1 | h2
        · exact hsub_u h1
        · rw [SimpleGraph.mem_neighborFinset]
          exact P.walk.adj_of_mem_edges ((mem_walkNbrs_iff _ _ _).mp h2)
      have hcard := Finset.card_le_card hsub_both
      rw [Finset.card_union_of_disjoint hdisj, hC1_nbrs, hP_nbrs,
          SimpleGraph.card_neighborFinset_eq_degree, hdegu] at hcard
      omega
    · exact hb
  subst b3
  have hP_path : P.walk.IsPath := P.hpath huv
  have hP_nbrs_v : (walkNbrs P.walk v).card = 1 := by
    rw [path_walkNbrs_card P.walk hP_path huv v]; simp [P.walk.end_mem_support]
  have hsub_v : walkNbrs P.walk v ⊆ G.neighborFinset v := by
    intro x hx; rw [SimpleGraph.mem_neighborFinset]
    exact P.walk.adj_of_mem_edges ((mem_walkNbrs_iff _ _ _).mp hx)
  have hrem_v : (G.neighborFinset v \ walkNbrs P.walk v).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub_v,
        SimpleGraph.card_neighborFinset_eq_degree, hdegv, hP_nbrs_v]
    omega
  obtain ⟨y1, hy1⟩ := hrem_v
  rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, mem_walkNbrs_iff] at hy1
  obtain ⟨b2, C2, hC2_1⟩ := exists_thread_from_nbr hdeg2 (Or.inr rfl) hy1.1
  have hv_not_C1 : v ∉ C1.walk.support := (goodThread_not_mem_other_end huv C1).1 rfl
  have hC2_not_C1 : s(v, C2.walk.support[1]'(by have := C2.hlen; simp [SimpleGraph.Walk.length_support]; omega)) ∉
      C1.walk.edges := fun he => hv_not_C1 (C1.walk.fst_mem_support_of_mem_edges he)
  have hC2_not_P : s(v, C2.walk.support[1]'(by have := C2.hlen; simp [SimpleGraph.Walk.length_support]; omega)) ∉
      P.walk.edges := by rw [hC2_1]; exact hy1.2
  have ⟨hC2C1_v, hC2C1_e⟩ := goodThread_disjoint_of_first_edge_not_mem hdeg2 C1 C2 hC2_not_C1
  have ⟨hC2P_v, hC2P_e⟩ := goodThread_disjoint_of_first_edge_not_mem hdeg2 P C2 hC2_not_P
  have hb2 : b2 = v := by
    rcases C2.hb with hb | hb
    · subst b2
      exfalso
      have hC2_path : C2.walk.IsPath := C2.hpath huv.symm
      have hC2_nbrs_u : (walkNbrs C2.walk u).card = 1 := by
        rw [path_walkNbrs_card C2.walk hC2_path huv.symm u]; simp [C2.walk.end_mem_support]
      have hP_nbrs_u : (walkNbrs P.walk u).card = 1 := by
        rw [path_walkNbrs_card P.walk hP_path huv u]; simp [P.walk.start_mem_support]
      have hsub_all : walkNbrs C1.walk u ∪ (walkNbrs P.walk u ∪ walkNbrs C2.walk u) ⊆ G.neighborFinset u := by
        intro x hx; simp only [Finset.mem_union, mem_walkNbrs_iff] at hx
        rw [SimpleGraph.mem_neighborFinset]
        rcases hx with h1 | h2 | h3
        · exact C1.walk.adj_of_mem_edges h1
        · exact P.walk.adj_of_mem_edges h2
        · exact C2.walk.adj_of_mem_edges h3
      have hd1 : Disjoint (walkNbrs C1.walk u) (walkNbrs P.walk u ∪ walkNbrs C2.walk u) := by
        rw [Finset.disjoint_left]; intro x h1 h23
        rw [mem_walkNbrs_iff] at h1; simp only [Finset.mem_union, mem_walkNbrs_iff] at h23
        rcases h23 with h2 | h3
        · exact hPC1_e _ h2 h1
        · exact hC2C1_e _ h3 h1
      have hd23 : Disjoint (walkNbrs P.walk u) (walkNbrs C2.walk u) := by
        rw [Finset.disjoint_left]; intro x h2 h3
        rw [mem_walkNbrs_iff] at h2 h3; exact hC2P_e _ h3 h2
      have hcard := Finset.card_le_card hsub_all
      rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd23,
          hC1_nbrs, hP_nbrs_u, hC2_nbrs_u, SimpleGraph.card_neighborFinset_eq_degree, hdegu] at hcard
      omega
    · exact hb
  subst b2
  have hC2_cyc : C2.walk.IsCycle := C2.hcyc rfl
  have hu_not_C2 : u ∉ C2.walk.support := (goodThread_not_mem_other_end huv C2).2 rfl
  have hC1_C2_disj : ∀ w, w ∈ C1.walk.support → w ∉ C2.walk.support := by
    intro w hw1 hw2
    rcases hC2C1_v w hw2 hw1 with rfl | rfl
    · exact hu_not_C2 hw2
    · exact hv_not_C1 hw1
  have hu_cov : (walkNbrs C1.walk u).card + (walkNbrs C2.walk u).card + (walkNbrs P.walk u).card = 3 := by
    rw [hC1_nbrs, cycle_walkNbrs_card C2.walk hC2_cyc u, path_walkNbrs_card P.walk hP_path huv u]
    simp [hu_not_C2, P.walk.start_mem_support]
  have hv_cov : (walkNbrs C1.walk v).card + (walkNbrs C2.walk v).card + (walkNbrs P.walk v).card = 3 := by
    rw [cycle_walkNbrs_card C1.walk hC1_cyc v, cycle_walkNbrs_card C2.walk hC2_cyc v, hP_nbrs_v]
    simp [hv_not_C1, C2.walk.start_mem_support]
  have ⟨hverts, hedges⟩ := three_threads_cover hconn hdegu hdegv hdeg2 C1 C2 P
    (fun e h1 h2 => hC2C1_e e h2 h1) (fun e h1 h2 => hPC1_e e h2 h1) hC2P_e
    hu_cov hv_cov (Or.inl C1.walk.start_mem_support)
  refine ⟨u, v, C1.walk, C2.walk, P.walk, hC1_cyc, hC2_cyc, hP_path, hC1_C2_disj, ?_, ?_, hverts, hedges⟩
  · intro w hwP hw1
    rcases hPC1_v w hwP hw1 with rfl | rfl
    · rfl
    · exact False.elim (hv_not_C1 hw1)
  · intro w hwP hw2
    rcases hC2P_v w hw2 hwP with rfl | rfl
    · exact False.elim (hu_not_C2 hw2)
    · rfl

private lemma forward_classification {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : G ∈ ConnClass n (n + 1)) (hdeg23 : ∀ w : Fin n, G.degree w = 2 ∨ G.degree w = 3) :
    IsThetaGraph G ∨ IsBarbellGraph G := by
  have hsum := G.sum_degrees_eq_twice_card_edges
  rw [← edgeSet_ncard_eq, hG.2] at hsum
  let S3 : Finset (Fin n) := Finset.univ.filter fun w => G.degree w = 3
  have hS3_card : S3.card = 2 := by
    have hval : ∀ w : Fin n, G.degree w = if G.degree w = 3 then 3 else 2 := by
      intro w
      rcases hdeg23 w with h2 | h3
      · simp [h2]
      · simp [h3]
    have hsplit : ∑ w : Fin n, G.degree w = S3.card * 3 + (Finset.univ.filter fun w => ¬ G.degree w = 3).card * 2 := by
      conv_lhs => arg 2; ext w; rw [hval w]
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun w : Fin n => G.degree w = 3)
    rw [Finset.card_univ, Fintype.card_fin] at htot
    change S3.card + (Finset.univ.filter fun w : Fin n => ¬ G.degree w = 3).card = n at htot
    omega
  obtain ⟨u, v, huv, hS3_eq⟩ := Finset.card_eq_two.mp hS3_card
  have hdegu : G.degree u = 3 := by
    have : u ∈ S3 := by rw [hS3_eq]; simp
    exact (Finset.mem_filter.mp this).2
  have hdegv : G.degree v = 3 := by
    have : v ∈ S3 := by rw [hS3_eq]; simp
    exact (Finset.mem_filter.mp this).2
  have hdeg2 : ∀ w, w ≠ u → w ≠ v → G.degree w = 2 := by
    intro w hwu hwv
    have hnot : w ∉ S3 := by rw [hS3_eq]; simp [hwu, hwv]
    have hne3 : G.degree w ≠ 3 := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    rcases hdeg23 w with h2 | h3
    · exact h2
    · exact False.elim (hne3 h3)
  -- Pick the 3 distinct neighbors of u
  have hcard_u : (G.neighborFinset u).card = 3 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdegu]
  obtain ⟨x1, hx1_mem⟩ := Finset.card_pos.mp (show 0 < (G.neighborFinset u).card by omega)
  have hx1 : G.Adj u x1 := (SimpleGraph.mem_neighborFinset G u x1).mp hx1_mem
  obtain ⟨b1, T1, hT1_1⟩ := exists_thread_from_nbr hdeg2 (Or.inl rfl) hx1
  rcases T1.hb with hb1 | hb1
  · subst b1; exact Or.inr (barbell_from_cycle_at_u hG.1 huv hdegu hdegv hdeg2 T1)
  · subst b1 -- T1 goes from u to v
    have hT1_path : T1.walk.IsPath := T1.hpath huv
    have hT1_nbrs_u : (walkNbrs T1.walk u).card = 1 := by
      rw [path_walkNbrs_card T1.walk hT1_path huv u]; simp [T1.walk.start_mem_support]
    have hsub1 : walkNbrs T1.walk u ⊆ G.neighborFinset u := by
      intro x hx; rw [SimpleGraph.mem_neighborFinset]
      exact T1.walk.adj_of_mem_edges ((mem_walkNbrs_iff _ _ _).mp hx)
    have hrem1 : (G.neighborFinset u \ walkNbrs T1.walk u).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub1, hcard_u, hT1_nbrs_u]
      omega
    obtain ⟨x2, hx2⟩ := hrem1
    rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, mem_walkNbrs_iff] at hx2
    obtain ⟨b2, T2, hT2_1⟩ := exists_thread_from_nbr hdeg2 (Or.inl rfl) hx2.1
    rcases T2.hb with hb2 | hb2
    · subst b2; exact Or.inr (barbell_from_cycle_at_u hG.1 huv hdegu hdegv hdeg2 T2)
    · subst b2 -- Both T1 and T2 go from u to v
      have hT2_path : T2.walk.IsPath := T2.hpath huv
      have hT2_first : s(u, T2.walk.support[1]'(by have := T2.hlen; simp [SimpleGraph.Walk.length_support]; omega)) ∉
          T1.walk.edges := by rw [hT2_1]; exact hx2.2
      have ⟨h21_v, h21_e⟩ := goodThread_disjoint_of_first_edge_not_mem hdeg2 T1 T2 hT2_first
      have hT2_nbrs_u : (walkNbrs T2.walk u).card = 1 := by
        rw [path_walkNbrs_card T2.walk hT2_path huv u]; simp [T2.walk.start_mem_support]
      have hdisj12_u : Disjoint (walkNbrs T1.walk u) (walkNbrs T2.walk u) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        rw [mem_walkNbrs_iff] at h1 h2; exact h21_e _ h2 h1
      have hsub12 : walkNbrs T1.walk u ∪ walkNbrs T2.walk u ⊆ G.neighborFinset u := by
        intro x hx; rw [Finset.mem_union] at hx
        rcases hx with h1 | h2
        · exact hsub1 h1
        · rw [SimpleGraph.mem_neighborFinset]
          exact T2.walk.adj_of_mem_edges ((mem_walkNbrs_iff _ _ _).mp h2)
      have hrem2 : (G.neighborFinset u \ (walkNbrs T1.walk u ∪ walkNbrs T2.walk u)).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub12,
            Finset.card_union_of_disjoint hdisj12_u, hcard_u, hT1_nbrs_u, hT2_nbrs_u]
        omega
      obtain ⟨x3, hx3⟩ := hrem2
      rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_union,
          mem_walkNbrs_iff, mem_walkNbrs_iff] at hx3
      obtain ⟨b3, T3, hT3_1⟩ := exists_thread_from_nbr hdeg2 (Or.inl rfl) hx3.1
      rcases T3.hb with hb3 | hb3
      · subst b3; exact Or.inr (barbell_from_cycle_at_u hG.1 huv hdegu hdegv hdeg2 T3)
      · subst b3 -- All three T1, T2, T3 go from u to v -> IsThetaGraph G!
        have hT3_path : T3.walk.IsPath := T3.hpath huv
        have hT3_f1 : s(u, T3.walk.support[1]'(by have := T3.hlen; simp [SimpleGraph.Walk.length_support]; omega)) ∉
            T1.walk.edges := by rw [hT3_1]; exact fun h => hx3.2 (Or.inl h)
        have hT3_f2 : s(u, T3.walk.support[1]'(by have := T3.hlen; simp [SimpleGraph.Walk.length_support]; omega)) ∉
            T2.walk.edges := by rw [hT3_1]; exact fun h => hx3.2 (Or.inr h)
        have ⟨h31_v, h31_e⟩ := goodThread_disjoint_of_first_edge_not_mem hdeg2 T1 T3 hT3_f1
        have ⟨h32_v, h32_e⟩ := goodThread_disjoint_of_first_edge_not_mem hdeg2 T2 T3 hT3_f2
        have hT3_nbrs_u : (walkNbrs T3.walk u).card = 1 := by
          rw [path_walkNbrs_card T3.walk hT3_path huv u]; simp [T3.walk.start_mem_support]
        have hu_cov : (walkNbrs T1.walk u).card + (walkNbrs T2.walk u).card + (walkNbrs T3.walk u).card = 3 := by
          omega
        have hv_cov : (walkNbrs T1.walk v).card + (walkNbrs T2.walk v).card + (walkNbrs T3.walk v).card = 3 := by
          rw [path_walkNbrs_card T1.walk hT1_path huv v,
              path_walkNbrs_card T2.walk hT2_path huv v,
              path_walkNbrs_card T3.walk hT3_path huv v]
          simp [T1.walk.end_mem_support, T2.walk.end_mem_support, T3.walk.end_mem_support]
        have ⟨hverts, hedges⟩ := three_threads_cover hG.1 hdegu hdegv hdeg2 T1 T2 T3
          (fun e h1 h2 => h21_e e h2 h1) (fun e h1 h3 => h31_e e h3 h1) (fun e h2 h3 => h32_e e h3 h2)
          hu_cov hv_cov (Or.inl T1.walk.start_mem_support)
        left
        refine ⟨u, v, T1.walk, T2.walk, T3.walk, ?_, hverts, hedges⟩
        exact ⟨huv, hT1_path, hT2_path, hT3_path,
          fun w h1 h2 => h21_v w h2 h1,
          fun w h1 h3 => h31_v w h3 h1,
          fun w h2 h3 => h32_v w h3 h2,
          fun e h1 h2 => h21_e e h2 h1,
          fun e h1 h3 => h31_e e h3 h1,
          fun e h2 h3 => h32_e e h3 h2⟩


/-! ### Part 4: Surviving single shocks and `lemma_structure` -/

private noncomputable def survivingShocks {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Finset (Sym2 (Fin n))) :=
  (shocks2 G).filter fun S => (G.deleteEdges (S : Set (Sym2 (Fin n)))).Connected

private lemma c1_eq_card_survivingShocks {n : ℕ} (G : SimpleGraph (Fin n)) :
    c1 G = (survivingShocks G).card := by
  unfold c1 ck survivingShocks
  refine Finset.card_bij (fun A _ =>
      if h : A.Nonempty then h.choose else ∅) ?_ ?_ ?_
  · intro A hA
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hA
    rcases Finset.card_eq_one.mp hA.1.2 with ⟨S, rfl⟩
    have hne : ({S} : Finset (Finset (Sym2 (Fin n)))).Nonempty := Finset.singleton_nonempty S
    have hch : hne.choose = S := Finset.mem_singleton.mp hne.choose_spec
    simp only [dif_pos hne, hch, Finset.mem_filter]
    refine ⟨hA.1.1 (Finset.mem_singleton_self S), ?_⟩
    have hafter : afterShocks G {S} = G.deleteEdges (S : Set (Sym2 (Fin n))) := by
      unfold afterShocks
      simp
    rw [hafter] at hA
    exact hA.2
  · intro A1 hA1 A2 hA2 heq
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hA1 hA2
    rcases Finset.card_eq_one.mp hA1.1.2 with ⟨S1, rfl⟩
    rcases Finset.card_eq_one.mp hA2.1.2 with ⟨S2, rfl⟩
    have hne1 : ({S1} : Finset (Finset (Sym2 (Fin n)))).Nonempty := Finset.singleton_nonempty S1
    have hne2 : ({S2} : Finset (Finset (Sym2 (Fin n)))).Nonempty := Finset.singleton_nonempty S2
    have hch1 : hne1.choose = S1 := Finset.mem_singleton.mp hne1.choose_spec
    have hch2 : hne2.choose = S2 := Finset.mem_singleton.mp hne2.choose_spec
    simp only [dif_pos hne1, dif_pos hne2, hch1, hch2] at heq
    rw [heq]
  · intro S hS
    simp only [Finset.mem_filter] at hS
    refine ⟨{S}, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.singleton_subset_iff,
                 Finset.card_singleton, and_true]
      refine ⟨hS.1, ?_⟩
      have hafter : afterShocks G {S} = G.deleteEdges (S : Set (Sym2 (Fin n))) := by
        unfold afterShocks
        simp
      rw [hafter]
      exact hS.2
    · have hne : ({S} : Finset (Finset (Sym2 (Fin n)))).Nonempty := Finset.singleton_nonempty S
      have hch : hne.choose = S := Finset.mem_singleton.mp hne.choose_spec
      simp [hch]

private lemma shock_at_deg_two_not_connected {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    {v u w : Fin n} (hdeg : G.degree v = 2) (hu : G.Adj v u) (hw : G.Adj v w) (huw : u ≠ w) :
    ¬ (G.deleteEdges ({s(v, u), s(v, w)} : Set (Sym2 (Fin n)))).Connected := by
  intro hconn
  have hsub : ({u, w} : Finset (Fin n)) ⊆ G.neighborFinset v := by
    intro x hx
    rw [SimpleGraph.mem_neighborFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hnf : G.neighborFinset v = {u, w} := by
    apply (Finset.eq_of_subset_of_card_le hsub _).symm
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg, Finset.card_pair huw]
  obtain ⟨y, hyv⟩ : ∃ y : Fin n, y ≠ v := by
    by_cases h0 : (⟨0, by omega⟩ : Fin n) = v
    · exact ⟨⟨1, by omega⟩, by intro h; have := congrArg Fin.val (h.trans h0.symm); simp at this⟩
    · exact ⟨⟨0, by omega⟩, h0⟩
  obtain ⟨q⟩ := hconn v y
  cases q with
  | nil => exact hyv rfl
  | @cons _ z _ hadj _ =>
    rw [SimpleGraph.deleteEdges_adj] at hadj
    have hz : z ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v z).mpr hadj.1
    rw [hnf] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    apply hadj.2
    rcases hz with rfl | rfl <;> simp

private lemma theta_endpoints_deg_ge_three {n : ℕ} {G : SimpleGraph (Fin n)}
    {u v : Fin n} {P Q R : G.Walk u v} (h : ThetaPaths G P Q R) :
    3 ≤ G.degree u ∧ 3 ≤ G.degree v := by
  rcases h with ⟨huv, hP, hQ, hR, _, _, _, hePQ, hePR, heQR⟩
  have hsub : ∀ w, walkNbrs P w ∪ (walkNbrs Q w ∪ walkNbrs R w) ⊆ G.neighborFinset w := by
    intro w x hx
    rw [SimpleGraph.mem_neighborFinset]
    simp only [Finset.mem_union, mem_walkNbrs_iff] at hx
    rcases hx with h1 | h2 | h3
    · exact P.adj_of_mem_edges h1
    · exact Q.adj_of_mem_edges h2
    · exact R.adj_of_mem_edges h3
  have hd1 : ∀ w, Disjoint (walkNbrs P w) (walkNbrs Q w ∪ walkNbrs R w) := by
    intro w; rw [Finset.disjoint_left]; intro x h1 h23
    rw [mem_walkNbrs_iff] at h1; simp only [Finset.mem_union, mem_walkNbrs_iff] at h23
    rcases h23 with h2 | h3
    · exact hePQ _ h1 h2
    · exact hePR _ h1 h3
  have hd23 : ∀ w, Disjoint (walkNbrs Q w) (walkNbrs R w) := by
    intro w; rw [Finset.disjoint_left]; intro x h2 h3
    rw [mem_walkNbrs_iff] at h2 h3; exact heQR _ h2 h3
  constructor
  · have hc := Finset.card_le_card (hsub u)
    rw [Finset.card_union_of_disjoint (hd1 u), Finset.card_union_of_disjoint (hd23 u),
        SimpleGraph.card_neighborFinset_eq_degree,
        path_walkNbrs_card P hP huv u, path_walkNbrs_card Q hQ huv u, path_walkNbrs_card R hR huv u] at hc
    simp [P.start_mem_support, Q.start_mem_support, R.start_mem_support] at hc
    omega
  · have hc := Finset.card_le_card (hsub v)
    rw [Finset.card_union_of_disjoint (hd1 v), Finset.card_union_of_disjoint (hd23 v),
        SimpleGraph.card_neighborFinset_eq_degree,
        path_walkNbrs_card P hP huv v, path_walkNbrs_card Q hQ huv v, path_walkNbrs_card R hR huv v] at hc
    simp [P.end_mem_support, Q.end_mem_support, R.end_mem_support] at hc
    omega

private lemma path_internal_deg_ge_two {n : ℕ} {G : SimpleGraph (Fin n)} {a b : Fin n}
    (P : G.Walk a b) (hP : P.IsPath) (hab : a ≠ b) {w : Fin n}
    (hw : w ∈ P.support) (hwa : w ≠ a) (hwb : w ≠ b) :
    2 ≤ G.degree w := by
  have hsub : walkNbrs P w ⊆ G.neighborFinset w := by
    intro x hx; rw [SimpleGraph.mem_neighborFinset]
    exact P.adj_of_mem_edges ((mem_walkNbrs_iff _ _ _).mp hx)
  have hc := Finset.card_le_card hsub
  rw [SimpleGraph.card_neighborFinset_eq_degree, path_walkNbrs_card P hP hab w] at hc
  simp [hw, hwa, hwb] at hc
  exact hc

/-! ### Part 5: 2-core leaf pruning via `Fin.succAbove` -/

private lemma walk_pull_succAbove_aux {m : ℕ} (G : SimpleGraph (Fin (m + 1))) (v : Fin (m + 1))
    {x y : Fin (m + 1)} (q : G.Walk x y) :
    v ∉ q.support →
    ∀ (a b : Fin m), v.succAbove a = x → v.succAbove b = y →
    ∃ q' : (G.comap v.succAbove).Walk a b,
      q'.support.map v.succAbove = q.support ∧
      q'.edges.map (Sym2.map v.succAbove) = q.edges := by
  induction q with
  | nil =>
    intro _ a b ha hb
    have hab : a = b := Fin.succAbove_right_injective (ha.trans hb.symm)
    subst hab
    exact ⟨.nil, by simp [ha], rfl⟩
  | @cons x z y h q ih =>
    intro hnot a b ha hb
    subst ha
    have hzv : z ≠ v := by
      intro heq; subst heq; apply hnot
      simp [SimpleGraph.Walk.support_cons, q.start_mem_support]
    obtain ⟨c, rfl⟩ := Fin.exists_succAbove_eq hzv
    have hnot' : v ∉ q.support := fun hm => hnot (by simp [SimpleGraph.Walk.support_cons, hm])
    obtain ⟨q', hsupp, hedges⟩ := ih hnot' c b rfl hb
    have h' : (G.comap v.succAbove).Adj a c := h
    refine ⟨.cons h' q', ?_, ?_⟩
    · rw [SimpleGraph.Walk.support_cons, List.map_cons, hsupp, SimpleGraph.Walk.support_cons]
    · rw [SimpleGraph.Walk.edges_cons, List.map_cons, hedges, SimpleGraph.Walk.edges_cons, Sym2.map_mk]

private lemma walk_pull_succAbove {m : ℕ} (G : SimpleGraph (Fin (m + 1))) (v : Fin (m + 1))
    {a b : Fin m} (q : G.Walk (v.succAbove a) (v.succAbove b)) (hnot : v ∉ q.support) :
    ∃ q' : (G.comap v.succAbove).Walk a b,
      q'.support.map v.succAbove = q.support ∧
      q'.edges.map (Sym2.map v.succAbove) = q.edges :=
  walk_pull_succAbove_aux G v q hnot a b rfl rfl

private lemma comap_succAbove_connected {m : ℕ} (G : SimpleGraph (Fin (m + 1))) (v : Fin (m + 1))
    (hconn : G.Connected) (hdeg1 : G.degree v = 1) :
    (G.comap v.succAbove).Connected := by
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    subst hm0
    have hdeg0 : G.degree v = 0 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have : G.neighborFinset v = ∅ := by
        ext x; simp only [SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false]
        have hxv : x = v := Fin.ext (by omega)
        subst x; exact G.loopless.irrefl v
      rw [this]; simp
    omega
  have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
  refine ⟨?_⟩
  intro a b
  by_cases hab : a = b
  · subst hab; exact SimpleGraph.Reachable.rfl
  · obtain ⟨q⟩ := hconn (v.succAbove a) (v.succAbove b)
    let p := q.toPath
    have hp : p.1.IsPath := p.2
    have hv_not : v ∉ p.1.support := by
      intro hmem
      have hne1 : v ≠ v.succAbove a := (Fin.succAbove_ne v a).symm
      have hne2 : v ≠ v.succAbove b := (Fin.succAbove_ne v b).symm
      have hne_ab : v.succAbove a ≠ v.succAbove b := fun h => hab (Fin.succAbove_right_injective h)
      have h2 := path_internal_deg_ge_two p.1 hp hne_ab hmem hne1 hne2
      omega
    obtain ⟨q', _, _⟩ := walk_pull_succAbove G v p.1 hv_not
    exact ⟨q'⟩

private lemma comap_succAbove_edge_card {m : ℕ} (G : SimpleGraph (Fin (m + 1))) (v : Fin (m + 1))
    (hdeg1 : G.degree v = 1) :
    (G.comap v.succAbove).edgeFinset.card + 1 = G.edgeFinset.card := by
  have hcard_nf : (G.neighborFinset v).card = 1 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg1]
  obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hcard_nf
  have huv : G.Adj v u := (SimpleGraph.mem_neighborFinset G v u).mp (by rw [hu_eq]; simp)
  have he0_mem : s(v, u) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr huv
  have hbij : (G.comap v.succAbove).edgeFinset.card = (G.edgeFinset.erase s(v, u)).card := by
    refine Finset.card_bij (fun e _ => Sym2.map v.succAbove e) ?_ ?_ ?_
    · intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      rw [Finset.mem_erase, SimpleGraph.mem_edgeFinset]
      induction e using Sym2.ind with
      | _ a b =>
        refine ⟨?_, he⟩
        intro heq
        rw [Sym2.map_mk, Sym2.eq_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact Fin.succAbove_ne v a h1
        · exact Fin.succAbove_ne v b h2
    · intro e1 _ e2 _ heq
      exact Sym2.map.injective Fin.succAbove_right_injective heq
    · intro e he
      rw [Finset.mem_erase, SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ x y =>
        have hxv : x ≠ v := by
          intro h; subst x
          have hy : y ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v y).mpr he.2
          rw [hu_eq, Finset.mem_singleton] at hy
          subst hy; exact he.1 rfl
        have hyv : y ≠ v := by
          intro h; subst y
          have hx : x ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v x).mpr he.2.symm
          rw [hu_eq, Finset.mem_singleton] at hx
          subst hx; exact he.1 Sym2.eq_swap
        obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hxv
        obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hyv
        exact ⟨s(a, b), SimpleGraph.mem_edgeFinset.mpr he.2, by simp⟩
  rw [hbij, Finset.card_erase_add_one he0_mem]

private lemma c1_eq_comap_succAbove {m : ℕ} (G : SimpleGraph (Fin (m + 1)))
    (v : Fin (m + 1)) (hdeg1 : G.degree v = 1) :
    c1 G = c1 (G.comap v.succAbove) := by
  have hcard_nf : (G.neighborFinset v).card = 1 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg1]
  obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hcard_nf
  have huv : G.Adj v u := (SimpleGraph.mem_neighborFinset G v u).mp (by rw [hu_eq]; simp)
  obtain ⟨u', rfl⟩ := Fin.exists_succAbove_eq huv.ne.symm
  rw [c1_eq_card_survivingShocks, c1_eq_card_survivingShocks]
  symm
  refine Finset.card_bij (fun S _ => S.image (Sym2.map v.succAbove)) ?_ ?_ ?_
  · intro S hS
    simp only [survivingShocks, Finset.mem_filter, shocks2, Finset.mem_univ, true_and] at hS ⊢
    rcases hS.1 with ⟨e, f, he, hf, hef, ⟨w, hwe, hwf⟩, rfl⟩
    have himg : ({e, f} : Finset (Sym2 (Fin m))).image (Sym2.map v.succAbove) =
        {Sym2.map v.succAbove e, Sym2.map v.succAbove f} := by
      simp [Finset.image_insert, Finset.image_singleton]
    refine ⟨?_, ?_⟩
    · refine ⟨Sym2.map v.succAbove e, Sym2.map v.succAbove f, ?_, ?_, ?_, ?_, himg⟩
      · induction e using Sym2.ind with | _ a b => exact he
      · induction f using Sym2.ind with | _ a b => exact hf
      · intro heq; exact hef (Sym2.map.injective Fin.succAbove_right_injective heq)
      · exact ⟨v.succAbove w, Sym2.mem_map.mpr ⟨w, hwe, rfl⟩, Sym2.mem_map.mpr ⟨w, hwf, rfl⟩⟩
    · have hconn' := hS.2
      have hv_adj : (G.deleteEdges (↑(({e, f} : Finset (Sym2 (Fin m))).image (Sym2.map v.succAbove)) :
          Set (Sym2 (Fin (m + 1))))).Adj v (v.succAbove u') := by
        rw [SimpleGraph.deleteEdges_adj]
        refine ⟨huv, ?_⟩
        intro hmem
        simp only [Finset.mem_coe, Finset.mem_image] at hmem
        rcases hmem with ⟨x, _, hx⟩
        induction x using Sym2.ind with
        | _ a b =>
          rw [Sym2.map_mk, Sym2.eq_iff] at hx
          rcases hx with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact Fin.succAbove_ne v a h1
          · exact Fin.succAbove_ne v b h2
      have hreach : ∀ a b : Fin m,
          (G.deleteEdges (↑(({e, f} : Finset (Sym2 (Fin m))).image (Sym2.map v.succAbove)) :
            Set (Sym2 (Fin (m + 1))))).Reachable (v.succAbove a) (v.succAbove b) := by
        intro a b
        obtain ⟨q⟩ := hconn' a b
        refine ⟨q.map ⟨v.succAbove, fun {x y} hxy => ?_⟩⟩
        rw [SimpleGraph.deleteEdges_adj] at hxy ⊢
        refine ⟨hxy.1, ?_⟩
        intro hmem
        simp only [Finset.mem_coe, Finset.mem_image] at hmem
        rcases hmem with ⟨z, hz, hz_eq⟩
        have hzs : z = s(x, y) := Sym2.map.injective Fin.succAbove_right_injective (by simpa using hz_eq)
        subst hzs
        exact hxy.2 hz
      refine ⟨fun x y => ?_⟩
      have hto_u : ∀ z : Fin (m + 1),
          (G.deleteEdges (↑(({e, f} : Finset (Sym2 (Fin m))).image (Sym2.map v.succAbove)) :
            Set (Sym2 (Fin (m + 1))))).Reachable z (v.succAbove u') := by
        intro z
        by_cases hzv : z = v
        · subst hzv; exact SimpleGraph.Adj.reachable hv_adj
        · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hzv
          exact hreach a u'
      exact (hto_u x).trans (hto_u y).symm
  · intro S1 _ S2 _ heq
    have hinj := Sym2.map.injective (f := v.succAbove) Fin.succAbove_right_injective
    ext e
    have := Finset.ext_iff.mp heq (Sym2.map v.succAbove e)
    simpa [Finset.mem_image, hinj.eq_iff] using this
  · intro T hT
    simp only [survivingShocks, Finset.mem_filter, shocks2, Finset.mem_univ, true_and] at hT
    rcases hT.1 with ⟨e, f, he, hf, hef, ⟨w, hwe, hwf⟩, rfl⟩
    have hnot_v : ∀ g ∈ ({e, f} : Finset (Sym2 (Fin (m + 1)))), v ∉ g := by
      intro g hg hvg
      have hconnT := hT.2
      obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp hvg
      have hgz : G.Adj v z := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hg
        rcases hg with rfl | rfl <;> assumption
      have hz_eq : z = v.succAbove u' := by
        have : z ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v z).mpr hgz
        rw [hu_eq, Finset.mem_singleton] at this
        exact this
      subst hz_eq
      obtain ⟨q⟩ := hconnT v (v.succAbove u')
      have hne_vu : v ≠ v.succAbove u' := (Fin.succAbove_ne v u').symm
      generalize htarget : v.succAbove u' = tgt at q hne_vu
      cases q with
      | nil => exact hne_vu rfl
      | @cons _ y _ hadj _ =>
        rw [SimpleGraph.deleteEdges_adj] at hadj
        have hy : y ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v y).mpr hadj.1
        rw [hu_eq, Finset.mem_singleton] at hy
        subst hy
        exact hadj.2 hg
    have he_nv : v ∉ e := hnot_v e (by simp)
    have hf_nv : v ∉ f := hnot_v f (by simp)
    have hpull_e : ∃ e' : Sym2 (Fin m), Sym2.map v.succAbove e' = e := by
      induction e using Sym2.ind with
      | _ x y =>
        have hxv : x ≠ v := fun h => he_nv (h ▸ Sym2.mem_mk_left _ _)
        have hyv : y ≠ v := fun h => he_nv (h ▸ Sym2.mem_mk_right _ _)
        obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hxv
        obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hyv
        exact ⟨s(a, b), by simp⟩
    have hpull_f : ∃ f' : Sym2 (Fin m), Sym2.map v.succAbove f' = f := by
      induction f using Sym2.ind with
      | _ x y =>
        have hxv : x ≠ v := fun h => hf_nv (h ▸ Sym2.mem_mk_left _ _)
        have hyv : y ≠ v := fun h => hf_nv (h ▸ Sym2.mem_mk_right _ _)
        obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hxv
        obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hyv
        exact ⟨s(a, b), by simp⟩
    obtain ⟨e', rfl⟩ := hpull_e
    obtain ⟨f', rfl⟩ := hpull_f
    have hwv : w ≠ v := fun h => he_nv (h ▸ hwe)
    obtain ⟨w', rfl⟩ := Fin.exists_succAbove_eq hwv
    refine ⟨{e', f'}, ?_, ?_⟩
    · simp only [survivingShocks, Finset.mem_filter, shocks2, Finset.mem_univ, true_and]
      refine ⟨⟨e', f', ?_, ?_, ?_, ?_, rfl⟩, ?_⟩
      · induction e' using Sym2.ind with | _ a b => exact he
      · induction f' using Sym2.ind with | _ a b => exact hf
      · intro h; exact hef (by rw [h])
      · refine ⟨w', ?_, ?_⟩
        · rw [Sym2.mem_map] at hwe
          rcases hwe with ⟨z, hz, hzw⟩
          exact (Fin.succAbove_right_injective hzw) ▸ hz
        · rw [Sym2.mem_map] at hwf
          rcases hwf with ⟨z, hz, hzw⟩
          exact (Fin.succAbove_right_injective hzw) ▸ hz
      · have hGdel_deg1 : (G.deleteEdges ({Sym2.map v.succAbove e', Sym2.map v.succAbove f'} :
            Set (Sym2 (Fin (m + 1))))).degree v = 1 := by
          have hnf : (G.deleteEdges ({Sym2.map v.succAbove e', Sym2.map v.succAbove f'} :
              Set (Sym2 (Fin (m + 1))))).neighborFinset v = {v.succAbove u'} := by
            ext x
            simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj,
                       Finset.mem_singleton]
            constructor
            · rintro ⟨hadj, _⟩
              have hx : x ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v x).mpr hadj
              rw [hu_eq, Finset.mem_singleton] at hx
              exact hx
            · rintro rfl
              refine ⟨huv, ?_⟩
              intro hmem
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
              rcases hmem with h1 | h2
              · exact he_nv (h1 ▸ Sym2.mem_mk_left _ _)
              · exact hf_nv (h2 ▸ Sym2.mem_mk_left _ _)
          rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf]; simp
        have hT2' : (G.deleteEdges ({Sym2.map v.succAbove e', Sym2.map v.succAbove f'} :
            Set (Sym2 (Fin (m + 1))))).Connected := by
          have hcoe : (↑({Sym2.map v.succAbove e', Sym2.map v.succAbove f'} : Finset (Sym2 (Fin (m + 1)))) :
              Set (Sym2 (Fin (m + 1)))) = {Sym2.map v.succAbove e', Sym2.map v.succAbove f'} := by
            ext x; simp
          rw [hcoe] at hT; exact hT.2
        have hconn_comap := comap_succAbove_connected
          (G.deleteEdges ({Sym2.map v.succAbove e', Sym2.map v.succAbove f'} :
            Set (Sym2 (Fin (m + 1))))) v hT2' (by convert hGdel_deg1)
        have hgr_eq : (G.deleteEdges ({Sym2.map v.succAbove e', Sym2.map v.succAbove f'} :
            Set (Sym2 (Fin (m + 1))))).comap v.succAbove =
            (G.comap v.succAbove).deleteEdges ({e', f'} : Set (Sym2 (Fin m))) := by
          ext a b
          simp only [SimpleGraph.comap_adj, SimpleGraph.deleteEdges_adj, Set.mem_insert_iff,
                     Set.mem_singleton_iff]
          have hinj := Sym2.map.injective (f := v.succAbove) Fin.succAbove_right_injective
          constructor
          · rintro ⟨hadj, hnot⟩
            refine ⟨hadj, ?_⟩
            rintro (rfl | rfl)
            · exact hnot (Or.inl (by simp))
            · exact hnot (Or.inr (by simp))
          · rintro ⟨hadj, hnot⟩
            refine ⟨hadj, ?_⟩
            rintro (h1 | h2)
            · exact hnot (Or.inl (hinj (by simpa using h1)))
            · exact hnot (Or.inr (hinj (by simpa using h2)))
        rw [hgr_eq] at hconn_comap
        have hcoe' : (↑({e', f'} : Finset (Sym2 (Fin m))) : Set (Sym2 (Fin m))) = {e', f'} := by
          ext x; simp
        rwa [hcoe']
    · simp [Finset.image_insert, Finset.image_singleton]

private lemma containsTheta_iff_comap_succAbove {m : ℕ} (G : SimpleGraph (Fin (m + 1)))
    (v : Fin (m + 1)) (hdeg1 : G.degree v = 1) :
    ContainsTheta G ↔ ContainsTheta (G.comap v.succAbove) := by
  constructor
  · rintro ⟨a, b, P, Q, R, hTheta⟩
    have hdeg_ab := theta_endpoints_deg_ge_three hTheta
    have hav : a ≠ v := fun h => by subst h; omega
    have hbv : b ≠ v := fun h => by subst h; omega
    obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq hav
    obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq hbv
    rcases hTheta with ⟨hab, hP, hQ, hR, hPQ, hPR, hQR, hePQ, hePR, heQR⟩
    have hv_not_P : v ∉ P.support := fun h => by
      have := path_internal_deg_ge_two P hP hab h hav.symm hbv.symm; omega
    have hv_not_Q : v ∉ Q.support := fun h => by
      have := path_internal_deg_ge_two Q hQ hab h hav.symm hbv.symm; omega
    have hv_not_R : v ∉ R.support := fun h => by
      have := path_internal_deg_ge_two R hR hab h hav.symm hbv.symm; omega
    obtain ⟨P', hPs, hPe⟩ := walk_pull_succAbove G v P hv_not_P
    obtain ⟨Q', hQs, hQe⟩ := walk_pull_succAbove G v Q hv_not_Q
    obtain ⟨R', hRs, hRe⟩ := walk_pull_succAbove G v R hv_not_R
    have hinj := Fin.succAbove_right_injective (p := v)
    have hpath_of : ∀ {x y : Fin m} {W' : (G.comap v.succAbove).Walk x y}
        {W : G.Walk (v.succAbove x) (v.succAbove y)},
        W.IsPath → W'.support.map v.succAbove = W.support → W'.IsPath := by
      intro x y W' W hW hs
      rw [SimpleGraph.Walk.isPath_def]
      exact List.Nodup.of_map v.succAbove (hs.symm ▸ hW.support_nodup)
    refine ⟨a', b', P', Q', R', ?_⟩
    refine ⟨fun h => hab (by rw [h]), hpath_of hP hPs, hpath_of hQ hQs, hpath_of hR hRs,
            ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro w hw1 hw2
      have h1 : v.succAbove w ∈ P.support := hPs ▸ List.mem_map_of_mem hw1
      have h2 : v.succAbove w ∈ Q.support := hQs ▸ List.mem_map_of_mem hw2
      rcases hPQ _ h1 h2 with h | h
      · exact Or.inl (hinj h)
      · exact Or.inr (hinj h)
    · intro w hw1 hw2
      have h1 : v.succAbove w ∈ P.support := hPs ▸ List.mem_map_of_mem hw1
      have h2 : v.succAbove w ∈ R.support := hRs ▸ List.mem_map_of_mem hw2
      rcases hPR _ h1 h2 with h | h
      · exact Or.inl (hinj h)
      · exact Or.inr (hinj h)
    · intro w hw1 hw2
      have h1 : v.succAbove w ∈ Q.support := hQs ▸ List.mem_map_of_mem hw1
      have h2 : v.succAbove w ∈ R.support := hRs ▸ List.mem_map_of_mem hw2
      rcases hQR _ h1 h2 with h | h
      · exact Or.inl (hinj h)
      · exact Or.inr (hinj h)
    · intro e h1 h2
      exact hePQ (Sym2.map v.succAbove e) (hPe ▸ List.mem_map_of_mem h1) (hQe ▸ List.mem_map_of_mem h2)
    · intro e h1 h2
      exact hePR (Sym2.map v.succAbove e) (hPe ▸ List.mem_map_of_mem h1) (hRe ▸ List.mem_map_of_mem h2)
    · intro e h1 h2
      exact heQR (Sym2.map v.succAbove e) (hQe ▸ List.mem_map_of_mem h1) (hRe ▸ List.mem_map_of_mem h2)
  · rintro ⟨a', b', P', Q', R', ⟨hab, hP, hQ, hR, hPQ, hPR, hQR, hePQ, hePR, heQR⟩⟩
    let φ : (G.comap v.succAbove) →g G := ⟨v.succAbove, fun h => h⟩
    have hinj : Function.Injective φ := Fin.succAbove_right_injective
    refine ⟨v.succAbove a', v.succAbove b', P'.map φ, Q'.map φ, R'.map φ, ?_⟩
    refine ⟨fun h => hab (hinj h),
            hP.map hinj, hQ.map hinj, hR.map hinj,
            ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro w h1 h2
      rw [SimpleGraph.Walk.support_map, List.mem_map] at h1 h2
      rcases h1 with ⟨x, hx, rfl⟩; rcases h2 with ⟨y, hy, hyx⟩
      have hxy : y = x := hinj hyx; subst hxy
      rcases hPQ y hx hy with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · intro w h1 h2
      rw [SimpleGraph.Walk.support_map, List.mem_map] at h1 h2
      rcases h1 with ⟨x, hx, rfl⟩; rcases h2 with ⟨y, hy, hyx⟩
      have hxy : y = x := hinj hyx; subst hxy
      rcases hPR y hx hy with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · intro w h1 h2
      rw [SimpleGraph.Walk.support_map, List.mem_map] at h1 h2
      rcases h1 with ⟨x, hx, rfl⟩; rcases h2 with ⟨y, hy, hyx⟩
      have hxy : y = x := hinj hyx; subst hxy
      rcases hQR y hx hy with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · intro e h1 h2
      rw [SimpleGraph.Walk.edges_map, List.mem_map] at h1 h2
      rcases h1 with ⟨e1, he1, rfl⟩; rcases h2 with ⟨e2, he2, he21⟩
      have : e2 = e1 := Sym2.map.injective hinj he21; subst this
      exact hePQ e2 he1 he2
    · intro e h1 h2
      rw [SimpleGraph.Walk.edges_map, List.mem_map] at h1 h2
      rcases h1 with ⟨e1, he1, rfl⟩; rcases h2 with ⟨e2, he2, he21⟩
      have : e2 = e1 := Sym2.map.injective hinj he21; subst this
      exact hePR e2 he1 he2
    · intro e h1 h2
      rw [SimpleGraph.Walk.edges_map, List.mem_map] at h1 h2
      rcases h1 with ⟨e1, he1, rfl⟩; rcases h2 with ⟨e2, he2, he21⟩
      have : e2 = e1 := Sym2.map.injective hinj he21; subst this
      exact heQR e2 he1 he2

/-! ### Part 6: Base cases (minimum degree ≥ 2) -/

private lemma surviving_center_ge_three {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    (hmin2 : ∀ v : Fin n, 2 ≤ G.degree v)
    (S : Finset (Sym2 (Fin n))) (hS : S ∈ survivingShocks G) :
    ∃ (v : Fin n) (s : Finset (Fin n)),
      3 ≤ G.degree v ∧ s ∈ (G.neighborFinset v).powersetCard 2 ∧
      S = s.image (fun w => s(v, w)) := by
  simp only [survivingShocks, Finset.mem_filter, shocks2, Finset.mem_univ, true_and] at hS
  rcases hS.1 with ⟨e, f, he, hf, hef, ⟨v, hve, hvf⟩, rfl⟩
  obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.mp hve
  obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hvf
  have huw : u ≠ w := fun h => hef (by rw [h])
  have hv3 : 3 ≤ G.degree v := by
    have hv2 := hmin2 v
    by_contra hlt
    have hdeg2 : G.degree v = 2 := by omega
    exact shock_at_deg_two_not_connected hn G hdeg2 he hf huw (by simpa using hS.2)
  refine ⟨v, {u, w}, hv3, ?_, ?_⟩
  · rw [Finset.mem_powersetCard]
    refine ⟨?_, Finset.card_pair huw⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> rw [SimpleGraph.mem_neighborFinset] <;> assumption
  · simp [Finset.image_insert, Finset.image_singleton]

private lemma figure_eight_case {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    (u : Fin n) (hdegu : G.degree u = 4) (hdeg2 : ∀ w, w ≠ u → G.degree w = 2) :
    c1 G ≤ 6 ∧ (c1 G = 6 ↔ ContainsTheta G) := by
  have hnot_theta : ¬ ContainsTheta G := by
    rintro ⟨a, b, P, Q, R, hTheta⟩
    have ⟨ha3, hb3⟩ := theta_endpoints_deg_ge_three hTheta
    have hau : a = u := by by_contra h; have := hdeg2 a h; omega
    have hbu : b = u := by by_contra h; have := hdeg2 b h; omega
    exact hTheta.1 (hau.trans hbu.symm)
  have hmin2 : ∀ v : Fin n, 2 ≤ G.degree v := by
    intro v
    by_cases hv : v = u
    · subst hv; omega
    · have := hdeg2 v hv; omega
  let Au : Finset (Finset (Sym2 (Fin n))) :=
    ((G.neighborFinset u).powersetCard 2).image (fun s => s.image (fun w => s(u, w)))
  have hsub : survivingShocks G ⊆ Au := by
    intro S hS
    obtain ⟨v, s, hv3, hs, rfl⟩ := surviving_center_ge_three hn G hmin2 S hS
    have hvu : v = u := by by_contra h; have := hdeg2 v h; omega
    subst hvu
    exact Finset.mem_image.mpr ⟨s, hs, rfl⟩
  have hAu_card : Au.card ≤ 6 := by
    calc Au.card ≤ ((G.neighborFinset u).powersetCard 2).card := Finset.card_image_le
      _ = (G.neighborFinset u).card.choose 2 := Finset.card_powersetCard 2 _
      _ = (4 : ℕ).choose 2 := by rw [SimpleGraph.card_neighborFinset_eq_degree, hdegu]
      _ = 6 := by decide
  have hdeg2' : ∀ w, w ≠ u → w ≠ u → G.degree w = 2 := fun w h _ => hdeg2 w h
  have hcard_u : (G.neighborFinset u).card = 4 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdegu]
  obtain ⟨x1, hx1_mem⟩ := Finset.card_pos.mp (show 0 < (G.neighborFinset u).card by omega)
  have hx1 : G.Adj u x1 := (SimpleGraph.mem_neighborFinset G u x1).mp hx1_mem
  obtain ⟨b, T, _⟩ := exists_thread_from_nbr hdeg2' (Or.inl rfl) hx1
  have hbu : b = u := by rcases T.hb with rfl | rfl <;> rfl
  subst b
  have hC : T.walk.IsCycle := T.hcyc rfl
  have hwn_card : (walkNbrs T.walk u).card = 2 := by
    rw [cycle_walkNbrs_card T.walk hC u]; simp [T.walk.start_mem_support]
  obtain ⟨y1, y2, hy12, hwn_eq⟩ := Finset.card_eq_two.mp hwn_card
  have hy1_edge : s(u, y1) ∈ T.walk.edges := (mem_walkNbrs_iff _ _ _).mp (by rw [hwn_eq]; simp)
  have hy2_edge : s(u, y2) ∈ T.walk.edges := (mem_walkNbrs_iff _ _ _).mp (by rw [hwn_eq]; simp)
  let Sbad : Finset (Sym2 (Fin n)) := ({y1, y2} : Finset (Fin n)).image (fun w => s(u, w))
  have hSbad_Au : Sbad ∈ Au := by
    refine Finset.mem_image.mpr ⟨{y1, y2}, ?_, rfl⟩
    rw [Finset.mem_powersetCard]
    refine ⟨?_, Finset.card_pair hy12⟩
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [SimpleGraph.mem_neighborFinset]
    rcases hz with rfl | rfl
    · exact T.walk.adj_of_mem_edges hy1_edge
    · exact T.walk.adj_of_mem_edges hy2_edge
  have hSbad_not : Sbad ∉ survivingShocks G := by
    intro hmem
    have hconn := (Finset.mem_filter.mp hmem).2
    have hy1_ne_u : y1 ≠ u := (T.walk.adj_of_mem_edges hy1_edge).ne.symm
    have hy1_in : y1 ∈ T.walk.support := T.walk.snd_mem_support_of_mem_edges hy1_edge
    obtain ⟨q⟩ := hconn y1 u
    have hclosed : ∀ a b, (a ∈ T.walk.support ∧ a ≠ u) →
        (G.deleteEdges (Sbad : Set (Sym2 (Fin n)))).Adj a b → (b ∈ T.walk.support ∧ b ≠ u) := by
      intro a b ⟨ha_in, ha_ne⟩ hab
      rw [SimpleGraph.deleteEdges_adj] at hab
      have he_in : s(a, b) ∈ T.walk.edges := goodThread_internal_edges hdeg2' T ha_in ha_ne ha_ne b hab.1
      have hb_in : b ∈ T.walk.support := T.walk.snd_mem_support_of_mem_edges he_in
      refine ⟨hb_in, ?_⟩
      intro hbu_eq
      subst b
      have ha_wn : a ∈ walkNbrs T.walk u := by
        rw [mem_walkNbrs_iff, Sym2.eq_swap]; exact he_in
      rw [hwn_eq] at ha_wn
      apply hab.2
      simp only [Sbad, Finset.mem_coe, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at ha_wn ⊢
      rcases ha_wn with rfl | rfl
      · exact ⟨a, Or.inl rfl, Sym2.eq_swap⟩
      · exact ⟨a, Or.inr rfl, Sym2.eq_swap⟩
    have hu_in := walk_mem_closed {x | x ∈ T.walk.support ∧ x ≠ u} hclosed q ⟨hy1_in, hy1_ne_u⟩
    exact hu_in.2 rfl
  have hstrict : (survivingShocks G).card < Au.card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨hsub, ?_⟩
    intro heq
    exact hSbad_not (heq ▸ hSbad_Au)
  rw [c1_eq_card_survivingShocks]
  refine ⟨by omega, ?_⟩
  constructor
  · intro h6; omega
  · intro hT; exact False.elim (hnot_theta hT)

private lemma walk_avoiding_edges_reach {n : ℕ} {G : SimpleGraph (Fin n)}
    (D : Set (Sym2 (Fin n))) :
    ∀ {a b : Fin n} (Q : G.Walk a b), (∀ e ∈ Q.edges, e ∉ D) →
      (G.deleteEdges D).Reachable a b
  | _, _, .nil, _ => SimpleGraph.Reachable.rfl
  | a, _, @SimpleGraph.Walk.cons _ _ _ c _ h Q, hD => by
    have h1 : (G.deleteEdges D).Adj a c := by
      rw [SimpleGraph.deleteEdges_adj]
      exact ⟨h, hD s(a, c) (by simp)⟩
    have h2 : (G.deleteEdges D).Reachable c _ :=
      walk_avoiding_edges_reach D Q (fun e he => hD e (by simp [he]))
    exact h1.reachable.trans h2

private lemma path_delete_one_edge_reach {n : ℕ} {G : SimpleGraph (Fin n)} :
    ∀ {a b : Fin n} (P : G.Walk a b), P.edges.Nodup →
      ∀ (e f : Sym2 (Fin n)), f ∉ P.edges →
      ∀ w ∈ P.support,
        (G.deleteEdges ({e, f} : Set (Sym2 (Fin n)))).Reachable w a ∨
        (G.deleteEdges ({e, f} : Set (Sym2 (Fin n)))).Reachable w b
  | a, _, .nil, _, _, _, _, w, hw => by
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
    subst hw
    exact Or.inl SimpleGraph.Reachable.rfl
  | a, b, @SimpleGraph.Walk.cons _ _ _ c _ h Q, hnd, e, f, hf, w, hw => by
    rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
    have hf_first : s(a, c) ≠ f := fun heq => hf (by simp [SimpleGraph.Walk.edges_cons, heq])
    have hf_Q : f ∉ Q.edges := fun hm => hf (by simp [SimpleGraph.Walk.edges_cons, hm])
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hwQ
    · exact Or.inl SimpleGraph.Reachable.rfl
    · by_cases he_first : s(a, c) = e
      · right
        let suf := Q.dropUntil w hwQ
        have hsuf_sub : ∀ g ∈ suf.edges, g ∈ Q.edges := fun g hg =>
          Q.edges_dropUntil_subset_edges hwQ hg
        apply walk_avoiding_edges_reach ({e, f} : Set (Sym2 (Fin n))) suf
        intro g hg hmem
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
        have hgQ := hsuf_sub g hg
        rcases hmem with rfl | rfl
        · exact hnd.1 (he_first ▸ hgQ)
        · exact hf_Q hgQ
      · have hadj : (G.deleteEdges ({e, f} : Set (Sym2 (Fin n)))).Adj a c := by
          rw [SimpleGraph.deleteEdges_adj]
          refine ⟨h, ?_⟩
          simp [he_first, hf_first]
        rcases path_delete_one_edge_reach Q hnd.2 e f hf_Q w hwQ with hwc | hwb
        · exact Or.inl (hwc.trans hadj.symm.reachable)
        · exact Or.inr hwb

private lemma theta_c1_eq_six {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    (hT : IsThetaGraph G) : c1 G = 6 := by
  have hdeg23 := degrees_of_theta G hT
  have hmin2 : ∀ w : Fin n, 2 ≤ G.degree w := by
    intro w; rcases hdeg23 w with h | h <;> omega
  rcases hT with ⟨u, v, P, Q, R, ⟨huv, hP, hQ, hR, hPQ, hPR, hQR, hePQ, hePR, heQR⟩, hverts, hedges⟩
  have hdegu : G.degree u = 3 := by
    rw [degree_of_three_walks G P Q R hePQ hePR heQR hedges u,
        path_walkNbrs_card P hP huv u, path_walkNbrs_card Q hQ huv u, path_walkNbrs_card R hR huv u]
    simp [P.start_mem_support, Q.start_mem_support, R.start_mem_support]
  have hdegv : G.degree v = 3 := by
    rw [degree_of_three_walks G P Q R hePQ hePR heQR hedges v,
        path_walkNbrs_card P hP huv v, path_walkNbrs_card Q hQ huv v, path_walkNbrs_card R hR huv v]
    simp [P.end_mem_support, Q.end_mem_support, R.end_mem_support]
  have hdeg2 : ∀ w, w ≠ u → w ≠ v → G.degree w = 2 := by
    intro w hwu hwv
    rw [degree_of_three_walks G P Q R hePQ hePR heQR hedges w,
        path_walkNbrs_card P hP huv w, path_walkNbrs_card Q hQ huv w, path_walkNbrs_card R hR huv w]
    rcases hverts w with hwP | hwQ | hwR
    · have hwQ : w ∉ Q.support := fun h => by rcases hPQ w hwP h with rfl | rfl <;> contradiction
      have hwR : w ∉ R.support := fun h => by rcases hPR w hwP h with rfl | rfl <;> contradiction
      simp [hwP, hwQ, hwR, hwu, hwv]
    · have hwP : w ∉ P.support := fun h => by rcases hPQ w h hwQ with rfl | rfl <;> contradiction
      have hwR : w ∉ R.support := fun h => by rcases hQR w hwQ h with rfl | rfl <;> contradiction
      simp [hwP, hwQ, hwR, hwu, hwv]
    · have hwP : w ∉ P.support := fun h => by rcases hPR w h hwR with rfl | rfl <;> contradiction
      have hwQ : w ∉ Q.support := fun h => by rcases hQR w h hwR with rfl | rfl <;> contradiction
      simp [hwP, hwQ, hwR, hwu, hwv]
  let Au : Finset (Finset (Sym2 (Fin n))) :=
    ((G.neighborFinset u).powersetCard 2).image (fun s => s.image (fun w => s(u, w)))
  let Av : Finset (Finset (Sym2 (Fin n))) :=
    ((G.neighborFinset v).powersetCard 2).image (fun s => s.image (fun w => s(v, w)))
  -- Show survivingShocks G = Au ∪ Av
  have hsurv_pair : ∀ (e f : Sym2 (Fin n)),
      ((e ∈ P.edges ∧ f ∈ Q.edges) ∨ (e ∈ P.edges ∧ f ∈ R.edges) ∨ (e ∈ Q.edges ∧ f ∈ R.edges) ∨
       (f ∈ P.edges ∧ e ∈ Q.edges) ∨ (f ∈ P.edges ∧ e ∈ R.edges) ∨ (f ∈ Q.edges ∧ e ∈ R.edges)) →
      (G.deleteEdges ({e, f} : Set (Sym2 (Fin n)))).Connected := by
    have hcase : ∀ {A B C : G.Walk u v},
        A.IsPath → B.IsPath → C.IsPath →
        (∀ w : Fin n, w ∈ A.support ∨ w ∈ B.support ∨ w ∈ C.support) →
        (∀ g, g ∈ A.edges → g ∉ B.edges) → (∀ g, g ∈ A.edges → g ∉ C.edges) →
        (∀ g, g ∈ B.edges → g ∉ C.edges) →
        ∀ (e f : Sym2 (Fin n)), e ∈ A.edges → f ∈ B.edges →
        (G.deleteEdges ({e, f} : Set (Sym2 (Fin n)))).Connected := by
      intro A B C hA hB hC hcov hAB hAC hBC e f heA hfB
      have : Nonempty (Fin n) := ⟨u⟩
      have huv_reach : (G.deleteEdges ({e, f} : Set (Sym2 (Fin n)))).Reachable u v := by
        apply walk_avoiding_edges_reach _ C
        intro g hg hmem
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
        rcases hmem with hge | hgf
        · exact hAC g (hge ▸ heA) hg
        · exact hBC g (hgf ▸ hfB) hg
      have hto_u : ∀ w : Fin n, (G.deleteEdges ({e, f} : Set (Sym2 (Fin n)))).Reachable w u := by
        intro w
        rcases hcov w with hwA | hwB | hwC
        · rcases path_delete_one_edge_reach A hA.edges_nodup e f (fun h => hAB f h hfB) w hwA with h1 | h2
          · exact h1
          · exact h2.trans huv_reach.symm
        · have hset : ({e, f} : Set (Sym2 (Fin n))) = {f, e} := Set.pair_comm e f
          rcases path_delete_one_edge_reach B hB.edges_nodup f e (fun h => hAB e heA h) w hwB with h1 | h2
          · exact hset.symm ▸ h1
          · exact (hset.symm ▸ h2).trans huv_reach.symm
        · apply walk_avoiding_edges_reach _ (C.takeUntil w hwC).reverse
          intro g hg hmem
          rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at hg
          have hgC := C.edges_takeUntil_subset_edges hwC hg
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
          rcases hmem with hge | hgf
          · exact hAC g (hge ▸ heA) hgC
          · exact hBC g (hgf ▸ hfB) hgC
      exact ⟨fun x y => (hto_u x).trans (hto_u y).symm⟩
    intro e f hdisj
    rcases hdisj with ⟨he, hf⟩ | ⟨he, hf⟩ | ⟨he, hf⟩ | ⟨hf, he⟩ | ⟨hf, he⟩ | ⟨hf, he⟩
    · exact hcase hP hQ hR hverts hePQ hePR heQR e f he hf
    · exact hcase hP hR hQ (fun w => by rcases hverts w with h | h | h <;> tauto)
        hePR hePQ (fun g h1 h2 => heQR g h2 h1) e f he hf
    · exact hcase hQ hR hP (fun w => by rcases hverts w with h | h | h <;> tauto)
        heQR (fun g h1 h2 => hePQ g h2 h1) (fun g h1 h2 => hePR g h2 h1) e f he hf
    · rw [Set.pair_comm]; exact hcase hP hQ hR hverts hePQ hePR heQR f e hf he
    · rw [Set.pair_comm]; exact hcase hP hR hQ (fun w => by rcases hverts w with h | h | h <;> tauto)
        hePR hePQ (fun g h1 h2 => heQR g h2 h1) f e hf he
    · rw [Set.pair_comm]; exact hcase hQ hR hP (fun w => by rcases hverts w with h | h | h <;> tauto)
        heQR (fun g h1 h2 => hePQ g h2 h1) (fun g h1 h2 => hePR g h2 h1) f e hf he
  have hAt_sub : ∀ (z : Fin n), (z = u ∨ z = v) →
      ∀ s ∈ (G.neighborFinset z).powersetCard 2,
        s.image (fun w => s(z, w)) ∈ survivingShocks G := by
    intro z hz s hs
    rw [Finset.mem_powersetCard] at hs
    rcases Finset.card_eq_two.mp hs.2 with ⟨x, y, hxy, rfl⟩
    have hx : G.Adj z x := (SimpleGraph.mem_neighborFinset G z x).mp (hs.1 (by simp))
    have hy : G.Adj z y := (SimpleGraph.mem_neighborFinset G z y).mp (hs.1 (by simp))
    have he_ne : s(z, x) ≠ s(z, y) := by
      intro h; rw [Sym2.eq_iff] at h
      rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hxy h2
      · exact hy.ne h1
    have hP1 : (walkNbrs P z).card = 1 := by
      rw [path_walkNbrs_card P hP huv z]
      rcases hz with rfl | rfl <;> simp [P.start_mem_support, P.end_mem_support]
    have hQ1 : (walkNbrs Q z).card = 1 := by
      rw [path_walkNbrs_card Q hQ huv z]
      rcases hz with rfl | rfl <;> simp [Q.start_mem_support, Q.end_mem_support]
    have hR1 : (walkNbrs R z).card = 1 := by
      rw [path_walkNbrs_card R hR huv z]
      rcases hz with rfl | rfl <;> simp [R.start_mem_support, R.end_mem_support]
    have hsame : ∀ (W : G.Walk u v), (walkNbrs W z).card = 1 →
        s(z, x) ∈ W.edges → s(z, y) ∈ W.edges → False := by
      intro W hW1 hWx hWy
      obtain ⟨w0, hw0⟩ := Finset.card_eq_one.mp hW1
      have hx0 : x = w0 := Finset.mem_singleton.mp (hw0 ▸ (mem_walkNbrs_iff W z x).mpr hWx)
      have hy0 : y = w0 := Finset.mem_singleton.mp (hw0 ▸ (mem_walkNbrs_iff W z y).mpr hWy)
      exact hxy (hx0.trans hy0.symm)
    have hx_in := (hedges s(z, x)).mp hx
    have hy_in := (hedges s(z, y)).mp hy
    have hdiff : (s(z, x) ∈ P.edges ∧ s(z, y) ∈ Q.edges) ∨ (s(z, x) ∈ P.edges ∧ s(z, y) ∈ R.edges) ∨
        (s(z, x) ∈ Q.edges ∧ s(z, y) ∈ R.edges) ∨ (s(z, y) ∈ P.edges ∧ s(z, x) ∈ Q.edges) ∨
        (s(z, y) ∈ P.edges ∧ s(z, x) ∈ R.edges) ∨ (s(z, y) ∈ Q.edges ∧ s(z, x) ∈ R.edges) := by
      rcases hx_in with hxP | hxQ | hxR <;> rcases hy_in with hyP | hyQ | hyR
      · exact False.elim (hsame P hP1 hxP hyP)
      · exact Or.inl ⟨hxP, hyQ⟩
      · exact Or.inr (Or.inl ⟨hxP, hyR⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hyP, hxQ⟩)))
      · exact False.elim (hsame Q hQ1 hxQ hyQ)
      · exact Or.inr (Or.inr (Or.inl ⟨hxQ, hyR⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hyP, hxR⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hyQ, hxR⟩))))
      · exact False.elim (hsame R hR1 hxR hyR)
    simp only [survivingShocks, Finset.mem_filter, shocks2, Finset.mem_univ, true_and]
    refine ⟨⟨s(z, x), s(z, y), hx, hy, he_ne, ⟨z, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩,
             by simp [Finset.image_insert, Finset.image_singleton]⟩, ?_⟩
    have himg : (↑(({x, y} : Finset (Fin n)).image (fun w => s(z, w))) : Set (Sym2 (Fin n))) =
        {s(z, x), s(z, y)} := by
      ext e; simp
    rw [himg]
    exact hsurv_pair s(z, x) s(z, y) hdiff
  have heq : survivingShocks G = Au ∪ Av := by
    ext S
    constructor
    · intro hS
      obtain ⟨z, s, hz3, hs, rfl⟩ := surviving_center_ge_three hn G hmin2 S hS
      by_cases hzu : z = u
      · subst hzu; exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s, hs, rfl⟩)
      · have hzv : z = v := by by_contra h; have := hdeg2 z hzu h; omega
        subst hzv; exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s, hs, rfl⟩)
    · intro hS
      rw [Finset.mem_union] at hS
      rcases hS with hU | hV
      · rcases Finset.mem_image.mp hU with ⟨s, hs, rfl⟩
        exact hAt_sub u (Or.inl rfl) s hs
      · rcases Finset.mem_image.mp hV with ⟨s, hs, rfl⟩
        exact hAt_sub v (Or.inr rfl) s hs
  have hdisj : Disjoint Au Av := by
    rw [Finset.disjoint_left]
    intro S hU hV
    rcases Finset.mem_image.mp hU with ⟨s1, hs1, rfl⟩
    rcases Finset.mem_image.mp hV with ⟨s2, hs2, heq⟩
    rw [Finset.mem_powersetCard] at hs1 hs2
    rcases Finset.card_eq_two.mp hs1.2 with ⟨x1, y1, hxy1, rfl⟩
    rcases Finset.card_eq_two.mp hs2.2 with ⟨x2, y2, hxy2, rfl⟩
    have hx1 : u ≠ x1 := ((SimpleGraph.mem_neighborFinset G u x1).mp (hs1.1 (by simp))).ne
    have hy1 : u ≠ y1 := ((SimpleGraph.mem_neighborFinset G u y1).mp (hs1.1 (by simp))).ne
    have hx2 : v ≠ x2 := ((SimpleGraph.mem_neighborFinset G v x2).mp (hs2.1 (by simp))).ne
    have hy2 : v ≠ y2 := ((SimpleGraph.mem_neighborFinset G v y2).mp (hs2.1 (by simp))).ne
    have heq' : ({s(u, x1), s(u, y1)} : Finset (Sym2 (Fin n))) = {s(v, x2), s(v, y2)} := by
      simpa [Finset.image_insert, Finset.image_singleton] using heq.symm
    exact huv (sym2_mem_and_ne hx1 hy1 hxy1 hx2 hy2 hxy2 heq').1
  have hcard_img : ∀ (z : Fin n), G.degree z = 3 →
      (((G.neighborFinset z).powersetCard 2).image (fun s => s.image (fun w => s(z, w)))).card = 3 := by
    intro z hdegz
    rw [Finset.card_image_of_injOn]
    · rw [Finset.card_powersetCard, SimpleGraph.card_neighborFinset_eq_degree, hdegz]; decide
    · intro s1 hs1 s2 hs2 heq
      rw [Finset.mem_coe, Finset.mem_powersetCard] at hs1 hs2
      rcases Finset.card_eq_two.mp hs1.2 with ⟨x1, y1, hxy1, rfl⟩
      rcases Finset.card_eq_two.mp hs2.2 with ⟨x2, y2, hxy2, rfl⟩
      have hx1 : z ≠ x1 := ((SimpleGraph.mem_neighborFinset G z x1).mp (hs1.1 (by simp))).ne
      have hy1 : z ≠ y1 := ((SimpleGraph.mem_neighborFinset G z y1).mp (hs1.1 (by simp))).ne
      have hx2 : z ≠ x2 := ((SimpleGraph.mem_neighborFinset G z x2).mp (hs2.1 (by simp))).ne
      have hy2 : z ≠ y2 := ((SimpleGraph.mem_neighborFinset G z y2).mp (hs2.1 (by simp))).ne
      have heq' : ({s(z, x1), s(z, y1)} : Finset (Sym2 (Fin n))) = {s(z, x2), s(z, y2)} := by
        simpa [Finset.image_insert, Finset.image_singleton] using heq
      exact (sym2_mem_and_ne hx1 hy1 hxy1 hx2 hy2 hxy2 heq').2
  rw [c1_eq_card_survivingShocks, heq, Finset.card_union_of_disjoint hdisj,
      hcard_img u hdegu, hcard_img v hdegv]

private lemma barbell_not_theta_and_c1_lt_six_strong {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    (hB : IsBarbellGraph G) : c1 G < 6 ∧ ¬ ContainsTheta G := by
  have hdeg23 := degrees_of_barbell G hB
  have hmin2 : ∀ w : Fin n, 2 ≤ G.degree w := by
    intro w; rcases hdeg23 w with h | h <;> omega
  rcases hB with ⟨a, b, C1, C2, P, hC1, hC2, hP, h12, hP1, hP2, hverts, hedges⟩
  have hab : a ≠ b := fun heq => h12 a C1.start_mem_support (heq ▸ C2.start_mem_support)
  have he12 : ∀ e, e ∈ C1.edges → e ∉ C2.edges := by
    intro e h1 h2
    induction e using Sym2.ind with
    | _ x y => exact h12 x (C1.fst_mem_support_of_mem_edges h1) (C2.fst_mem_support_of_mem_edges h2)
  have he1P : ∀ e, e ∈ C1.edges → e ∉ P.edges := by
    intro e h1 h2
    induction e using Sym2.ind with
    | _ x y =>
      have hxa := hP1 x (P.fst_mem_support_of_mem_edges h2) (C1.fst_mem_support_of_mem_edges h1)
      have hya := hP1 y (P.snd_mem_support_of_mem_edges h2) (C1.snd_mem_support_of_mem_edges h1)
      exact (C1.adj_of_mem_edges h1).ne (hxa.trans hya.symm)
  have he2P : ∀ e, e ∈ C2.edges → e ∉ P.edges := by
    intro e h1 h2
    induction e using Sym2.ind with
    | _ x y =>
      have hxb := hP2 x (P.fst_mem_support_of_mem_edges h2) (C2.fst_mem_support_of_mem_edges h1)
      have hyb := hP2 y (P.snd_mem_support_of_mem_edges h2) (C2.snd_mem_support_of_mem_edges h1)
      exact (C2.adj_of_mem_edges h1).ne (hxb.trans hyb.symm)
  have hdega : G.degree a = 3 := by
    rw [degree_of_three_walks G C1 C2 P he12 he1P he2P hedges a,
        cycle_walkNbrs_card C1 hC1 a, cycle_walkNbrs_card C2 hC2 a, path_walkNbrs_card P hP hab a]
    simp [C1.start_mem_support, h12 a C1.start_mem_support, P.start_mem_support]
  have hdegb : G.degree b = 3 := by
    rw [degree_of_three_walks G C1 C2 P he12 he1P he2P hedges b,
        cycle_walkNbrs_card C1 hC1 b, cycle_walkNbrs_card C2 hC2 b, path_walkNbrs_card P hP hab b]
    have hb1 : b ∉ C1.support := fun h => h12 b h C2.start_mem_support
    simp [hb1, C2.start_mem_support, P.end_mem_support]
  have hdeg2 : ∀ w, w ≠ a → w ≠ b → G.degree w = 2 := by
    intro w hwa hwb
    rw [degree_of_three_walks G C1 C2 P he12 he1P he2P hedges w,
        cycle_walkNbrs_card C1 hC1 w, cycle_walkNbrs_card C2 hC2 w, path_walkNbrs_card P hP hab w]
    rcases hverts w with hw1 | hw2 | hwP
    · have hw2 : w ∉ C2.support := h12 w hw1
      have hwP : w ∉ P.support := fun h => hwa (hP1 w h hw1)
      simp [hw1, hw2, hwP]
    · have hw1 : w ∉ C1.support := fun h => h12 w h hw2
      have hwP : w ∉ P.support := fun h => hwb (hP2 w h hw2)
      simp [hw1, hw2, hwP]
    · have hw1 : w ∉ C1.support := fun h => hwa (hP1 w hwP h)
      have hw2 : w ∉ C2.support := fun h => hwb (hP2 w hwP h)
      simp [hw1, hw2, hwP, hwa, hwb]
  -- ¬ ContainsTheta G: any ThetaPaths endpoints must be {a, b}, but the first edge of P separates a from b!
  have hnot_theta : ¬ ContainsTheta G := by
    rintro ⟨x, y, W1, W2, W3, hTheta⟩
    have ⟨hx3, hy3⟩ := theta_endpoints_deg_ge_three hTheta
    have hxab : x = a ∨ x = b := by
      by_contra h; push Not at h; have := hdeg2 x h.1 h.2; omega
    have hyab : y = a ∨ y = b := by
      by_contra h; push Not at h; have := hdeg2 y h.1 h.2; omega
    cases hP_eq : P with
    | nil => exact hab rfl
    | @cons _ z _ h_az Q_P =>
      rw [hP_eq] at hP hP1 hP2 hverts hedges he1P he2P
      have ha_not_QP : a ∉ Q_P.support := by
        have hnd := hP.support_nodup
        rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1
      have hsep : ∀ u1 u2, u1 ∈ C1.support → (G.deleteEdges {s(a, z)}).Adj u1 u2 → u2 ∈ C1.support := by
        intro u1 u2 hu1 hadj
        rw [SimpleGraph.deleteEdges_adj] at hadj
        have hin := (hedges s(u1, u2)).mp hadj.1
        rcases hin with h1 | h2 | h3
        · exact C1.snd_mem_support_of_mem_edges h1
        · exact False.elim (h12 u1 hu1 (C2.fst_mem_support_of_mem_edges h2))
        · rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at h3
          rcases h3 with heq | hQ
          · exact False.elim (hadj.2 heq)
          · have hu1_Q : u1 ∈ Q_P.support := Q_P.fst_mem_support_of_mem_edges hQ
            have hu1_P : u1 ∈ (SimpleGraph.Walk.cons h_az Q_P).support := by
              simp [SimpleGraph.Walk.support_cons, hu1_Q]
            have : u1 = a := hP1 u1 hu1_P hu1
            subst this
            exact False.elim (ha_not_QP hu1_Q)
      have hmust_use : ∀ (W : G.Walk x y), s(a, z) ∈ W.edges := by
        intro W
        by_contra hnot
        have hreach : (G.deleteEdges {s(a, z)}).Reachable x y :=
          walk_avoiding_edges_reach {s(a, z)} W (fun e he hmem => by
            rw [Set.mem_singleton_iff] at hmem; exact hnot (hmem ▸ he))
        have hab_reach : (G.deleteEdges {s(a, z)}).Reachable a b := by
          rcases hxab with rfl | rfl <;> rcases hyab with rfl | rfl
          · exact False.elim (hTheta.1 rfl)
          · exact hreach
          · exact hreach.symm
          · exact False.elim (hTheta.1 rfl)
        obtain ⟨q⟩ := hab_reach
        have hb_C1 : b ∈ C1.support := walk_mem_closed {w | w ∈ C1.support} hsep q C1.start_mem_support
        exact h12 b hb_C1 C2.start_mem_support
      exact hTheta.2.2.2.2.2.2.2.1 s(a, z) (hmust_use W1) (hmust_use W2)
  -- c1 G ≤ 5: every surviving shock is in Au ∪ Av (card ≤ 6), and the C1-shock at a does not survive!
  let Aa : Finset (Finset (Sym2 (Fin n))) :=
    ((G.neighborFinset a).powersetCard 2).image (fun s => s.image (fun w => s(a, w)))
  let Ab : Finset (Finset (Sym2 (Fin n))) :=
    ((G.neighborFinset b).powersetCard 2).image (fun s => s.image (fun w => s(b, w)))
  have hsub : survivingShocks G ⊆ Aa ∪ Ab := by
    intro S hS
    obtain ⟨z, s, hz3, hs, rfl⟩ := surviving_center_ge_three hn G hmin2 S hS
    by_cases hza : z = a
    · subst hza; exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s, hs, rfl⟩)
    · have hzb : z = b := by by_contra h; have := hdeg2 z hza h; omega
      subst hzb; exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s, hs, rfl⟩)
  have hAa_le : Aa.card ≤ 3 := by
    calc Aa.card ≤ ((G.neighborFinset a).powersetCard 2).card := Finset.card_image_le
      _ = (G.neighborFinset a).card.choose 2 := Finset.card_powersetCard 2 _
      _ = (3 : ℕ).choose 2 := by rw [SimpleGraph.card_neighborFinset_eq_degree, hdega]
      _ = 3 := by decide
  have hAb_le : Ab.card ≤ 3 := by
    calc Ab.card ≤ ((G.neighborFinset b).powersetCard 2).card := Finset.card_image_le
      _ = (G.neighborFinset b).card.choose 2 := Finset.card_powersetCard 2 _
      _ = (3 : ℕ).choose 2 := by rw [SimpleGraph.card_neighborFinset_eq_degree, hdegb]
      _ = 3 := by decide
  have hunion_le : (Aa ∪ Ab).card ≤ 6 := by
    have := Finset.card_union_le Aa Ab; omega
  have hwn_card : (walkNbrs C1 a).card = 2 := by
    rw [cycle_walkNbrs_card C1 hC1 a]; simp [C1.start_mem_support]
  obtain ⟨y1, y2, hy12, hwn_eq⟩ := Finset.card_eq_two.mp hwn_card
  have hy1_edge : s(a, y1) ∈ C1.edges := (mem_walkNbrs_iff _ _ _).mp (by rw [hwn_eq]; simp)
  have hy2_edge : s(a, y2) ∈ C1.edges := (mem_walkNbrs_iff _ _ _).mp (by rw [hwn_eq]; simp)
  let Sbad : Finset (Sym2 (Fin n)) := ({y1, y2} : Finset (Fin n)).image (fun w => s(a, w))
  have hSbad_in : Sbad ∈ Aa ∪ Ab := by
    apply Finset.mem_union_left
    refine Finset.mem_image.mpr ⟨{y1, y2}, ?_, rfl⟩
    rw [Finset.mem_powersetCard]
    refine ⟨?_, Finset.card_pair hy12⟩
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [SimpleGraph.mem_neighborFinset]
    rcases hz with rfl | rfl
    · exact C1.adj_of_mem_edges hy1_edge
    · exact C1.adj_of_mem_edges hy2_edge
  have hSbad_not : Sbad ∉ survivingShocks G := by
    intro hmem
    have hconn := (Finset.mem_filter.mp hmem).2
    have hy1_ne_a : y1 ≠ a := (C1.adj_of_mem_edges hy1_edge).ne.symm
    have hy1_in : y1 ∈ C1.support := C1.snd_mem_support_of_mem_edges hy1_edge
    obtain ⟨q⟩ := hconn y1 a
    have hclosed : ∀ x y, (x ∈ C1.support ∧ x ≠ a) →
        (G.deleteEdges (Sbad : Set (Sym2 (Fin n)))).Adj x y → (y ∈ C1.support ∧ y ≠ a) := by
      intro x y ⟨hx_in, hx_ne⟩ hxy
      rw [SimpleGraph.deleteEdges_adj] at hxy
      have hin := (hedges s(x, y)).mp hxy.1
      have he_in : s(x, y) ∈ C1.edges := by
        rcases hin with h1 | h2 | h3
        · exact h1
        · exact False.elim (h12 x hx_in (C2.fst_mem_support_of_mem_edges h2))
        · exact False.elim (hx_ne (hP1 x (P.fst_mem_support_of_mem_edges h3) hx_in))
      refine ⟨C1.snd_mem_support_of_mem_edges he_in, ?_⟩
      intro hya
      subst y
      have hx_wn : x ∈ walkNbrs C1 a := by
        rw [mem_walkNbrs_iff, Sym2.eq_swap]; exact he_in
      rw [hwn_eq] at hx_wn
      apply hxy.2
      simp only [Sbad, Finset.mem_coe, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hx_wn ⊢
      rcases hx_wn with rfl | rfl
      · exact ⟨x, Or.inl rfl, Sym2.eq_swap⟩
      · exact ⟨x, Or.inr rfl, Sym2.eq_swap⟩
    exact (walk_mem_closed {x | x ∈ C1.support ∧ x ≠ a} hclosed q ⟨hy1_in, hy1_ne_a⟩).2 rfl
  have hstrict : (survivingShocks G).card < (Aa ∪ Ab).card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨hsub, ?_⟩
    intro heq
    exact hSbad_not (heq ▸ hSbad_in)
  rw [c1_eq_card_survivingShocks]
  exact ⟨by omega, hnot_theta⟩

private lemma barbell_c1_lt_six {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    (hB : IsBarbellGraph G) : c1 G ≠ 6 := by
  have := (barbell_not_theta_and_c1_lt_six_strong hn G hB).1
  omega

private lemma barbell_not_theta_and_c1_lt_six {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    (hB : IsBarbellGraph G) : c1 G ≤ 6 ∧ (c1 G = 6 ↔ ContainsTheta G) := by
  have ⟨hlt, hnt⟩ := barbell_not_theta_and_c1_lt_six_strong hn G hB
  exact ⟨by omega, ⟨fun h => False.elim (by omega), fun h => False.elim (hnt h)⟩⟩

private lemma lemma_structure_ind :
    ∀ n : ℕ, ∀ (G : SimpleGraph (Fin n)), G ∈ ConnClass n (n + 1) →
      c1 G ≤ 6 ∧ (c1 G = 6 ↔ ContainsTheta G)
  | 0, G, hG => by
    exfalso
    have hcard := hG.2
    rw [edgeSet_ncard_eq] at hcard
    have h0 : G.edgeFinset = ∅ := by ext e; induction e using Sym2.ind with | _ a _ => exact a.elim0
    rw [h0] at hcard; simp at hcard
  | m + 1, G, hG => by
    have hm1 : 1 ≤ m := by
      by_contra hlt
      have hm0 : m = 0 := by omega
      subst hm0
      have hcard := hG.2
      rw [edgeSet_ncard_eq] at hcard
      have h0 : G.edgeFinset = ∅ := by
        ext e
        simp only [SimpleGraph.mem_edgeFinset, Finset.notMem_empty, iff_false]
        induction e using Sym2.ind with
        | _ a b =>
          have hab : a = b := Fin.ext (by omega)
          subst hab
          exact G.loopless.irrefl a
      rw [h0] at hcard
      simp at hcard
    by_cases hleaf : ∃ v : Fin (m + 1), G.degree v ≤ 1
    · obtain ⟨v, hv⟩ := hleaf
      have hv1 : G.degree v = 1 := by
        by_contra hne
        have hv0 : G.degree v = 0 := by omega
        obtain ⟨w, hwn⟩ : ∃ w : Fin (m + 1), w ≠ v := by
          by_cases h0 : (⟨0, by omega⟩ : Fin (m + 1)) = v
          · exact ⟨⟨1, by omega⟩, by intro h; have := congrArg Fin.val (h.trans h0.symm); simp at this⟩
          · exact ⟨⟨0, by omega⟩, h0⟩
        obtain ⟨q⟩ := hG.1 v w
        cases q with
        | nil => exact hwn rfl
        | @cons _ z _ hadj _ =>
          have hz : z ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v z).mpr hadj
          have hpos : 0 < (G.neighborFinset v).card := Finset.card_pos.mpr ⟨z, hz⟩
          rw [SimpleGraph.card_neighborFinset_eq_degree] at hpos
          omega
      have hG'_conn : (G.comap v.succAbove).Connected := comap_succAbove_connected G v hG.1 hv1
      have hG'_card : (G.comap v.succAbove).edgeSet.ncard = m + 1 := by
        rw [edgeSet_ncard_eq]
        have h1 := comap_succAbove_edge_card G v hv1
        have h2 := hG.2
        rw [edgeSet_ncard_eq] at h2
        have h3 : (G.comap v.succAbove).edgeFinset.card = m + 1 := by omega
        convert h3
      have ih := lemma_structure_ind m (G.comap v.succAbove) ⟨hG'_conn, hG'_card⟩
      rw [c1_eq_comap_succAbove G v hv1, containsTheta_iff_comap_succAbove G v hv1]
      exact ih
    · have hmin2 : ∀ v : Fin (m + 1), 2 ≤ G.degree v := by
        intro v; by_contra h; exact hleaf ⟨v, by omega⟩
      have hsum := G.sum_degrees_eq_twice_card_edges
      rw [← edgeSet_ncard_eq, hG.2] at hsum
      have hexcess : ∑ v : Fin (m + 1), (G.degree v - 2) = 2 := by
        have hadd : ∑ v : Fin (m + 1), (G.degree v - 2 + 2) = ∑ v : Fin (m + 1), G.degree v := by
          apply Finset.sum_congr rfl; intro v _; have := hmin2 v; omega
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, hsum] at hadd
        omega
      by_cases h4 : ∃ u : Fin (m + 1), G.degree u = 4
      · obtain ⟨u, hdegu⟩ := h4
        have hdeg2 : ∀ w : Fin (m + 1), w ≠ u → G.degree w = 2 := by
          intro w hwu
          have hsplit := Finset.add_sum_erase Finset.univ (fun x : Fin (m + 1) => G.degree x - 2)
            (Finset.mem_univ u)
          have hrest : ∑ x ∈ Finset.univ.erase u, (G.degree x - 2) = 0 := by omega
          have hw0 : G.degree w - 2 = 0 :=
            (Finset.sum_eq_zero_iff.mp hrest) w (Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩)
          have := hmin2 w
          omega
        exact figure_eight_case (by omega) G u hdegu hdeg2
      · have hdeg23 : ∀ v : Fin (m + 1), G.degree v = 2 ∨ G.degree v = 3 := by
          intro v
          have hle4 : G.degree v - 2 ≤ 2 := by
            have := Finset.single_le_sum (f := fun x : Fin (m + 1) => G.degree x - 2)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
            omega
          have hne4 : G.degree v ≠ 4 := fun h => h4 ⟨v, h⟩
          have hge2 := hmin2 v
          omega
        rcases forward_classification G hG hdeg23 with hTheta | hBarbell
        · have hc6 := theta_c1_eq_six (by omega) G hTheta
          have hCT : ContainsTheta G := by
            rcases hTheta with ⟨u, v, P, Q, R, hTP, _, _⟩
            exact ⟨u, v, P, Q, R, hTP⟩
          exact ⟨by omega, by simp [hc6, hCT]⟩
        · exact barbell_not_theta_and_c1_lt_six (by omega) G hBarbell


/-! ### Part 7: `rel2_bicyclic`, explicit theta graph, and `thm_theta` -/

private lemma connected_card_edgeFinset_ge {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : G.Connected) : n - 1 ≤ G.edgeFinset.card := by
  obtain ⟨T, hle, hT⟩ := hG.exists_isTree_le
  have hTcard := hT.card_edgeFinset
  rw [Fintype.card_fin] at hTcard
  have hsub : T.edgeFinset ⊆ G.edgeFinset := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he ⊢
    exact SimpleGraph.edgeSet_mono hle he
  have hle_card := Finset.card_le_card hsub
  omega

private lemma rel2_bicyclic_local {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : G ∈ ConnClass n (n + 1)) (p : ℝ) :
    relΩ (shocks2 G) G p = p ^ numShocks2 G + c1 G * (1 - p) * p ^ (numShocks2 G - 1) := by
  have hcardG : G.edgeFinset.card = n + 1 := by
    have := hG.2; rw [edgeSet_ncard_eq] at this; exact this
  have hge2_not_conn : ∀ A ∈ (shocks2 G).powerset, 2 ≤ A.card → ¬ (afterShocks G A).Connected := by
    intro A hA hcardA hconnA
    obtain ⟨S1, hS1A, S2, hS2A, hS12⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
    have hS_prop : ∀ S ∈ shocks2 G, S.card = 2 ∧ S ⊆ G.edgeFinset := by
      intro S hS
      simp only [shocks2, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      rcases hS with ⟨e, f, he, hf, hef, _, rfl⟩
      refine ⟨Finset.card_pair hef, ?_⟩
      intro x hx
      rw [SimpleGraph.mem_edgeFinset]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have ⟨hS1_c, hS1_sub⟩ := hS_prop S1 (Finset.mem_powerset.mp hA hS1A)
    have ⟨hS2_c, hS2_sub⟩ := hS_prop S2 (Finset.mem_powerset.mp hA hS2A)
    have hu_card : 3 ≤ (S1 ∪ S2).card := by
      by_contra hlt
      have hle2 : (S1 ∪ S2).card ≤ 2 := by omega
      have h1eq : S1 = S1 ∪ S2 := Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
      have h2eq : S2 = S1 ∪ S2 := Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)
      exact hS12 (h1eq.trans h2eq.symm)
    have hu_sub : S1 ∪ S2 ⊆ G.edgeFinset := Finset.union_subset hS1_sub hS2_sub
    have hdel_sub : (afterShocks G A).edgeFinset ⊆ G.edgeFinset \ (S1 ∪ S2) := by
      intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      unfold afterShocks at he
      rw [SimpleGraph.edgeSet_deleteEdges] at he
      rw [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset]
      refine ⟨he.1, ?_⟩
      intro hmem
      apply he.2
      simp only [Finset.mem_coe, Finset.mem_biUnion, id_eq]
      rw [Finset.mem_union] at hmem
      rcases hmem with h1 | h2
      · exact ⟨S1, hS1A, h1⟩
      · exact ⟨S2, hS2A, h2⟩
    have hn3 : 3 ≤ n + 1 := by
      have := Finset.card_le_card hu_sub; omega
    have hge := connected_card_edgeFinset_ge (afterShocks G A) hconnA
    have hle := Finset.card_le_card hdel_sub
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hu_sub, hcardG] at hle
    omega
  unfold relΩ numShocks2 c1 ck
  let P0 : Finset (Finset (Finset (Sym2 (Fin n)))) := {∅}
  let P1 : Finset (Finset (Finset (Sym2 (Fin n)))) := (shocks2 G).powersetCard 1
  have hsub01 : P0 ∪ P1 ⊆ (shocks2 G).powerset := by
    intro A hA
    rw [Finset.mem_union] at hA
    rcases hA with h0 | h1
    · rw [Finset.mem_singleton] at h0; subst h0; exact Finset.empty_mem_powerset _
    · exact Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp h1).1
  have hzero_outside : ∀ A ∈ (shocks2 G).powerset, A ∉ P0 ∪ P1 →
      (if (afterShocks G A).Connected then (1 - p) ^ A.card * p ^ ((shocks2 G).card - A.card) else 0) = 0 := by
    intro A hA hnot
    have hc0 : A.card ≠ 0 := by
      intro h0
      apply hnot; apply Finset.mem_union_left
      rw [Finset.mem_singleton]; exact Finset.card_eq_zero.mp h0
    have hc1 : A.card ≠ 1 := by
      intro h1
      apply hnot; apply Finset.mem_union_right
      exact Finset.mem_powersetCard.mpr ⟨Finset.mem_powerset.mp hA, h1⟩
    have hge2 : 2 ≤ A.card := by omega
    simp [hge2_not_conn A hA hge2]
  have hsub_eq :
      ∑ A ∈ (shocks2 G).powerset,
        (if (afterShocks G A).Connected then (1 - p) ^ A.card * p ^ ((shocks2 G).card - A.card) else 0) =
      ∑ A ∈ P0 ∪ P1,
        (if (afterShocks G A).Connected then (1 - p) ^ A.card * p ^ ((shocks2 G).card - A.card) else 0) :=
    (Finset.sum_subset hsub01 hzero_outside).symm
  have hdisj01 : Disjoint P0 P1 := by
    rw [Finset.disjoint_left]
    intro A h0 h1
    rw [Finset.mem_singleton] at h0; subst h0
    have := (Finset.mem_powersetCard.mp h1).2
    simp at this
  have hterm0 : ∑ A ∈ P0, (if (afterShocks G A).Connected then
      (1 - p) ^ A.card * p ^ ((shocks2 G).card - A.card) else 0) = p ^ (shocks2 G).card := by
    have hafter0 : afterShocks G ∅ = G := by unfold afterShocks; simp
    simp [P0, hafter0, hG.1]
  have hterm1 : ∑ A ∈ P1, (if (afterShocks G A).Connected then
      (1 - p) ^ A.card * p ^ ((shocks2 G).card - A.card) else 0) =
      (((shocks2 G).powersetCard 1).filter (fun A => (afterShocks G A).Connected)).card *
        (1 - p) * p ^ ((shocks2 G).card - 1) := by
    rw [← Finset.sum_filter]
    have hconst : ∀ A ∈ P1.filter (fun A => (afterShocks G A).Connected),
        (1 - p) ^ A.card * p ^ ((shocks2 G).card - A.card) =
          (1 - p) * p ^ ((shocks2 G).card - 1) := by
      intro A hA
      have hc1 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).2
      rw [hc1, pow_one]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hstep :
      ∑ A ∈ (shocks2 G).powerset,
        (if (afterShocks G A).Connected then (1 - p) ^ A.card * p ^ ((shocks2 G).card - A.card) else 0) =
      p ^ (shocks2 G).card +
        ((((shocks2 G).powersetCard 1).filter (fun A => (afterShocks G A).Connected)).card : ℝ) *
          (1 - p) * p ^ ((shocks2 G).card - 1) := by
    rw [hsub_eq, Finset.sum_union hdisj01, hterm0, hterm1]
  convert hstep

private def canonThetaDir (n : ℕ) (a b : Fin n) : Prop :=
  (a.val = 0 ∧ b.val = 1) ∨ (a.val = 0 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 1) ∨
  (a.val = 0 ∧ b.val = 3) ∨ (a.val = n - 1 ∧ b.val = 1) ∨
  (3 ≤ a.val ∧ a.val + 1 = b.val)

private def canonThetaAdj (n : ℕ) (a b : Fin n) : Prop :=
  canonThetaDir n a b ∨ canonThetaDir n b a

private def canonTheta (n : ℕ) (hn : 4 ≤ n) : SimpleGraph (Fin n) where
  Adj := canonThetaAdj n
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by
    rcases h with h | h <;>
    · unfold canonThetaDir at h
      rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega⟩

private lemma canonTheta_adj_last (n : ℕ) (hn : 4 ≤ n) (k : ℕ) (hk : 3 + k < n)
    (hlast : 3 + k = n - 1) :
    (canonTheta n hn).Adj ⟨3 + k, hk⟩ ⟨1, by omega⟩ :=
  Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hlast, rfl⟩)))))

private lemma canonTheta_adj_step (n : ℕ) (hn : 4 ≤ n) (k : ℕ) (hk : 3 + k < n)
    (hk1 : 3 + (k + 1) < n) :
    (canonTheta n hn).Adj ⟨3 + k, hk⟩ ⟨3 + (k + 1), hk1⟩ :=
  Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by dsimp; omega, by dsimp; omega⟩)))))

private def canonTailWalk (n : ℕ) (hn : 4 ≤ n) :
    ∀ k : ℕ, (hk : 3 + k < n) → (canonTheta n hn).Walk ⟨3 + k, hk⟩ ⟨1, by omega⟩
  | k, hk =>
    if hlast : 3 + k = n - 1 then
      SimpleGraph.Walk.cons (canonTheta_adj_last n hn k hk hlast) SimpleGraph.Walk.nil
    else
      SimpleGraph.Walk.cons (canonTheta_adj_step n hn k hk (by omega))
        (canonTailWalk n hn (k + 1) (by omega))
termination_by k _ => n - (3 + k)

private lemma canonTailWalk_mem_support (n : ℕ) (hn : 4 ≤ n) :
    ∀ k : ℕ, (hk : 3 + k < n) → ∀ w : Fin n,
      w ∈ (canonTailWalk n hn k hk).support ↔ (3 + k ≤ w.val ∨ w.val = 1)
  | k, hk, w => by
    have hw := w.isLt
    rw [canonTailWalk]
    split_ifs with hlast
    · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                 List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff]
      omega
    · rw [SimpleGraph.Walk.support_cons, List.mem_cons,
          canonTailWalk_mem_support n hn (k + 1) (by omega) w]
      simp only [Fin.ext_iff]
      omega
termination_by k _ => n - (3 + k)

private lemma canonTailWalk_isPath (n : ℕ) (hn : 4 ≤ n) :
    ∀ k : ℕ, (hk : 3 + k < n) → (canonTailWalk n hn k hk).IsPath
  | k, hk => by
    rw [canonTailWalk]
    split_ifs with hlast
    · apply SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil
      simp [Fin.ext_iff]; omega
    · apply SimpleGraph.Walk.IsPath.cons (canonTailWalk_isPath n hn (k + 1) (by omega))
      rw [canonTailWalk_mem_support]
      dsimp
      omega
termination_by k _ => n - (3 + k)

private lemma canonTailWalk_mem_edges (n : ℕ) (hn : 4 ≤ n) :
    ∀ k : ℕ, (hk : 3 + k < n) → ∀ (a b : Fin n),
      s(a, b) ∈ (canonTailWalk n hn k hk).edges ↔
        ((a.val = n - 1 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = n - 1) ∨
         (3 + k ≤ a.val ∧ 3 + k ≤ b.val ∧ (a.val + 1 = b.val ∨ b.val + 1 = a.val)))
  | k, hk, a, b => by
    have ha := a.isLt
    have hb := b.isLt
    rw [canonTailWalk]
    split_ifs with hlast
    · simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
                 List.mem_cons, List.not_mem_nil, or_false, Sym2.eq_iff, Fin.ext_iff]
      omega
    · rw [SimpleGraph.Walk.edges_cons, List.mem_cons,
          canonTailWalk_mem_edges n hn (k + 1) (by omega) a b]
      simp only [Sym2.eq_iff, Fin.ext_iff]
      omega
termination_by k _ => n - (3 + k)

private lemma exists_theta_in_connClass (n : ℕ) (hn : 4 ≤ n) :
    ∃ T : SimpleGraph (Fin n), T ∈ ConnClass n (n + 1) ∧ IsThetaGraph T := by
  let T := canonTheta n hn
  let u : Fin n := ⟨0, by omega⟩
  let v : Fin n := ⟨1, by omega⟩
  let w2 : Fin n := ⟨2, by omega⟩
  let w3 : Fin n := ⟨3, by omega⟩
  have h01 : T.Adj u v := Or.inl (Or.inl ⟨rfl, rfl⟩)
  have h02 : T.Adj u w2 := Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have h21 : T.Adj w2 v := Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have h03 : T.Adj u w3 := Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  let P : T.Walk u v := SimpleGraph.Walk.cons h01 SimpleGraph.Walk.nil
  let Q : T.Walk u v := SimpleGraph.Walk.cons h02 (SimpleGraph.Walk.cons h21 SimpleGraph.Walk.nil)
  let R : T.Walk u v := SimpleGraph.Walk.cons h03 (canonTailWalk n hn 0 (by omega))
  have huv : u ≠ v := by intro h; simp [u, v, Fin.ext_iff] at h
  have hP : P.IsPath := SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [u, v, Fin.ext_iff])
  have hQ : Q.IsPath := by
    apply SimpleGraph.Walk.IsPath.cons
    · apply SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil
      simp [w2, v, Fin.ext_iff]
    · simp [u, w2, v, Fin.ext_iff]
  have hR : R.IsPath := by
    apply SimpleGraph.Walk.IsPath.cons (canonTailWalk_isPath n hn 0 (by omega))
    rw [canonTailWalk_mem_support]
    simp [u]
  have hR_supp : ∀ w : Fin n, w ∈ R.support ↔ (w.val = 0 ∨ w.val = 1 ∨ 3 ≤ w.val) := by
    intro w
    simp only [R, SimpleGraph.Walk.support_cons, List.mem_cons, canonTailWalk_mem_support, u, Fin.ext_iff]
    omega
  have hP_supp : ∀ w : Fin n, w ∈ P.support ↔ (w.val = 0 ∨ w.val = 1) := by
    intro w; simp [P, u, v, Fin.ext_iff]
  have hQ_supp : ∀ w : Fin n, w ∈ Q.support ↔ (w.val = 0 ∨ w.val = 2 ∨ w.val = 1) := by
    intro w; simp [Q, u, w2, v, Fin.ext_iff]
  have hP_edges : ∀ a b : Fin n, s(a, b) ∈ P.edges ↔ (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0) := by
    intro a b; simp [P, u, v, Fin.ext_iff]
  have hQ_edges : ∀ a b : Fin n, s(a, b) ∈ Q.edges ↔
      (a.val = 0 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 0) ∨
      (a.val = 2 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 2) := by
    intro a b; simp only [Q, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false, Sym2.eq_iff, u, w2, v, Fin.ext_iff]; tauto
  have hR_edges : ∀ a b : Fin n, s(a, b) ∈ R.edges ↔
      (a.val = 0 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 0) ∨
      (a.val = n - 1 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = n - 1) ∨
      (3 ≤ a.val ∧ 3 ≤ b.val ∧ (a.val + 1 = b.val ∨ b.val + 1 = a.val)) := by
    intro a b
    simp only [R, SimpleGraph.Walk.edges_cons, List.mem_cons, canonTailWalk_mem_edges, u, w3,
               Sym2.eq_iff, Fin.ext_iff]
    omega
  have hT_edge_eq : ∀ e : Sym2 (Fin n), e ∈ T.edgeSet ↔ e ∈ P.edges ∨ e ∈ Q.edges ∨ e ∈ R.edges := by
    intro e
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeSet, hP_edges, hQ_edges, hR_edges]
      show canonThetaAdj n a b ↔ _
      unfold canonThetaAdj canonThetaDir
      constructor
      · rintro (h | h) <;> rcases h with h | h | h | h | h | h <;> omega
      · rintro (h | h | h)
        · rcases h with h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inr (Or.inl h.symm)
        · rcases h with h | h | h | h
          · exact Or.inl (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inl h.symm))
          · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h.symm)))
        · rcases h with h | h | h | h | ⟨ha3, hb3, hstep | hstep⟩
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h.symm))))
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h.symm)))))
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ha3, hstep⟩)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hb3, hstep⟩)))))
  have hTheta : IsThetaGraph T := by
    refine ⟨u, v, P, Q, R, ?_, ?_, hT_edge_eq⟩
    · refine ⟨huv, hP, hQ, hR, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro w h1 h2; rw [hP_supp] at h1; rw [hQ_supp] at h2; simp [u, v, Fin.ext_iff]; omega
      · intro w h1 h2; rw [hP_supp] at h1; rw [hR_supp] at h2; simp [u, v, Fin.ext_iff]; omega
      · intro w h1 h2; rw [hQ_supp] at h1; rw [hR_supp] at h2; simp [u, v, Fin.ext_iff]; omega
      · intro e h1 h2; induction e using Sym2.ind with | _ a b => rw [hP_edges] at h1; rw [hQ_edges] at h2; omega
      · intro e h1 h2; induction e using Sym2.ind with | _ a b => rw [hP_edges] at h1; rw [hR_edges] at h2; omega
      · intro e h1 h2; induction e using Sym2.ind with | _ a b => rw [hQ_edges] at h1; rw [hR_edges] at h2; omega
    · intro w; rw [hP_supp, hQ_supp, hR_supp]; omega
  have hTconn : T.Connected := by
    have : Nonempty (Fin n) := ⟨u⟩
    have hto_u : ∀ w : Fin n, T.Reachable w u := by
      intro w
      by_cases hw0 : w.val = 0
      · have : w = u := Fin.ext hw0; subst this; exact SimpleGraph.Reachable.rfl
      · by_cases hw1 : w.val = 1
        · have : w = v := Fin.ext hw1; subst this; exact h01.symm.reachable
        · by_cases hw2 : w.val = 2
          · have : w = w2 := Fin.ext hw2; subst this; exact h02.symm.reachable
          · have hwR : w ∈ R.support := (hR_supp w).mpr (by omega)
            exact ⟨(R.takeUntil w hwR).reverse⟩
    exact ⟨fun x y => (hto_u x).trans (hto_u y).symm⟩
  have hTcard : T.edgeSet.ncard = n + 1 := by
    rw [edgeSet_ncard_eq]
    have hsum := T.sum_degrees_eq_twice_card_edges
    have hdeg_val : ∀ w : Fin n, T.degree w = if w = u ∨ w = v then 3 else 2 := by
      intro w
      have hdeg := degree_of_three_walks T P Q R
        (fun e h1 h2 => by induction e using Sym2.ind with | _ a b => rw [hP_edges] at h1; rw [hQ_edges] at h2; omega)
        (fun e h1 h2 => by induction e using Sym2.ind with | _ a b => rw [hP_edges] at h1; rw [hR_edges] at h2; omega)
        (fun e h1 h2 => by induction e using Sym2.ind with | _ a b => rw [hQ_edges] at h1; rw [hR_edges] at h2; omega)
        hT_edge_eq
        w
      rw [hdeg, path_walkNbrs_card P hP huv w, path_walkNbrs_card Q hQ huv w, path_walkNbrs_card R hR huv w]
      by_cases hwu : w = u
      · subst hwu; simp [P.start_mem_support, Q.start_mem_support, R.start_mem_support]
      · by_cases hwv : w = v
        · subst hwv; simp [P.end_mem_support, Q.end_mem_support, R.end_mem_support]
        · have hne0 : w.val ≠ 0 := fun h => hwu (Fin.ext h)
          have hne1 : w.val ≠ 1 := fun h => hwv (Fin.ext h)
          by_cases hw2 : w.val = 2
          · simp [hwu, hwv, hP_supp, hQ_supp, hR_supp, hw2]
          · have hge3 : 3 ≤ w.val := by omega
            simp [hwu, hwv, hP_supp, hQ_supp, hR_supp, hne0, hne1, hw2, hge3]
    have hsum_eq : ∑ w : Fin n, T.degree w = 2 * n + 2 := by
      simp_rw [hdeg_val]
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
      have hfilt : (Finset.univ.filter fun w : Fin n => w = u ∨ w = v) = {u, v} := by
        ext x; simp
      have hc1 : (Finset.univ.filter fun w : Fin n => w = u ∨ w = v).card = 2 := by
        rw [hfilt, Finset.card_pair huv]
      have hc2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (fun w : Fin n => w = u ∨ w = v)
      rw [Finset.card_univ, Fintype.card_fin] at hc2
      omega
    omega
  exact ⟨T, ⟨hTconn, hTcard⟩, hTheta⟩

private lemma connClass_bicyclic_n_ge_four {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : G ∈ ConnClass n (n + 1)) : 4 ≤ n := by
  have hcard := hG.2
  rw [edgeSet_ncard_eq] at hcard
  have hle := G.card_edgeFinset_le_card_choose_two
  rw [Fintype.card_fin, hcard] at hle
  have h2 := two_mul_choose_two_local n
  have hmul : 2 * (n + 1) ≤ n * (n - 1) := by omega
  rcases n with _ | _ | _ | _ | k
  · simp at hmul
  · simp at hmul
  · simp at hmul
  · simp at hmul
  · omega

private lemma bicyclic_rel_le {n : ℕ} (H : SimpleGraph (Fin n)) (hH : H ∈ ConnClass n (n + 1))
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    relΩ (shocks2 H) H p ≤ p ^ (n + 4) + 6 * (1 - p) * p ^ (n + 3) ∧
    (relΩ (shocks2 H) H p = p ^ (n + 4) + 6 * (1 - p) * p ^ (n + 3) →
      numShocks2 H = n + 4 ∧ c1 H = 6) := by
  have hN := (hand2_degree_iff H hH).1
  have hc := (lemma_structure_ind n H hH).1
  rw [rel2_bicyclic_local H hH p]
  have hfac_H : p ^ numShocks2 H + (c1 H : ℝ) * (1 - p) * p ^ (numShocks2 H - 1) =
      p ^ (numShocks2 H - 1) * (p + (c1 H : ℝ) * (1 - p)) := by
    have hpow : p ^ numShocks2 H = p ^ (numShocks2 H - 1) * p := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [hpow]; ring
  have hfac_T : p ^ (n + 4) + 6 * (1 - p) * p ^ (n + 3) =
      p ^ (n + 3) * (p + 6 * (1 - p)) := by
    have hpow : p ^ (n + 4) = p ^ (n + 3) * p := by rw [← pow_succ]
    rw [hpow]; ring
  rw [hfac_H, hfac_T]
  have hp_pow_pos : 0 < p ^ (numShocks2 H - 1) := pow_pos hp0 _
  have hp_pow_le : p ^ (numShocks2 H - 1) ≤ p ^ (n + 3) :=
    pow_le_pow_of_le_one (le_of_lt hp0) (le_of_lt hp1) (by omega)
  have hlin_pos : 0 < p + (c1 H : ℝ) * (1 - p) := by
    have h1p : 0 < 1 - p := by linarith
    have hc0 : (0 : ℝ) ≤ (c1 H : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hlin_le : p + (c1 H : ℝ) * (1 - p) ≤ p + 6 * (1 - p) := by
    have h1p : 0 < 1 - p := by linarith
    have hc6 : (c1 H : ℝ) ≤ 6 := by exact_mod_cast hc
    nlinarith
  have hle : p ^ (numShocks2 H - 1) * (p + (c1 H : ℝ) * (1 - p)) ≤
      p ^ (n + 3) * (p + 6 * (1 - p)) :=
    mul_le_mul hp_pow_le hlin_le (le_of_lt hlin_pos) (le_of_lt (pow_pos hp0 _))
  refine ⟨hle, fun heq => ?_⟩
  constructor
  · by_contra hNne
    have hNgt : n + 3 < numShocks2 H - 1 := by omega
    have hpow_lt : p ^ (numShocks2 H - 1) < p ^ (n + 3) :=
      pow_lt_pow_right_of_lt_one₀ hp0 hp1 hNgt
    have hstrict : p ^ (numShocks2 H - 1) * (p + (c1 H : ℝ) * (1 - p)) <
        p ^ (n + 3) * (p + 6 * (1 - p)) := by nlinarith
    linarith
  · by_contra hcne
    have hclt : (c1 H : ℝ) < 6 := by exact_mod_cast (show c1 H < 6 by omega)
    have h1p : 0 < 1 - p := by linarith
    have hlin_lt : p + (c1 H : ℝ) * (1 - p) < p + 6 * (1 - p) := by nlinarith
    have hstrict : p ^ (numShocks2 H - 1) * (p + (c1 H : ℝ) * (1 - p)) <
        p ^ (n + 3) * (p + 6 * (1 - p)) := by nlinarith
    linarith

theorem solution (n : ℕ) (G : SimpleGraph (Fin n)) (hG : G ∈ ConnClass n (n + 1)) :
    UniformlyMost2Rel n (n + 1) G ↔ IsThetaGraph G := by
  have hn4 : 4 ≤ n := connClass_bicyclic_n_ge_four G hG
  constructor
  · intro hU
    obtain ⟨T, hTconn, hTtheta⟩ := exists_theta_in_connClass n hn4
    have hTN : numShocks2 T = n + 4 := (hand2_degree_iff T hTconn).2.mpr (degrees_of_theta T hTtheta)
    have hTc : c1 T = 6 := theta_c1_eq_six (by omega) T hTtheta
    have h12 : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
    have hge := hU.2 (1 / 2) h12 T hTconn
    rw [rel2_bicyclic_local T hTconn (1 / 2), hTN, hTc] at hge
    have ⟨hle, heq_imp⟩ := bicyclic_rel_le G hG (p := 1 / 2) (by norm_num) (by norm_num)
    have hge' : (1 / 2 : ℝ) ^ (n + 4) + 6 * (1 - 1 / 2) * (1 / 2 : ℝ) ^ (n + 3) ≤ relΩ (shocks2 G) G (1 / 2) := by
      simpa [show n + 4 - 1 = n + 3 by omega] using hge
    have hEq : relΩ (shocks2 G) G (1 / 2) = (1 / 2 : ℝ) ^ (n + 4) + 6 * (1 - 1 / 2) * (1 / 2 : ℝ) ^ (n + 3) :=
      le_antisymm hle hge'
    have ⟨hGN, hGc⟩ := heq_imp (by simpa using hEq)
    have hdeg23 := (hand2_degree_iff G hG).2.mp hGN
    rcases forward_classification G hG hdeg23 with hTheta | hBarbell
    · exact hTheta
    · exfalso
      exact barbell_c1_lt_six (by omega) G hBarbell hGc
  · intro hTheta
    have hGN : numShocks2 G = n + 4 := (hand2_degree_iff G hG).2.mpr (degrees_of_theta G hTheta)
    have hGc : c1 G = 6 := theta_c1_eq_six (by omega) G hTheta
    refine ⟨hG, fun p hp H hH => ?_⟩
    rw [rel2_bicyclic_local G hG p, hGN, hGc]
    have hle := (bicyclic_rel_le H hH hp.1 hp.2).1
    simpa using hle
