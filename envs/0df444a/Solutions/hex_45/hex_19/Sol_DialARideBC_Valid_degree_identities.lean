-- Prove2me | solution 1 for DialARideBC.Valid.degree_identities
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:05:46.245815+00:00
-- url     : https://prove2.me/submissions/678d0d9d-a445-4b64-b952-d64bf46c3bba

import Mathlib
import Definitions.hex_53.hex_ab.Def_DialARideBC_Valid_Model

open DialARideBC.Valid

private lemma arc_endpoints (a b : ℕ) (r : List ℕ) :
    (arcs (a :: (r ++ [b]))).map Prod.fst = a :: r ∧
    (arcs (a :: (r ++ [b]))).map Prod.snd = r ++ [b] := by
  induction r generalizing a with
  | nil => exact ⟨rfl, rfl⟩
  | cons c r ih =>
    exact ⟨congrArg (List.cons a) (ih c).1, congrArg (List.cons c) (ih c).2⟩

-- Count arcs with first endpoint v, in either orientation of the routes.
private lemma one_arc {K : Type} [Fintype K] (E : K → List (ℕ × ℕ))
    (v : ℕ) (S : Finset ℕ)
    (served : ∃! k, v ∈ (E k).map Prod.fst)
    (nd : ∀ k, ((E k).map Prod.fst).Nodup)
    (sub : ∀ k, ∀ w ∈ (E k).map Prod.snd, w ∈ S) :
    (∑ w ∈ S, ∑ k, if (v, w) ∈ E k then (1 : ℝ) else 0) = 1 := by
  obtain ⟨k, hk, hu⟩ := served
  obtain ⟨⟨u, w⟩, hw, he⟩ := List.mem_map.mp hk
  change u = v at he
  subst u
  have hwS : w ∈ S := sub k w (List.mem_map.mpr ⟨(v, w), hw, rfl⟩)
  rw [Finset.sum_comm, Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
  · rw [Finset.sum_eq_single_of_mem w hwS, if_pos hw]
    intro z _ hne
    refine if_neg fun hz => ?_
    have heq : (v, z) = (v, w) := List.inj_on_of_nodup_map (nd k) hz hw rfl
    exact hne (congrArg Prod.snd heq)
  · intro l _ hne
    refine Finset.sum_eq_zero fun z _ => if_neg fun hz => ?_
    exact hne (hu l (List.mem_map.mpr ⟨(v, z), hz, rfl⟩))

private lemma node_degrees {n : ℕ} {K : Type} [Fintype K] {I : Instance n K}
    (s : Solution I) (v : ℕ) (hv : v ∈ PD n) :
    (∑ w ∈ N n, s.x v w) = 1 ∧ (∑ w ∈ N n, s.x w v) = 1 := by
  let E := fun k => arcs (fullPath n (s.route k))
  have tails (k : K) : (E k).map Prod.fst = 0 :: s.route k :=
    (arc_endpoints 0 (2 * n + 1) (s.route k)).1
  have heads (k : K) : (E k).map Prod.snd = s.route k ++ [2 * n + 1] :=
    (arc_endpoints 0 (2 * n + 1) (s.route k)).2
  have bounds (k : K) (w : ℕ) (hw : w ∈ s.route k) : 1 ≤ w ∧ w ≤ 2 * n :=
    Finset.mem_Icc.mp (s.sub k w hw)
  have hv' : 1 ≤ v ∧ v ≤ 2 * n := Finset.mem_Icc.mp hv
  have hv0 : v ≠ 0 := by omega
  have hvend : v ≠ 2 * n + 1 := by omega
  constructor
  · apply one_arc E v (N n)
    · simpa only [tails, List.mem_cons, hv0, false_or] using s.served v hv
    · intro k
      rw [tails, List.nodup_cons]
      exact ⟨fun h => by have := bounds k 0 h; omega, s.nodup k⟩
    · intro k w hw
      rw [heads, List.mem_append, List.mem_singleton] at hw
      apply Finset.mem_range.mpr
      rcases hw with hw | rfl
      · have := bounds k w hw
        omega
      · omega
  · let R := fun k => (E k).map Prod.swap
    have rt (k : K) : (R k).map Prod.fst = s.route k ++ [2 * n + 1] := by
      unfold R
      rw [List.map_map]
      exact heads k
    have rh (k : K) : (R k).map Prod.snd = 0 :: s.route k := by
      unfold R
      rw [List.map_map]
      exact tails k
    have rev : (∑ w ∈ N n, ∑ k, if (v, w) ∈ R k then (1 : ℝ) else 0) = 1 := by
      apply one_arc
      · simpa only [rt, List.mem_append, List.mem_singleton, hvend, or_false] using s.served v hv
      · intro k
        rw [rt, List.nodup_append_comm]
        apply List.nodup_cons.mpr
        exact ⟨fun h => by have := bounds k (2 * n + 1) h; omega, s.nodup k⟩
      · intro k w hw
        rw [rh, List.mem_cons] at hw
        apply Finset.mem_range.mpr
        rcases hw with rfl | hw
        · omega
        · have := bounds k w hw
          omega
    simpa [R, List.mem_map, Prod.swap_eq_iff_eq_swap, Solution.x, Solution.xk, E] using rev

theorem solution {n : ℕ} {K : Type} [Fintype K] (I : Instance n K) (s : Solution I)
    (H : Finset ℕ) (hH : H ⊆ PD n) :
    xOut n s.x H = xIn n s.x H ∧
      2 * xset s.x H + xOut n s.x H + xIn n s.x H = 2 * (H.card : ℝ) := by
  have hN : H ⊆ N n := by
    intro v hv
    have : v ≤ 2 * n := (Finset.mem_Icc.mp (hH hv)).2
    apply Finset.mem_range.mpr
    omega
  have ho : xOut n s.x H + xset s.x H = (H.card : ℝ) := by
    unfold xOut xset
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _v ∈ H, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun v hv => ?_
        rw [Finset.sum_sdiff hN]
        exact (node_degrees s v (hH hv)).1
      _ = _ := by simp
  have hi : xIn n s.x H + xset s.x H = (H.card : ℝ) := by
    unfold xIn xset
    rw [Finset.sum_sdiff hN, Finset.sum_comm]
    calc
      _ = ∑ _v ∈ H, (1 : ℝ) :=
        Finset.sum_congr rfl fun v hv => (node_degrees s v (hH hv)).2
      _ = _ := by simp
  constructor <;> linarith only [ho, hi]
