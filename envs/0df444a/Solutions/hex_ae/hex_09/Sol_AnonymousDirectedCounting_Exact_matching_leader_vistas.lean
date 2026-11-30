-- Prove2me | solution 1 for AnonymousDirectedCounting.Exact.matching_leader_vistas
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:54:36.084096+00:00
-- url     : https://prove2.me/submissions/02a6ea0a-aee6-4699-8216-06a2c38a2459

import Mathlib
import Definitions.hex_ce.hex_19.Def_AnonymousDirectedCounting_Exact_HistoryTree
import Definitions.hex_1e.hex_1e.Def_ADDN_LB_02
set_option autoImplicit false
open AnonymousDirectedCounting.Exact
namespace AnonymousDirectedCounting.Exact.THM4
def fromFull : (t : ℕ) → Counting.FullHistory t → History t
  | 0, h => (h : Bool)
  | t + 1, h =>
    ((fromFull t h.1, h.2.1, h.2.2.map (fromFull t)) : History t × ℕ × Multiset (History t))
noncomputable def netOf {V : Type} [Fintype V] {n : ℕ} (e : V ≃ Fin n)
    (G : ℕ → V → V → ℕ) (leader : V → Bool) : NetworkModel n where
  arcs r i j := G r (e.symm i) (e.symm j)
  leaders := Finset.univ.filter (fun i => leader (e.symm i) = true)
theorem history_netOf {V : Type} [Fintype V] {n : ℕ} (e : V ≃ Fin n)
    (G : ℕ → V → V → ℕ) (leader : V → Bool) :
    ∀ (t : ℕ) (v : V), history (netOf e G leader) t (e v) =
      fromFull t (Counting.history G leader t v) := by
  intro t
  induction t with
  | zero =>
    intro v
    show (decide (e v ∈ (netOf e G leader).leaders) : Bool) = leader v
    simp [netOf]
  | succ t ih =>
    intro v
    show ((history (netOf e G leader) t (e v), outdegree (netOf e G leader) (t + 1) (e v),
      ∑ y : Fin n, Multiset.replicate ((netOf e G leader).arcs (t + 1) y (e v))
        (history (netOf e G leader) t y)) : History t × ℕ × Multiset (History t)) =
      ((fromFull t (Counting.history G leader t v), ∑ y, G (t + 1) v y,
        (Counting.incoming (G (t + 1)) (Counting.history G leader t) v).map (fromFull t)) :
        History t × ℕ × Multiset (History t))
    have hout : outdegree (netOf e G leader) (t + 1) (e v) = ∑ y, G (t + 1) v y := by
      unfold outdegree
      simp only [netOf, Equiv.symm_apply_apply]
      exact Equiv.sum_comp e.symm (fun y => G (t + 1) v y)
    have hin : (∑ y : Fin n, Multiset.replicate ((netOf e G leader).arcs (t + 1) y (e v))
        (history (netOf e G leader) t y)) =
        (Counting.incoming (G (t + 1)) (Counting.history G leader t) v).map (fromFull t) := by
      rw [Counting.incoming_map]
      unfold Counting.incoming
      simp only [netOf, Equiv.symm_apply_apply]
      rw [← Equiv.sum_comp e.symm
        (fun y => Multiset.replicate (G (t + 1) y v) (fromFull t (Counting.history G leader t y)))]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← ih (e.symm i), Equiv.apply_symm_apply]
      rfl
    rw [ih v, hout, hin]
theorem history_eq_of {V W : Type} [Fintype V] [Fintype W] {n m : ℕ} (e : V ≃ Fin n)
    (f : W ≃ Fin m) (G : ℕ → V → V → ℕ) (H : ℕ → W → W → ℕ) (lv : V → Bool) (lw : W → Bool)
    (t : ℕ) (v : V) (w : W) (h : Counting.history G lv t v = Counting.history H lw t w) :
    history (netOf e G lv) t (e v) = history (netOf f H lw) t (f w) := by
  rw [history_netOf, history_netOf, h]
theorem leaders_card {V : Type} [Fintype V] {n : ℕ} (e : V ≃ Fin n)
    (G : ℕ → V → V → ℕ) (leader : V → Bool) :
    (netOf e G leader).leaders.card = Counting.leaderCount leader := by
  classical
  unfold Counting.leaderCount netOf
  simp only
  refine Finset.card_bij (fun i _ => e.symm i) ?_ ?_ ?_
  · intro i hi; simpa using hi
  · intro i _ j _ h; simpa using h
  · intro v hv
    refine ⟨e v, ?_, by simp⟩
    simpa using hv
theorem mem_leaders {V : Type} [Fintype V] {n : ℕ} (e : V ≃ Fin n)
    (G : ℕ → V → V → ℕ) (leader : V → Bool) (v : V) (hv : leader v = true) :
    e v ∈ (netOf e G leader).leaders := by
  simp [netOf, hv]
theorem stronglyConnected_of {V : Type} [Fintype V] {n : ℕ} (e : V ≃ Fin n)
    (edge : V → V → ℕ)
    (h : DirectedCounting.StronglyConnected (fun u v => 0 < edge u v)) :
    StronglyConnected (fun i j => edge (e.symm i) (e.symm j)) := by
  classical
  have hc := (Counting.cutConnected_iff edge).mpr h
  intro X hX hXu
  let S : Finset V := X.map e.symm.toEmbedding
  have hS : S.Nonempty := by
    obtain ⟨x, hx⟩ := hX
    exact ⟨e.symm x, Finset.mem_map_of_mem _ hx⟩
  have hSu : S ≠ Finset.univ := by
    intro hS'
    apply hXu
    apply Finset.eq_univ_of_forall
    intro i
    have : e.symm i ∈ S := by rw [hS']; exact Finset.mem_univ _
    obtain ⟨j, hj, hji⟩ := Finset.mem_map.mp this
    simp only [Equiv.coe_toEmbedding] at hji
    rw [← e.symm.injective hji]; exact hj
  obtain ⟨u, hu, v, hv, hpos⟩ := hc S hS hSu
  have hmemS : ∀ w : V, w ∈ S ↔ e w ∈ X := by
    intro w
    constructor
    · intro hw
      obtain ⟨j, hj, hjw⟩ := Finset.mem_map.mp hw
      simp only [Equiv.coe_toEmbedding] at hjw
      rw [← hjw, Equiv.apply_symm_apply]; exact hj
    · intro hw
      have := Finset.mem_map_of_mem e.symm.toEmbedding hw
      simp only [Equiv.coe_toEmbedding, Equiv.symm_apply_apply] at this
      exact this
  have hx : e u ∈ X := (hmemS u).mp hu
  have hy : e v ∈ Finset.univ \ X := by
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    intro h; exact hv ((hmemS v).mpr h)
  calc 0 < edge (e.symm (e u)) (e.symm (e v)) := by simpa using hpos
    _ ≤ ∑ y ∈ Finset.univ \ X, edge (e.symm (e u)) (e.symm y) :=
      Finset.single_le_sum (f := fun y => edge (e.symm (e u)) (e.symm y))
        (fun _ _ => Nat.zero_le _) hy
    _ ≤ ∑ x ∈ X, ∑ y ∈ Finset.univ \ X, edge (e.symm x) (e.symm y) :=
      Finset.single_le_sum (f := fun x => ∑ y ∈ Finset.univ \ X, edge (e.symm x) (e.symm y))
        (fun _ _ => Nat.zero_le _) hx
theorem admissible_of {V : Type} [Fintype V] {n : ℕ} (e : V ≃ Fin n)
    (G : ℕ → V → V → ℕ) (leader : V → Bool) (ell : ℕ)
    (h : Counting.Admissible ell G leader) :
    Admissible (netOf e G leader) := by
  have hcard : (netOf e G leader).leaders.card = ell := by
    rw [leaders_card, h.leaders]
  have hne : (netOf e G leader).leaders.Nonempty := by
    rw [← Finset.card_pos, hcard]; exact h.positive
  refine ⟨?_, hne, ?_⟩
  · obtain ⟨i, _⟩ := hne
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  · intro r hr
    exact stronglyConnected_of e (G r) (h.connected r (by omega))
theorem looplessBounded_of {V : Type} [Fintype V] {n : ℕ} (e : V ≃ Fin n)
    (G : ℕ → V → V → ℕ) (leader : V → Bool) (ell : ℕ)
    (h : ∀ t, Counting.LowerSeveralPhases.RoundValid (G t) ell) :
    LooplessBoundedRounds (netOf e G leader) ell := by
  intro r _
  refine ⟨?_, ?_, ?_⟩
  · intro x; exact (h r).loopless _
  · intro x y; exact (h r).multiplicity _ _
  · intro x
    unfold outdegree
    simp only [netOf]
    rw [Equiv.sum_comp e.symm (fun y => G r (e.symm x) y)]
    exact (h r).degree _
end AnonymousDirectedCounting.Exact.THM4
open AnonymousDirectedCounting.Exact.THM4
theorem solution (n ell : ℕ) (hell : 2 ≤ ell) (hn : ell < n) :
    ∃ (G : NetworkModel n) (G' : NetworkModel (n + ell - 1)) (x : Fin n) (x' : Fin (n + ell - 1)),
      Admissible G ∧ Admissible G' ∧ G.leaders.card = ell ∧ G'.leaders.card = ell ∧
      x ∈ G.leaders ∧ x' ∈ G'.leaders ∧
      LooplessBoundedRounds G ell ∧ LooplessBoundedRounds G' ell ∧
      ∀ t : ℕ, t ≤ 2 * n - 3 → history G t x = history G' t x' := by
  obtain ⟨hcs, hcl, hadS, hadL, hval, hhist⟩ :=
    Counting.LowerSeveral.several_leader_common_vista n ell hell hn
  let k := ell - 2
  let g := n - ell - 1
  let e : Counting.LowerSeveralPhases.Small k g ≃ Fin n :=
    (Fintype.equivFin _).trans (finCongr hcs)
  let f : Counting.LowerSeveralPhases.Large k g ≃ Fin (n + ell - 1) :=
    (Fintype.equivFin _).trans (finCongr hcl)
  refine ⟨netOf e (Counting.LowerSeveral.smallNetwork k g) Counting.LowerSeveralRelay.leader,
    netOf f (Counting.LowerSeveral.largeNetwork k g) Counting.LowerSeveralRelay.leader,
    e (Counting.LowerSeveralPhases.smallLeader k g (Counting.LowerSeveralPhases.observer k)),
    f (Counting.LowerSeveralPhases.largeLeader k g (Counting.LowerSeveralPhases.observer k)),
    admissible_of e _ _ ell hadS, admissible_of f _ _ ell hadL, ?_, ?_, ?_, ?_,
    looplessBounded_of e _ _ ell (fun t => (hval t).1),
    looplessBounded_of f _ _ ell (fun t => (hval t).2), ?_⟩
  · rw [leaders_card]; exact hadS.leaders
  · rw [leaders_card]; exact hadL.leaders
  · exact mem_leaders e _ _ _ rfl
  · exact mem_leaders f _ _ _ rfl
  · intro t ht
    exact history_eq_of e f _ _ _ _ t _ _ (hhist t ht)
