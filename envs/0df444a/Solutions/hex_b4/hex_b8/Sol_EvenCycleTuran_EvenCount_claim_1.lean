-- Prove2me | solution 1 for EvenCycleTuran.EvenCount.claim_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T14:36:58.024823+00:00
-- url     : https://prove2.me/submissions/1b4b94bb-e2c4-4a1b-9c5f-37e7cdfe1e8b

import Mathlib
import Definitions.hex_05.hex_2b.Def_EvenCycleTuran_EvenCount_Setting
import Theorems.hex_06.hex_ec.Thm_EvenCycleTuran_EvenCount_theorem_2

open Finset SimpleGraph
open Fin.NatCast

namespace EvenCountClaim1

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The edges `xy` of `G` avoiding `a` with an end in `N(a)` (the paper's `E₁ ∪ E₂`). -/
def nbrGraph (G : SimpleGraph V) (a : V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ≠ a ∧ y ≠ a ∧ (G.Adj a x ∨ G.Adj a y)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.symm⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩

instance (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) : DecidableRel (nbrGraph G a).Adj :=
  fun x y => by unfold nbrGraph; infer_instance

lemma sum_le (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) :
    ∑ b ∈ univ.erase a, EvenCycleTuran.C4Count.codeg G a b ≤
      2 * #(nbrGraph G a).edgeFinset := by
  rw [← sum_degrees_eq_twice_card_edges]
  have h1 : ∀ b, EvenCycleTuran.C4Count.codeg G a b =
      ∑ u, if G.Adj a u ∧ G.Adj b u then 1 else 0 := by
    intro b
    unfold EvenCycleTuran.C4Count.codeg
    rw [Finset.sum_boole]
    congr 1
    ext u
    simp [mem_neighborFinset]
  simp_rw [h1]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro u _
  rw [Finset.sum_boole, ← card_neighborFinset_eq_degree]
  apply card_le_card
  intro b hb
  simp only [mem_filter, mem_erase, mem_univ, and_true] at hb
  rw [mem_neighborFinset]
  exact ⟨hb.2.2.symm, G.ne_of_adj hb.2.1 |>.symm, hb.1, Or.inl hb.2.1⟩

/-- A cover of the cycle edges contains two vertices `2j` apart along the cycle. -/
lemma cover_pair {m : ℕ} [NeZero m] (P : Fin m → Prop) (hP : ∀ i, P i ∨ P (i + 1)) (j : ℕ) :
    ∃ i, P i ∧ P (i + (Nat.cast (2 * j) : Fin m)) := by
  by_cases h : ∃ i, P i ∧ P (i + 1)
  · obtain ⟨i, hi, hi1⟩ := h
    rcases hP (i + (Nat.cast (2 * j) : Fin m)) with h2 | h2
    · exact ⟨i, hi, h2⟩
    · refine ⟨i + 1, hi1, ?_⟩
      convert h2 using 1
      abel
  · push Not at h
    have step : ∀ i, P i → P (i + 2) := by
      intro i hi
      have := hP (i + 1)
      rcases this with h3 | h3
      · exact absurd h3 (h i hi)
      · convert h3 using 1
        rw [add_assoc]; exact congrArg _ one_add_one_eq_two.symm
    have hall : ∀ i, P i → ∀ t : ℕ, P (i + (Nat.cast (2 * t) : Fin m)) := by
      intro i hi t
      induction t with
      | zero => simpa using hi
      | succ t ih =>
        convert step _ ih using 1
        rw [Nat.mul_succ, Nat.cast_add, ← add_assoc, Nat.cast_ofNat]
    rcases hP 0 with h0 | h0
    · exact ⟨0, h0, hall 0 h0 j⟩
    · exact ⟨_, h0, hall _ h0 j⟩

omit [Fintype V] [DecidableEq V] in
lemma free_nbrGraph (k : ℕ) (hk : 2 ≤ k) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : (cycleGraph (2 * k)).Free G) (a : V) (m : ℕ) (hm : 2 * k - 2 < m) :
    (cycleGraph m).Free (nbrGraph G a) := by
  rintro ⟨f⟩
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  set c : Fin (n + 2) → V := ⇑f
  have hc : ∀ i, (nbrGraph G a).Adj (c i) (c (i + 1)) := by
    intro i
    apply f.toHom.map_adj
    rw [cycleGraph_adj]
    right; abel
  have hca : ∀ i, c i ≠ a := fun i => (hc i).2.1
  obtain ⟨i, hi, hid⟩ := cover_pair (fun i => G.Adj a (c i))
    (fun i => (hc i).2.2.2) (k - 1)
  have hd : 2 * (k - 1) = 2 * k - 2 := by omega
  rw [hd] at hid
  have : NeZero (2 * k) := ⟨by omega⟩
  set g : Fin (2 * k) → V := fun j =>
    if (j : ℕ) = 0 then a else c (i + (Nat.cast ((j : ℕ) - 1) : Fin (n + 2))) with hg
  have hcast : ∀ x y : ℕ, x < n + 2 → y < n + 2 →
      (Nat.cast x : Fin (n + 2)) = (Nat.cast y : Fin (n + 2)) → x = y := by
    intro x y hx hy hxy
    have := congrArg Fin.val hxy
    simp only [Fin.val_natCast] at this
    rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
  have ginj : Function.Injective g := by
    intro j j' hjj
    simp only [hg] at hjj
    apply Fin.ext
    have hj := j.isLt
    have hj' := j'.isLt
    split_ifs at hjj with h1 h2 h2
    · omega
    · exact absurd hjj.symm (hca _)
    · exact absurd hjj (hca _)
    · have := hcast _ _ (by omega) (by omega) (add_left_cancel (f.injective hjj))
      omega
  have gadj : ∀ j : Fin (2 * k), G.Adj (g j) (g (j + 1)) := by
    intro j
    have hj := j.isLt
    have hv : ((j + 1 : Fin (2 * k)) : ℕ) = ((j : ℕ) + 1) % (2 * k) := by
      rw [Fin.val_add]
      congr 2
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    by_cases hlast : (j : ℕ) = 2 * k - 1
    · have h0 : ((j + 1 : Fin (2 * k)) : ℕ) = 0 := by
        rw [hv, hlast, Nat.sub_add_cancel (by omega), Nat.mod_self]
      simp only [hg, h0, if_true, show (j : ℕ) ≠ 0 by omega, if_false]
      rw [hlast, show 2 * k - 1 - 1 = 2 * k - 2 by omega]
      exact hid.symm
    · have h1 : ((j + 1 : Fin (2 * k)) : ℕ) = (j : ℕ) + 1 := by
        rw [hv, Nat.mod_eq_of_lt (by omega)]
      by_cases hz : (j : ℕ) = 0
      · simp only [hg, h1, hz, if_true, show (0 : ℕ) + 1 ≠ 0 by omega, if_false]
        simpa using hi
      · simp only [hg, h1, hz, if_false, show (j : ℕ) + 1 ≠ 0 by omega]
        have := (hc (i + (Nat.cast ((j : ℕ) - 1) : Fin (n + 2)))).1
        convert this using 2
        rw [add_assoc]
        congr 1
        rw [show (j : ℕ) + 1 - 1 = ((j : ℕ) - 1) + 1 by omega]
        push_cast
        ring_nf
  apply hG
  refine ⟨⟨⟨g, fun {x y} hxy => ?_⟩, ginj⟩⟩
  rw [cycleGraph_adj'] at hxy
  rcases hxy with hxy | hxy
  · have : x = y + 1 := by
      have h1 : x - y = 1 := by
        apply Fin.ext; rw [hxy, Fin.val_one', Nat.mod_eq_of_lt (by omega)]
      rw [← h1]; abel
    subst this; exact (gadj y).symm
  · have : y = x + 1 := by
      have h1 : y - x = 1 := by
        apply Fin.ext; rw [hxy, Fin.val_one', Nat.mod_eq_of_lt (by omega)]
      rw [← h1]; abel
    subst this; exact gadj x

end EvenCountClaim1

open EvenCountClaim1 in
theorem solution (k : ℕ) (hk : 2 ≤ k) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : (cycleGraph (2 * k)).Free G) (a : V) :
    ∑ b ∈ univ.erase a, EvenCycleTuran.C4Count.codeg G a b ≤ (2 * k - 2) * Fintype.card V := by
  classical
  have h1 := sum_le G a
  set H := nbrGraph G a
  have hn : Fintype.card V = Fintype.card V := rfl
  have h2 := EvenCycleTuran.EvenCount.theorem_2 (Fintype.card V) (2 * k - 2) (by omega)
    (H.overFin hn) (fun m hm => by
      rw [← free_congr Iso.refl (H.overFinIso hn)]
      exact free_nbrGraph k hk G hG a m hm)
  have h3 : #H.edgeFinset = #(H.overFin hn).edgeFinset := by
    convert (H.overFinIso hn).card_edgeFinset_eq
  calc ∑ b ∈ univ.erase a, EvenCycleTuran.C4Count.codeg G a b ≤ 2 * #H.edgeFinset := h1
    _ = 2 * #(H.overFin hn).edgeFinset := by rw [h3]
    _ ≤ (2 * k - 2) * (Fintype.card V - 1) := h2
    _ ≤ (2 * k - 2) * Fintype.card V := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
