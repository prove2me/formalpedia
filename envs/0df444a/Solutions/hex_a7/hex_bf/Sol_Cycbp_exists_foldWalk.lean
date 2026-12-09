-- Prove2me | solution 1 for Cycbp.exists_foldWalk
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:49:38.97198+00:00
-- url     : https://prove2.me/submissions/deb591e1-7ae1-44da-877b-9dd9cb7f941a

import Definitions.hex_cc.hex_fd.Def_FMS1_Even_Upper_NonBip_RepSum
import Theorems.hex_ac.hex_99.Thm_Cycbp_exists_odd_walkFn
import Theorems.hex_34.hex_2f.Thm_Cycbp_MinOddWalk_rep_odd
import Theorems.hex_40.hex_59.Thm_Cycbp_MinOddWalk_rep_sum
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

namespace Cycbp

universe u

namespace ExistsFoldAux

theorem exists_minOddWalk {V : Type u} {G : SimpleGraph V} (hconn : G.Connected)
    (hnb : ¬ G.Colorable 2) (x y : V) : ∃ (L : ℕ) (u : ℕ → V), MinOddWalk G x y L u := by
  classical
  have hex : ∃ n, ∃ u : ℕ → V, Odd n ∧ WalkFn G n u ∧ u 0 = x ∧ u n = y := by
    obtain ⟨L, u, h1, h2, h3, h4⟩ := exists_odd_walkFn hconn hnb x y
    exact ⟨L, u, h1, h2, h3, h4⟩
  obtain ⟨u, h1, h2, h3, h4⟩ := Nat.find_spec hex
  exact ⟨Nat.find hex, u, ⟨h1, h2, h3, h4, fun L' u' o w s t => Nat.find_min' hex ⟨u', o, w, s, t⟩⟩⟩

end ExistsFoldAux

end Cycbp

open Cycbp
universe u

open ExistsFoldAux in
theorem solution {V : Type u} {G : SimpleGraph V} (hconn : G.Connected)
    (hnb : ¬ G.Colorable 2) {x y : V} (hxy : x ≠ y) :
    ∃ (u : ℕ → V) (L c : ℕ), FoldWalk G u L c ∧ Odd L ∧ c < L ∧ L ≤ 2 * c + 1 ∧
      ((u 0 = x ∧ u L = y) ∨ (u 0 = y ∧ u L = x)) := by
  obtain ⟨L, u, h⟩ := exists_minOddWalk hconn hnb x y
  have hL : L % 2 = 1 := Nat.odd_iff.mp h.odd
  by_cases hr : ∃ p q, p < q ∧ q ≤ L ∧ u p = u q
  · obtain ⟨p0, q0, h0, hq0, he0⟩ := hr
    have hs : (q0 - p0) % 2 = 1 := Nat.odd_iff.mp (h.rep_odd h0 hq0 he0)
    rcases le_or_gt L (p0 + q0) with hsL | hsL
    · refine ⟨u, L, (p0 + q0 - 1) / 2, ⟨h.walk, fun p q hpq hq he => ?_⟩, h.odd, by omega,
        by omega, Or.inl ⟨h.start, h.stop⟩⟩
      have := h.rep_sum hpq hq he h0 hq0 he0
      omega
    · refine ⟨fun t => u (L - t), L, (2 * L - (p0 + q0) - 1) / 2, ⟨fun t ht => ?_,
        fun p q hpq hq he => ?_⟩, h.odd, by omega, by omega, Or.inr ⟨?_, ?_⟩⟩
      · have := (h.walk (L - (t + 1)) (by omega)).symm
        rwa [show L - (t + 1) + 1 = L - t by omega] at this
      · have := h.rep_sum (p := L - q) (q := L - p) (by omega) (by omega) he.symm h0 hq0 he0
        omega
      · simpa using h.stop
      · simpa using h.start
  · refine ⟨u, L, L - 1, ⟨h.walk, fun p q hpq hq he => absurd ⟨p, q, hpq, hq, he⟩ hr⟩, h.odd,
      by omega, by omega, Or.inl ⟨h.start, h.stop⟩⟩
