-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.LexTriple.every_root_met_by_K
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:01:03.643352+00:00
-- url     : https://prove2.me/submissions/189d4303-08eb-4f89-8190-114fbada600b

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution {G : SimpleGraph V} (L : LexTriple G)
    {R : Finset V} (hR : R ∈ L.O) :
    ¬ Disjoint (triEdges R) (packEdges (L.A ∪ L.P)) := by
  intro hdisj
  rw [packEdges_union, Finset.disjoint_union_right] at hdisj
  have hRG : G.IsNClique 3 R := L.valid.O_pack.1 R hR
  have hRH : (G.deleteEdges (packEdges L.A : Set (Sym2 V))).IsNClique 3 R :=
    isNClique_deleteEdges_iff.mpr ⟨hRG, hdisj.1⟩
  have hP' : IsTrianglePacking (G.deleteEdges (packEdges L.A : Set (Sym2 V))) (insert R L.P) :=
    L.valid.P_pack.insert hRH hdisj.2
  have hnotmem : R ∉ L.P :=
    notMem_of_disjoint_packEdges hRG.card_eq hdisj.2
  have hQeq : Q L.O (insert R L.P) = Q L.O L.P := by
    ext T
    simp only [mem_Q_iff, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hTP, hr⟩
      · have h0 := redCount_of_mem hR
        omega
      · exact ⟨hTP, hr⟩
    · rintro ⟨hTP, hr⟩
      exact ⟨Or.inr hTP, hr⟩
  have hle := L.max_P L.O L.A (insert R L.P)
    ⟨L.valid.O_pack, L.valid.A_pack, L.valid.A_one_blue, hP'⟩ rfl rfl (by rw [hQeq])
  rw [Finset.card_insert_of_notMem hnotmem] at hle
  omega
