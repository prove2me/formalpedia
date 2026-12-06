-- Prove2me | solution 1 for ssc_ham_connectivity_test
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:43.430304+00:00
-- url     : https://prove2.me/submissions/d411cc03-2834-41fb-9b8b-44ddb0710f88

import Definitions.hex_31.hex_0d.Def_SscHamDecision
import Theorems.hex_92.hex_a9.Thm_ssc_ham_flood_closure
open Ssc Ssc.HamCuts

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (e : V→V→Bool) (root : V) :
    connectTest e root=true ↔ Connected root (fun x y=>e x y=true) := by
  simp only [connectTest,decide_eq_true_eq,Finset.eq_univ_iff_forall,Connected]
  exact forall_congr' (ssc_ham_flood_closure e root)
