-- Prove2me | solution 1 for OpenSearchSafety.election_safety
-- status  : ACCEPTED   (prove)
-- author  : @pitimespi
-- created : 2026-11-01T00:56:04.221067+00:00
-- url     : https://prove2.me/submissions/5344c5b4-79dc-40cb-8557-ebcc97cb469d

import Definitions.hex_52.hex_e8.Def_OpenSearchSafety
import Theorems.hex_77.hex_31.Thm_OpenSearchSafety_inv_init
import Theorems.hex_5c.hex_fd.Thm_OpenSearchSafety_inv_bootstrap
import Theorems.hex_ca.hex_35.Thm_OpenSearchSafety_inv_startJoin
import Theorems.hex_10.hex_09.Thm_OpenSearchSafety_inv_join
import Theorems.hex_54.hex_f7.Thm_OpenSearchSafety_inv_clientValue
import Theorems.hex_6d.hex_26.Thm_OpenSearchSafety_inv_publish
import Theorems.hex_be.hex_d3.Thm_OpenSearchSafety_inv_respond
import Theorems.hex_e6.hex_9f.Thm_OpenSearchSafety_inv_commit
import Theorems.hex_fa.hex_ee.Thm_OpenSearchSafety_inv_restart
import Theorems.hex_34.hex_8d.Thm_OpenSearchSafety_inv_restartAny
import Theorems.hex_17.hex_ec.Thm_OpenSearchSafety_inv_descends_key
import Theorems.hex_6f.hex_15.Thm_OpenSearchSafety_inv_committed_published
import Theorems.hex_28.hex_17.Thm_OpenSearchSafety_inv_won_of_electionWon
import Theorems.hex_66.hex_10.Thm_OpenSearchSafety_inv_pub_lcc
import Theorems.hex_cc.hex_33.Thm_OpenSearchSafety_inv_leader_completeness
import Theorems.hex_fb.hex_53.Thm_OpenSearchSafety_inv_committed_comparable
import Theorems.hex_fa.hex_b5.Thm_OpenSearchSafety_reachable_inv

open OpenSearchCoordination OpenSearchSafety

/-- **Election safety.** Two nodes that hold a won election at the same moment (in the same cluster), in the same
current term, are the same node. -/
theorem solution {V : Type} (P : Params) (hP : P.InitCompatible)
    (hes : P.strategy = ElectionStrategy.DEFAULT_INSTANCE) (W : Cluster V) (hW : Reachable P W)
    (a b : NodeId) (ha : (W.node a).electionWon = true) (hb : (W.node b).electionWon = true)
    (ht : (W.node a).currentTerm = (W.node b).currentTerm) : a = b := by
  have hinv := reachable_inv P hP hes W hW
  have hb' := inv_won_of_electionWon P W hinv b hb
  rw [← ht] at hb'
  exact hinv.won_unique a b _ (inv_won_of_electionWon P W hinv a ha) hb'
