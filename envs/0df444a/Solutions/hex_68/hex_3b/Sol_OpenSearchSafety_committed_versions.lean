-- Prove2me | solution 1 for OpenSearchSafety.committed_versions
-- status  : ACCEPTED   (prove)
-- author  : @pitimespi
-- created : 2026-11-01T00:56:36.463262+00:00
-- url     : https://prove2.me/submissions/920d6dea-305c-486d-a5c8-89a1e6d3030f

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
import Theorems.hex_c4.hex_42.Thm_OpenSearchSafety_one_state_per_version
import Theorems.hex_fa.hex_b5.Thm_OpenSearchSafety_reachable_inv

open OpenSearchCoordination OpenSearchSafety

/-- **A committed version is committed once.** Two committed publications with the same version have the same term
(hence, by `one_state_per_version`, they are the same publication with the same cluster state); and committed versions
increase with the term. -/
theorem solution {V : Type} (P : Params) (hP : P.InitCompatible)
    (hes : P.strategy = ElectionStrategy.DEFAULT_INSTANCE) (W : Cluster V) (hW : Reachable P W)
    (t₁ t₂ : Nat) (v₁ v₂ : Int) (h₁ : Committed W t₁ v₁) (h₂ : Committed W t₂ v₂) :
    (v₁ = v₂ → t₁ = t₂) ∧ (t₁ < t₂ → v₁ < v₂) := by
  have hinv := reachable_inv P hP hes W hW
  constructor
  · intro hv
    rcases inv_committed_comparable P hP W hinv t₁ t₂ v₁ v₂ h₁ h₂ with h | h
    · rcases inv_descends_key P W hinv _ _ _ _ h with ⟨h, -⟩ | ⟨-, h⟩
      · exact h
      · omega
    · rcases inv_descends_key P W hinv _ _ _ _ h with ⟨h, -⟩ | ⟨-, h⟩
      · exact h.symm
      · omega
  · intro ht
    obtain ⟨-, src, s, pt, pv, hs, h1, h2⟩ := inv_committed_published P W hinv t₂ v₂ h₂
    have h := inv_leader_completeness P hP W hinv t₁ v₁ h₁ src s pt pv hs (by omega)
    rw [h1, h2] at h
    rcases inv_descends_key P W hinv _ _ _ _ h with ⟨h, -⟩ | ⟨-, h⟩
    · omega
    · exact h
