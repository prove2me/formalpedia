-- Prove2me | solution 1 for ssc_ham_empty_representative
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:04.037715+00:00
-- url     : https://prove2.me/submissions/602c4b45-c953-47d8-9e10-9aa1ba2d9899

import Definitions.hex_52.hex_20.Def_SscHamCompression

open Ssc Ssc.HamCuts

theorem solution {m n : ℕ} (src dst : Fin m → Fin n) (root : Fin n) (G : Finset (Fin m)) :
    BoundaryMinimum src dst root G ∅ := by
  classical
  refine ⟨⟨Finset.empty_subset _,by simp,by simp⟩,(fun _ _=>True),fun x=>.rel _ _ (Or.inr trivial),?_⟩
  intro T _ _ _ _
  simp
