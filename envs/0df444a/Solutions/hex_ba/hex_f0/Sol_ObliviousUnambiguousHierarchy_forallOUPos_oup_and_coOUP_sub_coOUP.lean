-- Prove2me | solution 1 for ObliviousUnambiguousHierarchy.forallOUPos_oup_and_coOUP_sub_coOUP
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T17:38:18.159427+00:00
-- url     : https://prove2.me/submissions/e6546043-385e-4c05-8276-5ef7c6bc0c13

import Definitions.hex_1e.hex_9d.Def_ObliviousUnambiguousHierarchy_8TES2E
import Theorems.hex_58.hex_61.Thm_ObliviousUnambiguousHierarchy_existsOUPos_coOUP_sub_oup
import Theorems.hex_6f.hex_5c.Thm_ObliviousUnambiguousHierarchy_existsOUPos_oup_sub_oup
import Theorems.hex_3b.hex_5a.Thm_ObliviousUnambiguousHierarchy_inOUP_ext

open ObliviousUnambiguousHierarchy

theorem solution (B : VerifierBase) :
    (∀ L, ForallOUPos B (InOUP B) L → InCoOUP B L) ∧
    (∀ L, ForallOUPos B (InCoOUP B) L → InCoOUP B L) := by
  constructor
  · intro L h
    -- ForallOUPos B (InOUP B) L = ExistsOUPos B (fun M => InOUP B (¬M)) (¬L) = ExistsOUPos B (InCoOUP B) (¬L)
    exact existsOUPos_coOUP_sub_oup B h
  · intro L h
    -- ForallOUPos B (InCoOUP B) L = ExistsOUPos B (fun M => InOUP B (¬¬M)) (¬L)
    rcases h with ⟨p, M, w, hp, hp_pos, hMnn, hwlen, hcomp, hsound⟩
    have hM : InOUP B M := inOUP_ext B (fun z => Classical.not_not) hMnn
    exact existsOUPos_oup_sub_oup B ⟨p, M, w, hp, hp_pos, hM, hwlen, hcomp, hsound⟩
