-- Prove2me | solution 1 for AsymptoticMMSCore.prefSum_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T21:45:53.150918+00:00
-- url     : https://prove2.me/submissions/47461180-a527-41a4-a077-f6ed946b2ed5

import Definitions.hex_ed.hex_80.Def_AsymptoticMMSCore_94RA75

open AsymptoticMMSCore

theorem solution {n : Nat} (a : Fin n → Int) (i : Fin n) :
    prefSum a (i.val + 1) - prefSum a i.val = a i := by
  have h1 : prefSum a (i.val + 1) = prefSum a i.val + a i := by
    change (if hk : i.val < n then prefSum a i.val + a ⟨i.val, hk⟩ else prefSum a i.val) = _
    simp only [i.isLt, ↓reduceDIte]
  omega
