-- Prove2me | solution 1 for DynamicDiameterCore.sumFin_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T01:38:40.971715+00:00
-- url     : https://prove2.me/submissions/910fb640-fd19-4993-95d5-861070383f5b

import Definitions.hex_e5.hex_95.Def_DynamicDiameterCore_9X0R7E

open DynamicDiameterCore

theorem solution {d : Nat} (f : Fin d → Int) (h : ∀ i, 0 ≤ f i) : 0 ≤ sumFin f := by
  induction d with
  | zero => unfold sumFin; omega
  | succ d ih =>
    unfold sumFin
    have h1 := ih (fun i => f i.castSucc) (fun i => h i.castSucc)
    have h2 := h (Fin.last d)
    omega
