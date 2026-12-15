-- Prove2me | solution 1 for CatalyticLib.exec_ih_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-15T21:16:44.651533+00:00
-- url     : https://prove2.me/submissions/ffa5dccf-869a-45a5-b279-608fc4f16bca

import Mathlib
import Definitions.hex_66.hex_3f.Def_CMatch_IF
import Definitions.hex_4f.hex_36.Def_CatalyticMatching_General_CatalyticSpace
import Definitions.hex_5d.hex_80.Def_CatalyticLib_Macros

open CatalyticLib CatalyticMatching.General CatalyticMatching.Impl

namespace CatalyticLibSol
variable {R : ℕ} {x : List Bool} {w : ℕ}
theorem opIh (o : Op R) {s : St R} (hs : s.ih ≤ x.length + 1) :
    (Op.sem x w o s).ih ≤ x.length + 1 := by
  cases o with
  | inc r => exact hs
  | dec r => exact hs
  | clr r => exact hs
  | mov r t => exact hs
  | add r t => exact hs
  | sub r t => exact hs
  | shl r => exact hs
  | shr r => exact hs
  | inL => exact le_trans (Nat.sub_le _ _) hs
  | inR =>
    show (if s.ih ≤ x.length then s.ih + 1 else s.ih) ≤ x.length + 1
    split
    · omega
    · exact hs
  | catL => exact hs
  | catR => exact hs
  | catW b => exact hs
  | emit b => exact hs

end CatalyticLibSol

open CatalyticLibSol in
theorem solution {R : ℕ} {x : List Bool} {w : ℕ} {P : Prog R} {s s' : St R} {t : ℕ} (h : Exec x w P s s' t) :
    s.ih ≤ x.length + 1 → s'.ih ≤ x.length + 1 := by
  induction h with
  | skip s => exact id
  | op o s => exact fun hs => opIh o hs
  | seq _ _ ih₁ ih₂ => exact fun hs => ih₂ (ih₁ hs)
  | iteT _ _ ih => exact ih
  | iteF _ _ ih => exact ih
  | loopF _ => exact id
  | loopT _ _ _ ih₁ ih₂ => exact fun hs => ih₂ (ih₁ hs)
