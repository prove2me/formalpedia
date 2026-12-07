-- Prove2me | solution 1 for AlgSemNondet.Main.corollary_4_3
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T18:19:20.272333+00:00
-- url     : https://prove2.me/submissions/e2a571eb-bd4a-475e-9a2d-46952d93529c

import Mathlib
import Definitions.hex_17.hex_e0.Def_AlgSemNondet_Main_TuringMachine
import Definitions.hex_0d.hex_bd.Def_AlgSemNondet_Main_relabel
import Definitions.hex_1d.hex_79.Def_AlgSemNondet_Main_IsIntrinsic

open AlgSemNondet.Main

theorem solution {Q Γ : Type*} [Fintype Q] [Fintype Γ] {B : Γ}
    (P : TuringMachine Q Γ B → List Γ → Prop) (hP : IsIntrinsic P)
    (π : Equiv.Perm Γ) (hπB : π B = B) (M : TuringMachine Q Γ B) (w : List Γ) :
    P M w ↔ P (M.relabel π) (w.map π) :=
  hP π hπB M w
