-- Prove2me | solution 2 for BookProof.ChapterWeylSl2.Sl2Rep.cas_apply_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T23:55:43.680407+00:00
-- url     : https://prove2.me/submissions/165fd07a-d6ca-4c15-afd4-00e663b93f9c

-- Generated from ChapterWeylSl2.lean — theorem BookProof.ChapterWeylSl2.Sl2Rep.cas_apply_eq
import Mathlib
import Definitions.hex_c0.hex_6c.Def_ChapterWeylSl2
import Definitions.hex_c3.hex_be.Def_ChapterDoubleSlit
import Definitions.hex_0a.hex_eb.Def_ChapterGleasonPureMixed
open BookProof.ChapterDoubleSlit
open BookProof.ChapterGleasonPureMixed
open BookProof.ChapterWeylSl2
open BookProof.ChapterWeylSl2



universe u

variable {V : Type u} [AddCommGroup V] [Module ℂ V]

variable (R : Sl2Rep V)
variable {R}
variable {R : Sl2Rep V}
theorem solution {R : Sl2Rep V} (v : V) :
    R.cas v = 2 • (R.E (R.F v) + R.F (R.E v)) + R.H (R.H v) := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
