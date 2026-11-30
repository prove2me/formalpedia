-- Prove2me | solution 1 for MoserTardos.tableLaw_isPMF
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:38:29.410052+00:00
-- url     : https://prove2.me/submissions/cfa03069-6ac4-4300-a773-420b4c06fed7

module
public import Definitions.hex_aa.hex_d4.Def_MoserTardos_GaltonWatson
public import Definitions.hex_0e.hex_7a.Def_MoserTardos_Indep
public import Definitions.hex_4d.hex_73.Def_MoserTardos_WitnessTree

set_option autoImplicit true
@[expose] public section
public section
open MoserTardos
open Finset Pseudorandom
namespace MoserTardos
theorem _root_.solution {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] {P : ι → α → ℝ}
    (hP : IsPMF P) (L : ℕ) : IsPMF (tableLaw P L) :=
  ⟨fun e a => hP.1 e.1 a, fun e => hP.2 e.1⟩
end MoserTardos
