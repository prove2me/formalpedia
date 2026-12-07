-- Prove2me | solution 2 for NOF.Protocol.broadcast_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:07:55.8576+00:00
-- url     : https://prove2.me/submissions/2f0a7d0a-8413-4a48-b023-ba359682ffb8

module
public import Definitions.hex_41.hex_a8.Def_ChandraFurstLipton_MultidimCorners
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.ZMod.Defs
public import Definitions.hex_45.hex_00.Def_ChandraFurstLipton_NOFModel
set_option autoImplicit false
@[expose] public section
public section
open NOF
variable {ι G : Type*} {d : ℕ} [Fintype ι]
variable {F : (ZMod d → G) → Bool} {P : Protocol G d} {a : ZMod d → ZMod d → G} {v : ZMod d → G}
  {B : List Bool} {t : ℕ}
open NOF.Protocol
theorem solution (P : Protocol G d) (x : ZMod d → G) (t : ℕ) :
    broadcast P x (t + 1)
      = P.nextBit t (forget (t : ZMod d) x) (broadcast P x t) :: broadcast P x t := by 
  rfl
