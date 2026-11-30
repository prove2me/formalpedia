-- Prove2me | solution 1 for Scott1982.InfoSys.subset_closure
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:11:47.083335+00:00
-- url     : https://prove2.me/submissions/2e28b979-5b95-4062-934e-d684ce674de7

import Definitions.hex_c7.hex_b6.Def_Scott1982_Proposition23
import Definitions.hex_90.hex_f9.Def_Scott1982_Factoid35

set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)
namespace Scott1982.InfoSys
theorem _root_.solution {u : Finset α} (hu : u ∈ sys.Con) :
    ↑u ⊆ (sys.closure u hu).carrier :=
  fun _ hX => sys.ent_refl hu (Finset.mem_coe.1 hX)
end Scott1982.InfoSys
