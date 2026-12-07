-- Prove2me | solution 2 for Formalism.HN.PlaceDecomposition.psi_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:48:51.057095+00:00
-- url     : https://prove2.me/submissions/1e62dcae-7825-437f-ba2d-7b8fe690a274

import Definitions.hex_60.hex_4a.Def_Formalism_HarderNarasimhan_DefsPl
import Definitions.hex_f0.hex_f5.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_PlaceSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField Matrix
noncomputable section
open Formalism Formalism.HN
open Formalism.HN.PlaceDecomposition
variable {P ι : Type*} [Fintype P] [DecidableEq P] [Fintype ι]
theorem solution (v : P) (z : ι → ℂ) (p : P × ι × Fin 2) :
    psi v z p = if p.1 = v then (if p.2.2 = 0 then (z p.2.1).re else (z p.2.1).im) else 0 := by 
  rfl
