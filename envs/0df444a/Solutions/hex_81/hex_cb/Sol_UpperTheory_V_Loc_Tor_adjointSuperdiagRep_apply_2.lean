-- Prove2me | solution 2 for UpperTheory.V.Loc.Tor.adjointSuperdiagRep_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:11:05.195044+00:00
-- url     : https://prove2.me/submissions/76c63071-9b38-451c-8994-bafa9120d97a

import Definitions.hex_28.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsInertiaInfiniteCyclotomic
import Definitions.hex_b1.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TriDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Loc
open Formalism.BasicNotions Formalism.BasicNotions.Loc UpperTheory.V.U3 ReciprocityTheory.Gal
variable {G B : Type} [Group G] [CommRing B]
open UpperTheory.V.Loc.Tor
variable {η : G →* ℤˣ} (T : Tor η B)
theorem solution (g : G) (v : B × B) : T.M1 g v =
    if η g = 1 then (((T.t g 0 / T.t g 1 : Bˣ) : B) * v.1, ((T.t g 1 / T.t g 2 : Bˣ) : B) * v.2)
      else (-(((T.t g 0 / T.t g 1 : Bˣ) : B) * v.2), -(((T.t g 1 / T.t g 2 : Bˣ) : B) * v.1)) := by 
  rfl
