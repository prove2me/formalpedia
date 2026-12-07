-- Prove2me | solution 2 for UpperTheory.V.KH.perm_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:41:11.527825+00:00
-- url     : https://prove2.me/submissions/0fa3a4cb-2a62-4553-8bb0-3bdf79da32cf

import Mathlib
import Definitions.hex_dd.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_FaceDSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory
open UpperTheory UpperTheory.V UpperTheory.V.KH
theorem solution {G X : Type} [Group G] [MulAction G X] (g : G) (f : X →₀ ℤ) :
    perm G X g f = Finsupp.mapDomain (fun x : X => g • x) f := by 
  rfl
