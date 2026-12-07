-- Prove2me | solution 2 for Formalism.CoboundaryTransfers.WachMod.d1_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:55:14.931207+00:00
-- url     : https://prove2.me/submissions/75f1d173-9502-43c9-b817-51245c750bc8

import Definitions.hex_93.hex_c6.Def_Formalism_CoboundaryTransfers_StatementAPI
import Definitions.hex_86.hex_5f.Def_Formalism_CoboundaryTransfers_GammaStableTransfers_MemCoboundariesOfIsOneCoboundary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.CoboundaryTransfers
open Formalism.CoboundaryTransfers.WachMod
variable {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {B : Base O A} {M : ℕ}
  {D : Type} [AddCommGroup D] [Module A D] [Module O D] [IsScalarTower O A D]
  (W : WachMod B M D)
theorem solution (y z : D) : W.d1 y z = (W.γ y - y) - (W.φ z - z) := by 
  rfl
