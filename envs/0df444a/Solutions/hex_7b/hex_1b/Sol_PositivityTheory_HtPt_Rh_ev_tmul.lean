-- Prove2me | solution 1 for PositivityTheory.HtPt.Rh.ev_tmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T23:45:55.739168+00:00
-- url     : https://prove2.me/submissions/01de3066-8520-4247-9fe2-1240a8e51432

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_57.hex_6a.Def_ReciprocityTheory_DualLattices_MemDualLat
import Definitions.hex_5a.hex_4a.Def_ReciprocityTheory_DualLattices_MemSupOfRestrictToSubgroupMemSq
import Definitions.hex_59.hex_f9.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_EqOfProdEq
import Definitions.hex_1b.hex_2d.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TensorSpanLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rh
open scoped TensorProduct Kronecker
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]
  {Q : Type} [AddCommGroup Q] [Fintype Q] [DecidableEq Q]
namespace PositivityTheory.HtPt.Rh
theorem _root_.solution (A : HopfOrder (C := C) R Q) (g h : subalg A) :
    ev A (g ⊗ₜ h) = fun p => g.1 p.1 * h.1 p.2 := rfl
end PositivityTheory.HtPt.Rh
