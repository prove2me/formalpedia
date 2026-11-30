-- Prove2me | solution 1 for PositivityTheory.HtPt.Re.hasLen_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:32:09.740969+00:00
-- url     : https://prove2.me/submissions/a535de55-8e91-4fae-b34c-f1ee30cd91d6

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_57.hex_6a.Def_ReciprocityTheory_DualLattices_MemDualLat
import Definitions.hex_e0.hex_c0.Def_ReciprocityTheory_DualLattices_IsUnitDetOfSpanEq
import Definitions.hex_0f.hex_b9.Def_ReciprocityTheory_DualLattices_PowMemCarrier
import Definitions.hex_72.hex_d9.Def_ReciprocityTheory_DualLattices_HasLenCokerDet
import Definitions.hex_2c.hex_20.Def_ReciprocityTheory_DualLattices_MemOfSumSingleEqZero
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_c4.hex_b2.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ReBase
import Theorems.hex_00.hex_f2.Thm_P2M_ReciprocityTheory_PGsh_Up_hasLen_coker_det__d6b912bda411
import Theorems.hex_f2.hex_62.Thm_ReciprocityTheory_PGsh_Up_hasLen_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Re
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]
namespace PositivityTheory.HtPt.Re
theorem _root_.solution {v : Valuation C NNReal} (hv : v.Integers R) {A B : Type} [AddCommGroup A]
    [Module R A] [AddCommGroup B] [Module R B] {a b : NNReal} (ha : HasLen v R A a)
    (hb : HasLen v R B b) : HasLen v R (A × B) (a * b) :=
  hasLen_ext (fun κ _ _ X => hasLen_coker_det' v R hv κ X) (LinearMap.inl R A B)
    (LinearMap.snd R A B) LinearMap.inl_injective LinearMap.snd_surjective
    (LinearMap.range_inl R A B) ha hb
end PositivityTheory.HtPt.Re
