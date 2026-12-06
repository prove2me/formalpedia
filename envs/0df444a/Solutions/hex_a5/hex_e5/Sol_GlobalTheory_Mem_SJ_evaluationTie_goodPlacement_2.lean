-- Prove2me | solution 2 for GlobalTheory.Mem.SJ.evaluationTie_goodPlacement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T19:48:31.315628+00:00
-- url     : https://prove2.me/submissions/ad684ffb-2e2d-4c73-8772-703fd2d83106

import Mathlib
import Definitions.hex_92.hex_c5.Def_Formalism_LocalToGlobal_IndefiniteReal_PartsOrth
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_e2.hex_62.Def_Formalism_LocalToGlobal_Divisibility_RowSideTie
import Definitions.hex_14.hex_4d.Def_Formalism_LocalToGlobal_IndefiniteReal_IsometricPeriodsOfHypotheses
import Definitions.hex_dc.hex_da.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftCoordinatesInGoodPartOfDefinite
import Definitions.hex_63.hex_ba.Def_Formalism_LocalToGlobal_IndefiniteReal_EqZeroOfMemRangeAdjoint
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_c4.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RangeOpEqSpanOfFormsTie
import Definitions.hex_6d.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RangeGoodProjectorEqRangeGoodCoordinates
import Definitions.hex_b6.hex_26.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodPartHasComplexCoordinates
import Theorems.hex_e5.hex_d4.Thm_GlobalTheory_Mem_SJ_csum_toF_placeGood
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dd.hex_68.Thm_Formalism_L2_DIV_BlockDat_HZ_det
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.SJ
open Formalism.BasicNotions Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx Formalism.IndefR.Links NumberField
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {Bs : DefBase D.what₂.LL} {A : DefAmb Bs}
variable {X : CxData A} {fc : DefSub A → DefFace Bs} {s : Bool}
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m} (F : Face D A)
variable (X : CxData A.fam.amb) {n : ℕ}
namespace GlobalTheory.Mem.SJ
theorem _root_.solution (hOk : A.fam.Ok n) : X.EVTie F.cr (cvOf A F.P0 F.ψ0 F.P1 F.ψ1) (goodSubspaceCoordinateMap F X.zs) := by
  refine ⟨fun t y => (LinearMap.mem_range_self (placeGood (A.fam.R t) (A.fam.lvl F.P1 F.ψ1)) y : _), fun t y x => ?_⟩
  exact csum_toF_placeGood (A.fam.R t) (A.fam.lvl F.P1 F.ψ1) (X.zs.Z t)
    (BlockDat.HZ_det hOk.conj (hOk.what₂ t) hOk.irr) x y
end GlobalTheory.Mem.SJ
