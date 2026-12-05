-- Prove2me | solution 1 for GlobalTheory.Mem.SJ.CxFacts.ofLinks
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:03:16.091893+00:00
-- url     : https://prove2.me/submissions/8b24661a-7fcc-4c65-abb7-745db5bbeb03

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
import Theorems.hex_2a.hex_c8.Thm_Formalism_IndefR_Cx_CxData_theta_eV
import Theorems.hex_8f.hex_4d.Thm_Formalism_IndefR_Cx_coordinates_in_good_part_of_definite
import Theorems.hex_a5.hex_e5.Thm_GlobalTheory_Mem_SJ_evaluationTie_goodPlacement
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
theorem solution (hOk : A.fam.Ok n) (hsep : A.fam.TypesSep) {Y : CxData.CxCol (fc := F.fc) X} {C CH : ℝ}
    (hL : X.CxLinks F.cr Y C CH) (hJ : X.JIsoR (cvOf A F.P0 F.ψ0 F.P1 F.ψ1))
    (hR : X.RatLev F.cr (cvOf A F.P0 F.ψ0 F.P1 F.ψ1) true) (hDn : X.DnLev (cvOf A F.P0 F.ψ0 F.P1 F.ψ1) true)
    (hUp : X.UpLev (cvOf A F.P0 F.ψ0 F.P1 F.ψ1) true) : CxFacts X F.cr (goodSubspaceCoordinateMap F X.zs) := by
  exact {
    wf := A.fam.side_WF hOk F.P1 F.ψ1 X.zs hL.stable hL.inBlock hsep
    h2 := hL.h2 true
    pos := hL.h4pos
    theta y := CxData.theta_eV X F.cr (cvOf A F.P0 F.ψ0 F.P1 F.ψ1) (goodSubspaceCoordinateMap F X.zs) hJ hR hDn hUp (coordinates_in_good_part_of_definite X true)
      (evaluationTie_goodPlacement F X hOk) _ y }
