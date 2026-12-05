-- Prove2me | solution 1 for GlobalTheory.Mem.SJ.Read.ofTie_dcPt_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:00:33.040671+00:00
-- url     : https://prove2.me/submissions/3bc14cc1-d640-47f3-ae28-75e1ae977a91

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
import Theorems.hex_a2.hex_16.Thm_GlobalTheory_Mem_SJ_perCol_castForms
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
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
variable (F : Face D A) (X : CxData A.fam.amb) {S₀ : IndefData (A.side F.P0 F.ψ0 X.zs)} {X₀ : BaseLevelRowSide D}
  (I : DivisionCompatibilityData D A F.P0 F.ψ0 F.P1 F.ψ1 X.zs S₀ (X.data F.cr true) X₀ (F.Dc X.zs))
theorem solution (h : TupTie D A S₀ I.tup) : (Read.ofTie F X I h).DcPt ↔
    ∀ u x y, D.what₂.embLL ((F.Dc X.zs).Pt (I.wU u) A.μ0 x y) =
      D.what₂.perCol u (I.tup A.μ0) (D.jN u (I.eNu u x)) (I.jA A.μ0 ((rV0 D A F.P1 F.ψ1 A.μ0).mulVec y)) := by
  have key : ∀ u φ y, D.what₂.perCol u D.what₂.mu0 φ ((Read.ofTie F X I h).jV y) =
      D.what₂.perCol u (I.tup A.μ0) φ (I.jA A.μ0 ((rV0 D A F.P1 F.ψ1 A.μ0).mulVec y)) :=
    fun u φ y => perCol_castForms h.mu0 u φ _
  unfold Read.DcPt
  exact ⟨fun H u x y => (H u x y).trans (key u _ y), fun H u x y => (H u x y).trans (key u _ y).symm⟩
