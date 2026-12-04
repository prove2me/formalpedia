-- Prove2me | solution 1 for Formalism.L2.DIV.EvTie3.pin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T21:14:57.060215+00:00
-- url     : https://prove2.me/submissions/b0bb3a88-2bf7-42c4-9567-bb0539de363a

import Mathlib
import Definitions.hex_89.hex_2a.Def_Formalism_LocalToGlobal_Divisibility_LinkDIVL2R3Rec
import Definitions.hex_7a.hex_1c.Def_Formalism_LocalToGlobal_Divisibility_RecBridge
import Definitions.hex_ca.hex_97.Def_Formalism_LocalToGlobal_HilbertRowConditions_ColumnsFunctionAtSubspaces
import Definitions.hex_d1.hex_3a.Def_Formalism_LocalToGlobal_Divisibility_RecBridgeTied
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_e2.hex_ed.Thm_Formalism_MainNotions_product_first_zeroth_parts_FreeT_key
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_4d.hex_72.Thm_Formalism_ResultantValuation_AdjugateJacobi_key
import Theorems.hex_55.hex_01.Thm_Formalism_landauIteratedDerivatives_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Rows
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : MainNotions.G.Inst D L} {Gl : MainNotions.G.LatInst D} {Kc : MainNotions.G.Consts} {Y : DivX D}
  {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Y cX}
namespace Formalism.L2.DIV
namespace EvTie3
theorem _root_.solution {P : RowSideFamily ex} {hr : RowsHold0_3 P} {X : Formalism.L2.Col.Fields} {e : X.Tau → (X.E →+* D.what₂.LL)}
    {c : ColRec3 (fieldsLL D X e) P.A3 P.Ps P.ψs} {Sp : ∀ Zs : DefSub P.A3.fam3.amb3, SPer (c.face Zs)}
    {Zsc : DefSub P.A3.fam3.amb3 → IndefScale P.A3.fam3.base3} {C Cabs : ℝ}
    {Pt : DivisionPackageColumns (DivisionRowsColumns.split_model_to_place_model (L := L) P hr X e c Sp Zsc) C Cabs} (h : EvTie3 P hr X e c Sp Zsc Pt)
    (u : D.what₂.Word) (t : P.A3.fam3.base3.Tup) (x : Fin (ramDim c.W c.Ch c.hX (c.wd (Pt.wU u))) → D.what₂.LL)
    (F : Fin ((P.A3.side3 P.Ps P.ψs Pt.Pk.Zs).nV t) → D.what₂.LL) :
    D.what₂.embLL (colPer c.hX (c.hP t) c.Xg (c.ker t (Pt.wU u)) (c.hF t (Pt.wU u)) (c.hL t) (c.ev Pt.Pk.Zs t) x F) =
      D.what₂.perCol u (P.I.tup t) (D.jN u (Pt.eNu u x)) (P.I.jA t ((rV0 D P.A3.A P.Ps P.ψs t).mulVec F)) := by
  have key : ∀ (a b : D.what₂.Tup) (hab : a = b) (va : D.what₂.Amb a) (vb : D.what₂.Amb b), HEq va vb →
      D.what₂.perCol u a (D.jN u (Pt.eNu u x)) va = D.what₂.perCol u b (D.jN u (Pt.eNu u x)) vb := by
    intro a b hab va vb hv
    subst hab
    rw [eq_of_heq hv]
  exact (Pt.brTied.dcPt u t x F).trans (key _ _ (h.1 t) _ _ (h.2 t F))
end EvTie3
end Formalism.L2.DIV
