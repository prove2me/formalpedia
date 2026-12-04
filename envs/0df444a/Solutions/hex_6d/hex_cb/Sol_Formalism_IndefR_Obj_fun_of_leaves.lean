-- Prove2me | solution 1 for Formalism.IndefR.Obj.fun_of_leaves
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:18:10.893582+00:00
-- url     : https://prove2.me/submissions/deb3c906-e926-482b-b856-a1fb7943fca9

import Definitions.hex_ea.hex_c0.Def_Formalism_LocalToGlobal_IndefiniteReal_LeafObjects_MirabolicInclusion
import Definitions.hex_41.hex_e5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_FunctionalLowerBoundOfConditionsNumeric
import Definitions.hex_df.hex_2b.Def_Formalism_LocalToGlobal_IndefiniteReal_LeafObjects_FunObj
import Theorems.hex_8e.hex_f1.Thm_Formalism_L2_Indef_Tree_functional_lower_bound_of_conditions_numeric
import Theorems.hex_a8.hex_01.Thm_Formalism_PairingDivisionLocalBalance_GeV_int
import Theorems.hex_58.hex_e9.Thm_P2M_Formalism_L2_Indef_Examples__one_wf_bae69f86be42
import Theorems.hex_d3.hex_68.Thm_P2M_Formalism_L2_Indef_Examples__two_wf_0e62dc323dfc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Obj
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.DivisionValues Formalism.IndefR.Links
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
variable (R : RealDat D A Ks) (F : Face D A) (J : FunIn R F)
namespace Formalism.IndefR.Obj
theorem _root_.solution (C₀ CH C : ℝ) (wf : (DfB R F).WF) (hD : 0 < (Sb R F).D) (hH0 : (Sb R F).H0)
    (hl1a : (Sb R F).BaseTypeSubspacesMapOntoBothSides) (hl1c : (Sb R F).RowLatticeBoundForBasis) (hXE : ∀ v, IsUnit ((Sb R F).XE v).det)
    (hRR : Submodule.IsLattice D.what₂.LL (Sb R F).RR)
    (hRRw : ∀ w : Pl D.what₂.LL, Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (Sb R F).RR =
      Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (matLat ((Sb R F).ι ((Sb R F).μ w)) ((DfB R F).abelian₂ ((Sb R F).μ w))))
    (hC : 1 ≤ C) (hx : 1 ≤ (F.fc (R.toCx F).zs).Z.x) (hL1 : 1 ≤ Real.log (F.fc (R.toCx F).zs).Z.b)
    (hLx : Real.log (F.fc (R.toCx F).zs).Z.b + Real.log (F.fc (R.toCx F).zs).Z.x ≤
      3 * Real.log (F.fc (R.toCx F).zs).Z.b)
    (hL : FunLeaves R F J C) (hPol : LeafPol (funObjOf R F J) C (F.fc (R.toCx F).zs).Z.x CH (F.fc (R.toCx F).zs).Z.b) :
    R.LFun F C₀ CH :=
  functional_lower_bound_of_conditions_numeric wf (Sb R F) (F.fc (R.toCx F).zs).Z C₀ CH (funObjOf R F J) C hD hH0 hl1a hl1c hXE hRR hRRw hC hx hL1
    hLx hL.mm hL.c hL.ker hL.fp hL.ip hL.oneSquare hL.n0 hL.int hL.arch hL.thb hL.h1 hL.h7 hL.b5 hL.b7 hL.cs hL.wt hPol
end Formalism.IndefR.Obj
