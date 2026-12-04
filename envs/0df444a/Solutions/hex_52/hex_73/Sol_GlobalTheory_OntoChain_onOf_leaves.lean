-- Prove2me | solution 1 for GlobalTheory.OntoChain.onOf_leaves
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T07:59:22.563555+00:00
-- url     : https://prove2.me/submissions/0b9f6143-ed49-404a-ac10-5030051c5a03

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_ce.hex_7c.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ONLeaves
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_e9.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LiftWeightComplexPointEqTwist
import Theorems.hex_63.hex_c7.Thm_GlobalTheory_OntoChain_tieCoord
import Theorems.hex_1c.hex_9d.Thm_GlobalTheory_OntoChain_leafProj
import Theorems.hex_53.hex_56.Thm_GlobalTheory_OntoChain_leafIdentity
import Theorems.hex_7e.hex_06.Thm_GlobalTheory_OntoChain_leafMackey
import Theorems.hex_49.hex_bb.Thm_GlobalTheory_OntoChain_leafYBound
import Theorems.hex_49.hex_4b.Thm_GlobalTheory_OntoChain_leafIndexU
import Theorems.hex_2e.hex_ff.Thm_GlobalTheory_OntoChain_leafUnip

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Module
open GlobalTheory GlobalTheory.OntoChain
open Formalism.BasicNotions Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A)
variable (c : OnConst) (a : ChainArgs D.what₂.LL (Fin D.R.m) R.nW)
variable {R F}
variable {s : ℕ}
namespace GlobalTheory.OntoChain
theorem _root_.solution (hOk : A.fam.Ok s) (hC : R.Char F) (hI : R.LIntegral) {L : SizeData₂ D} (Q : ParameterChoice' D L) :
    TieCoord (onOf R F c a) ∧ LeafProj (onOf R F c a) ∧ LeafIdentity (onOf R F c a) ∧ LeafSup (onOf R F c a) ∧
      LeafMackey (onOf R F c a) ∧ LeafIndexU (onOf R F c a) ∧ LeafUnip (onOf R F c a) :=
  ⟨tieCoord c a hOk hC.grp.levels hC.tup.mu_conj, leafProj c a hOk.irr, leafIdentity c a hOk, leafSup c a hI,
    leafMackey c a hC.grp.levels, leafIndexU c a hC.grp.record (leafYBound c a Q), leafUnip c a hC.grp.record⟩
end GlobalTheory.OntoChain
