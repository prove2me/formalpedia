-- Prove2me | solution 1 for GlobalTheory.OntoChain.leafIdentity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:54:00.744202+00:00
-- url     : https://prove2.me/submissions/109b12f7-9897-4d5b-a1f4-46815b48e5a6

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_ce.hex_7c.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ONLeaves
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_e9.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LiftWeightComplexPointEqTwist
import Theorems.hex_cc.hex_0e.Thm_GlobalTheory_OntoChain_thetaOp_srcGood
import Theorems.hex_bb.hex_e3.Thm_GlobalTheory_OntoChain_thetaOp_srcProj
import Theorems.hex_53.hex_6f.Thm_GlobalTheory_OntoChain_goodOp_thetaOp
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range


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
theorem _root_.solution (hOk : A.fam.Ok s) : LeafIdentity (onOf R F c a) := by
  have H : ∀ v j, (onOf R F c a).θ' v j ∘ₗ (onOf R F c a).eX v j = (onOf R F c a).e j ∘ₗ (onOf R F c a).θ' v j ∧
      ∀ x ∈ LinearMap.range ((onOf R F c a).eX v j),
        x - (onOf R F c a).pr v j x ∈ LinearMap.ker ((onOf R F c a).θ' v j) := fun v j =>
    ⟨(thetaOp_srcGood hOk j _).trans (goodOp_thetaOp hOk.irr j _).symm, fun x _ => by
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact (LinearMap.congr_fun (thetaOp_srcProj hOk j (R.mu v)) x).symm⟩
  exact fun w _ => ⟨H w, H (conjPl w)⟩
end GlobalTheory.OntoChain
