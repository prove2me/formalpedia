-- Prove2me | solution 1 for GlobalTheory.OntoChain.goodOp_thetaOp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:28:14.287543+00:00
-- url     : https://prove2.me/submissions/ae3503d2-585d-49a8-bae9-7d8a77a847e6

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_ce.hex_7c.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ONLeaves
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_e9.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LiftWeightComplexPointEqTwist
import Theorems.hex_73.hex_ae.Thm_GlobalTheory_OntoChain_goodOp_idem
import Theorems.hex_3b.hex_4d.Thm_GlobalTheory_OntoChain_range_coordMap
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
theorem _root_.solution (hX : ∀ χ ∈ A.X, IsAbsIrrChar χ) (j : Fin D.R.m) (t : T) :
    goodOp R j ∘ₗ thetaOp R F j t = thetaOp R F j t := by
  refine LinearMap.ext fun x => ?_
  have hx : thetaOp R F j t x ∈ R.WL F false j := by
    rw [← range_coordMap]; exact ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : thetaOp R F j t x ∈ LinearMap.range (goodOp R j) := hx.2
  rw [LinearMap.comp_apply, ← hy]
  exact LinearMap.congr_fun (goodOp_idem hX j) y
end GlobalTheory.OntoChain
