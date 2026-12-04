-- Prove2me | solution 1 for GlobalTheory.OntoChain.tieCoord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T07:52:30.142794+00:00
-- url     : https://prove2.me/submissions/0286c032-1492-4d37-8a83-5f23e69c9b79

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_ce.hex_7c.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ONLeaves
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_e9.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LiftWeightComplexPointEqTwist
import Theorems.hex_d8.hex_9d.Thm_GlobalTheory_OntoChain_coordMap_injective
import Theorems.hex_3b.hex_4d.Thm_GlobalTheory_OntoChain_range_coordMap
import Theorems.hex_fb.hex_5f.Thm_GlobalTheory_OntoChain_zg_eq
import Theorems.hex_66.hex_7b.Thm_GlobalTheory_OntoChain_cut_eq
import Theorems.hex_19.hex_d2.Thm_GlobalTheory_OntoChain_tjId
import Theorems.hex_8c.hex_9d.Thm_Formalism_IndefR_Arith_FormsL_Mj_sub_Wgood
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
theorem _root_.solution (hOk : A.fam.Ok s) (h : R.grp_levels F) (hμ : R.tup_mu_conj) : TieCoord (onOf R F c a) := by
  refine ⟨fun j => ⟨coordMap_injective j, (range_coordMap j).trans (zg_eq c a h j).symm, ?_⟩,
    fun w _ j => ⟨tjId c a hOk j w, ?_⟩⟩
  · rw [cut_eq c a h]
    refine Submodule.map_comap_eq_self (f := (coordMap R F j).restrictScalars (𝓞 D.what₂.LL)) fun x hx => ?_
    have hx' : x ∈ LinearMap.range (coordMap R F j) := by
      rw [range_coordMap]; exact (R.FW j).Mj_sub_Wgood _ _ _ hx
    exact hx'
  · have h' := tjId (R := R) (F := F) c a hOk j (conjPl w)
    rwa [hμ w] at h'
end GlobalTheory.OntoChain
