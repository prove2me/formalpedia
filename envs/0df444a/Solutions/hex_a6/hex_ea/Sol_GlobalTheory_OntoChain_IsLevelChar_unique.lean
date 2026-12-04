-- Prove2me | solution 1 for GlobalTheory.OntoChain.IsLevelChar.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T21:21:46.0189+00:00
-- url     : https://prove2.me/submissions/e2d22101-e616-4746-a4dc-169a829a99eb

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_ce.hex_7c.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ONLeaves
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_e9.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LiftWeightComplexPointEqTwist
import Theorems.hex_6e.hex_d4.Thm_GlobalTheory_OntoChain_exists_psiU_eq
import Theorems.hex_da.hex_3d.Thm_GlobalTheory_OntoChain_rankPred_pos
import Theorems.hex_1c.hex_a5.Thm_GlobalTheory_OntoChain_mem_base_iff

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
variable {R F}
namespace GlobalTheory.OntoChain
namespace IsLevelChar
theorem _root_.solution (h : R.grp_levels F) {χ χ' : ∀ v : R.Pg, AddChar (Res R v) (𝓞 D.what₂.LL)}
    (h1 : IsLevelChar R F χ) (h2 : IsLevelChar R F χ') : χ = χ' := by
  classical
  funext v
  ext a
  obtain ⟨u, hu, -, hv⟩ := exists_psiU_eq (K := D.what₂.LL) (rankPred_pos D.R) v a
  have hm := (mem_base_iff h _).2 ⟨u, hu, rfl⟩
  rw [← hv χ, ← hv χ']
  exact (h1.val u hu hm).trans (h2.val u hu hm).symm
end IsLevelChar
end GlobalTheory.OntoChain
