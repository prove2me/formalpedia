-- Prove2me | solution 1 for GlobalTheory.OntoChain.mem_pi_unip_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:57:21.427303+00:00
-- url     : https://prove2.me/submissions/5763ca17-112d-417b-a10a-347570385926

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_ce.hex_7c.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ONLeaves
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_e9.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LiftWeightComplexPointEqTwist
import Theorems.hex_38.hex_f3.Thm_GlobalTheory_OntoChain_glCast_mem_unip
import Theorems.hex_9e.hex_e5.Thm_Formalism_EigenvalueLevelCeiling_isMirab_of_isUniU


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
namespace GlobalTheory.OntoChain
theorem _root_.solution (g : G0 R.Pg D.R.r) :
    g ∈ Subgroup.pi Set.univ (fun v : R.Pg => unip (kP v.1) D.R.r) ↔ ∃ u ∈ uni R, mirToGL R u = g := by
  constructor
  · intro h
    have hu : ∀ v : R.Pg, IsUniU (((glCast (rank_eq D.R)).symm (g v) : GL (Fin (rankPred D.R + 1)) (Res R v)) :
        Matrix (Fin (rankPred D.R + 1)) (Fin (rankPred D.R + 1)) (Res R v)) := fun v =>
      (glCast_mem_unip (rank_eq D.R) _).1 (by rw [MulEquiv.apply_symm_apply]; exact h v (Set.mem_univ v))
    exact ⟨fun v => ⟨_, isMirab_of_isUniU _ (hu v)⟩, fun v _ => hu v,
      funext fun v => (glCast (rank_eq D.R)).apply_symm_apply _⟩
  · rintro ⟨u, hu, rfl⟩ v _
    exact (glCast_mem_unip (rank_eq D.R) _).2 (hu v (Set.mem_univ v))
end GlobalTheory.OntoChain
