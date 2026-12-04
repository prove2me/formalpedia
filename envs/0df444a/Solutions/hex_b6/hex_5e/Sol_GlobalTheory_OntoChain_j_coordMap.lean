-- Prove2me | solution 1 for GlobalTheory.OntoChain.j_coordMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:38:25.654895+00:00
-- url     : https://prove2.me/submissions/f310a88e-5c73-4dac-885c-9fd5cdfdce3b

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_ce.hex_7c.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ONLeaves
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_e9.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LiftWeightComplexPointEqTwist
import Theorems.hex_c1.hex_69.Thm_GlobalTheory_OntoChain_liftWeight_complexPoint_eq_twist
import Theorems.hex_a2.hex_5f.Thm_GlobalTheory_OntoChain_out_sum
import Theorems.hex_da.hex_73.Thm_Formalism_L2_Host_Frame_emb_eq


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
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {F : Face D A}
namespace GlobalTheory.OntoChain
theorem _root_.solution (j : Fin D.R.m) (z : Fin (finrank D.what₂.LL (R.WL F false j)) → D.what₂.LL) :
    (R.FW j).j (sg0 D A) (coordMap R F j z) =
      Tw.out (s := twAt D.what₂.embLL A.v0) ((R.toCx F).w0C false j (cpt A.v0.embedding z)) := by
  have hsq : ((Real.sqrt (RealDat.nP F false) : ℝ) : ℂ) * (((Real.sqrt (RealDat.nP F false))⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.2 (RealDat.nP_pos false)).ne', Complex.ofReal_one]
  refine Eq.trans ?_ (congrArg (Tw.out (s := twAt D.what₂.embLL A.v0)) (liftWeight_complexPoint_eq_twist (R.toCx F) false j z)).symm
  refine Eq.trans ?_ (out_sum _).symm
  unfold coordMap
  rw [Fintype.linearCombination_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  show _ = cj (twAt D.what₂.embLL A.v0) (A.v0.embedding (z k)) • (((Real.sqrt (RealDat.nP F false) : ℝ) : ℂ) •
    ((((Real.sqrt (RealDat.nP F false))⁻¹ : ℝ) : ℂ) • (R.FW j).j (sg0 D A) (R.bL F false j k)))
  rw [smul_smul _ _ ((R.FW j).j _ _), hsq, one_smul, map_smulₛₗ, emb_eq D.what₂.embLL A.v0, cj_cj]
end GlobalTheory.OntoChain
