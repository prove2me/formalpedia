-- Prove2me | solution 1 for UpperTheory.MayerVietorisKummerChernClass.exists_tau
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T23:10:29.994374+00:00
-- url     : https://prove2.me/submissions/86754cfc-33dd-4b77-b8f9-ef35c9e06df0

import Definitions.hex_3c.hex_db.Def_Development_AutomorphicArithmetic_CupPullbacks_ConstCompSingle
import Definitions.hex_5c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRules
import Definitions.hex_e0.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsExtAndGlueStatement
import Definitions.hex_21.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleToSheafifyLocallyBijectiveAndLiftStatement
import Definitions.hex_89.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafSectionsExactStatement
import Definitions.hex_12.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexBasicPropertiesStatement
import Definitions.hex_ef.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCochainEvEqOfNaturalStatement
import Definitions.hex_9d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexDifferentialValuesStatement
import Definitions.hex_93.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerClassOfUnitCocycleNaturalAdditiveStatement
import Definitions.hex_f7.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernClassTateTwistCocycleUniqueNaturalAddiStatement
import Definitions.hex_64.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerSequenceEtaleTateTwistStatement
import Definitions.hex_41.hex_e7.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_KummerCocycleMayerVietorisOfCover
import Theorems.hex_83.hex_c3.Thm_UpperTheory_MayerVietorisKummerChernClass_res_map
import Theorems.hex_38.hex_39.Thm_UpperTheory_MayerVietorisKummerChernClass_ev_res
import Theorems.hex_a9.hex_11.Thm_UpperTheory_MayerVietorisKummerChernClass_unitsSimplexTwo_restrict
import Theorems.hex_9c.hex_8e.Thm_GlobalTheory_EtC_ClsSpec_res_map
import Theorems.hex_7a.hex_d8.Thm_GlobalTheory_EtC_CupSpec_ev_res
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_10.hex_95.Thm_P2M_GlobalTheory_T_exists_cochain_ev_eq_of_natural__79c43b75bf58
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Pbf
noncomputable section
open UpperTheory UpperTheory.MayerVietorisKummerChernClass
variable {q : ℕ} [NeZero q]
namespace UpperTheory.MayerVietorisKummerChernClass
theorem _root_.solution {D : Spc} (Z : Cocycle ((chains (ZMod q)).obj (EG q)) (res _ (tw q 1)) 2) (V₁ V₂ : D ⟶ EG q) :
    ∃ τ : Cochain ((chains (ZMod q)).obj D) (res _ (tw q 1)) 0,
      (∀ (U : Scheme.{0}) (y : Sx D 0 U), ev τ 0 0 (by simp) U y =
        -G2 (y.map V₁).2 Z ((y.map V₁).1 0) ((y.map V₂).1 0) 1) := by
  obtain ⟨τ, hτ⟩ := GlobalTheory.T.exists_cochain_ev_eq_of_natural' (ZMod q) (E := D) (I := res _ (tw q 1)) (n := 0) (tauFam Z V₁ V₂) (by
    intro p s h V U g x
    rcases p with _ | p
    · obtain rfl : s = 0 := by omega
      change Sec.res g (-ev Z.1 2 0 _ U _) = -ev Z.1 2 0 _ V _
      refine (map_neg _ _).trans (congrArg Neg.neg ?_)
      refine (ev_res _ _ _ _ g _).trans ?_
      rw [unitsSimplexTwo_restrict, map_one, ← res_map, ← res_map]
      rfl
    · exact map_zero _)
  exact ⟨τ, fun U y => hτ 0 0 _ U y⟩
end UpperTheory.MayerVietorisKummerChernClass
