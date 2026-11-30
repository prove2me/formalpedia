-- Prove2me | solution 1 for UpperTheory.MayerVietorisKummerChernClass.cmp_kappa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T23:17:16.602157+00:00
-- url     : https://prove2.me/submissions/c8c797c6-12ef-445c-9d47-36cff776642e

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
import Theorems.hex_ef.hex_97.Thm_UpperTheory_MayerVietorisKummerChernClass_sep_root
import Theorems.hex_38.hex_39.Thm_UpperTheory_MayerVietorisKummerChernClass_ev_res
import Theorems.hex_56.hex_c1.Thm_UpperTheory_MayerVietorisKummerChernClass_lineUnit_unitsSimplexOne
import Theorems.hex_a4.hex_2c.Thm_UpperTheory_MayerVietorisKummerChernClass_unitsSimplexOne_restrict
import Theorems.hex_7a.hex_d8.Thm_GlobalTheory_EtC_CupSpec_ev_res
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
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
theorem _root_.solution (Z : Cocycle ((chains (ZMod q)).obj (EG q)) (res _ (tw q 1)) 2)
    (hZ : IsC q (fun _ x => lineUnit (pr q) x) Z.1)
    (κ : Cochain ((chains (ZMod q)).obj (sch.obj (Gq q))) (res _ (tw q 1)) 1)
    (hκ : ∀ (U : Scheme.{0}) (x : U ⟶ Gq q) (v : (Γ(U, ⊤))ˣ), v ^ q = um x (tq q) →
      ev κ 0 1 (by simp) U x = Sec.map ((res _ (tw q 1)).d 0 1) (kumT q U v))
    {U : Scheme.{0}} (hq : IsUnit (q : Γ(U, ⊤))) (x : U ⟶ Gq q) (a b : (Γ(U, ⊤))ˣ) (h : um x (tq q) = a / b) :
    ev κ 0 1 (by simp) U x = G1 hq Z a b := by
  refine sep_root q hq (a / b) _ _ fun V g v hv => ?_
  have e1 : v ^ q = um (g ≫ x) (tq q) := by rw [um_comp, h]; exact hv
  have e2 : v ^ q = lineUnit (pr q) (s2 (by simpa using hq.map g.appTop.hom) (um g a) (um g b)) := by
    rw [lineUnit_unitsSimplexOne, ← map_div]; exact hv
  have l := (ev_res κ 0 1 (by simp) g (show Sx (sch.obj (Gq q)) 0 U from x)).trans (hκ V (g ≫ x) v e1)
  refine l.trans (Eq.symm ?_)
  refine (ev_res _ _ _ _ g _).trans ?_
  rw [unitsSimplexOne_restrict]
  exact hZ.2.1 V _ v e2
end UpperTheory.MayerVietorisKummerChernClass
