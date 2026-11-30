-- Prove2me | solution 1 for GlobalTheory.EtC.KummerSplit.res_resGen_of_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T23:06:23.508177+00:00
-- url     : https://prove2.me/submissions/e44920b1-3d23-4726-83e3-88e9ff2f0770

import Mathlib
import Definitions.hex_f7.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecEqZeroOfLoc
import Definitions.hex_5c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRules
import Definitions.hex_bf.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveRootPowUnitSubProdProperties
import Definitions.hex_26.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeEtaleSheafSectionLocallyFiniteCombinationStatement
import Definitions.hex_ed.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPrimitiveRootAndRootsOfUnityStatement
import Definitions.hex_d1.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistSectionsLocallyGeneratedStatement
import Definitions.hex_b0.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveRootFreeActionFinsuppSumStatement
import Definitions.hex_9f.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerRelationBoundaryKernelGeneratorSumZero
import Theorems.hex_79.hex_29.Thm_GlobalTheory_EtC_KummerSplit_sec_res_map
import Theorems.hex_1e.hex_a5.Thm_GlobalTheory_T_tateTwist_sections_locally_generated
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
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC GlobalTheory.EtC.KummerSplit
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.KummerSplit
set_option maxHeartbeats 1000000
namespace GlobalTheory.EtC.KummerSplit
theorem _root_.solution (q : ℕ) [NeZero q] {W V : Scheme.{0}} (k : W ⟶ V) (ζ ξ : Prim q Γ(V, ⊤)) (a : (ZMod q)ˣ)
    (h : k.appTop.hom ξ.1 = k.appTop.hom ζ.1 ^ (a : ZMod q).val) :
    Sec.res k (resGen 1 ξ) = (a : ZMod q).val • resGen 1 (ζ.map k.appTop.hom) := by
  have e1 : Sec.res k (resGen 1 ξ) = resGen 1 (ξ.map k.appTop.hom) := by
    unfold resGen
    rw [sec_res_map, (GlobalTheory.T.tateTwist_sections_locally_generated q 1).2.2.2.1]
  rw [e1]
  have e2 := (GlobalTheory.T.tateTwist_sections_locally_generated q 1).2.2.2.2.1 W (ζ.map k.appTop.hom) (ξ.map k.appTop.hom) a h
  simp only [zpow_one] at e2
  unfold resGen
  rw [e2]
  exact map_nsmul ((resι (ZMod q) (tw q 1)).hom.app (op W)).hom _ _
end GlobalTheory.EtC.KummerSplit
