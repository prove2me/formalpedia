-- Prove2me | solution 1 for GlobalTheory.EtC.ClsSpec.exists_cocycle_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:58:51.645553+00:00
-- url     : https://prove2.me/submissions/c71a9136-a2ee-42ad-bcf4-14f22c56f1ca

import Mathlib
import Definitions.hex_36.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullHlComp
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRulesStatement
import Definitions.hex_e0.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsExtAndGlueStatement
import Definitions.hex_12.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexBasicPropertiesStatement
import Definitions.hex_ef.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCochainEvEqOfNaturalStatement
import Definitions.hex_9d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexDifferentialValuesStatement
import Definitions.hex_ed.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPrimitiveRootAndRootsOfUnityStatement
import Definitions.hex_25.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleCocycleFirstChernClassTateTwist
import Theorems.hex_12.hex_35.Thm_GlobalTheory_EtC_ClsSpec_smap_zero
import Theorems.hex_2c.hex_13.Thm_GlobalTheory_EtC_ClsSpec_exists_single
import Theorems.hex_c8.hex_99.Thm_P2M_GlobalTheory_EtC_ClsSpec___eq_zero_ada308ec5345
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
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.EtC
open GlobalTheory.EtC.ClsSpec
variable {R : Type} [CommRing R]
namespace GlobalTheory.EtC.ClsSpec
theorem _root_.solution {E : Spc} {I : Cx R} (b : ∀ U : Scheme.{0}, Sx E 0 U → Sec (I.X 0) U)
    (hb : ∀ (V U : Scheme.{0}) (g : V ⟶ U) (x : Sx E 0 U), Sec.res g (b U x) = b V (x.res g))
    (hd : ∀ U x, Sec.map (I.d 0 1) (b U x) = 0) (hf : ∀ U (y : Sx E 1 U), b U (y.face 0) = b U (y.face 1)) :
    ∃ α : Cocycle ((chains R).obj E) I 0, ∀ U x, ev α.1 0 0 (by simp) U x = b U x := by
  obtain ⟨α, h₁, h₂⟩ := exists_single (I := I) (n := 0) 0 0 (by simp) b hb
  refine ⟨Cocycle.mk α 1 rfl (δ_eq_zero (m := 1) rfl α (fun U x => ?_) (fun U p s t hs ht x => ?_)), h₁⟩
  · rw [h₁, hd]
  · rw [h₂ _ _ _ _ _ (Nat.succ_ne_zero p), smap_zero, zero_add]
    cases p with
    | zero =>
      obtain rfl : t = 0 := by omega
      rw [Fin.sum_univ_two, h₁, h₁, hf]
      simp
    | succ p =>
      rw [Finset.sum_eq_zero fun i _ => by rw [h₂ _ _ _ _ _ (Nat.succ_ne_zero p), smul_zero], smul_zero]
end GlobalTheory.EtC.ClsSpec
