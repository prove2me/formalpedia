-- Prove2me | solution 1 for GlobalTheory.CechOne.cechDiag_aug
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T15:00:00.488538+00:00
-- url     : https://prove2.me/submissions/332e9dfd-0b66-4f10-9f21-a8b96e252607

import Mathlib
import Definitions.hex_f9.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingSumThreeTerms
import Definitions.hex_44.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimplicialCochainClassesBasicPropertiesStatement
import Definitions.hex_fd.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyPullbackEqZeroOfCechOneCocycle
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
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC GlobalTheory.CechOne
noncomputable section
open GlobalTheory GlobalTheory.CechOne
namespace GlobalTheory.CechOne
theorem _root_.solution {Y X : Scheme.{0}} (f : Y ⟶ X) : cechDiag f ≫ cechAug f = sch.map f := by
  ext n : 1
  simp only [cechDiag, cechAug]
  erw [NatTrans.comp_app, Arrow.augmentedCechNerve_hom_app, WidePullback.lift_base]
  rfl
end GlobalTheory.CechOne
