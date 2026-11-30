-- Prove2me | solution 1 for UpperTheory.Cb.ConeDifferentials.disc_d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:59:41.24213+00:00
-- url     : https://prove2.me/submissions/584f66ee-14f3-4941-9bf9-c422ba3d85c5

import Mathlib
import Definitions.hex_83.hex_c0.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAugInjPf
import Definitions.hex_3a.hex_5c.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_HocolimAugmentationInjectiveOfPurityInputs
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.CohomologicalPurity.TubeCut
open UpperTheory UpperTheory.Cb UpperTheory.Cb.ConeDifferentials
variable {R : Type} [CommRing R]
variable {R : Type} [CommRing R]
namespace UpperTheory.Cb.ConeDifferentials
theorem _root_.solution (P : PSh) (T : Scheme.{0}ᵒᵖ) (y : (((chainsP R).obj (disc.obj P)).X 1).obj T) :
    ((((chainsP R).obj (disc.obj P)).d 1 0).app T).hom y = 0 := by
  have hd : ((chainsP R).obj (disc.obj P)).d (0+1) 0 =
      ∑ i : Fin (0+2), ((-1 : ℤ)^(i:ℕ)) • (freeP R).map ((disc.obj P).δ i) :=
    AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq _ 0
  have h0 : ((chainsP R).obj (disc.obj P)).d 1 0 = 0 := by
    rw [hd, Fin.sum_univ_two]
    simp [SimplicialObject.δ, disc]
    rfl
  rw [h0]
  rfl
end UpperTheory.Cb.ConeDifferentials
