-- Prove2me | solution 1 for LateralTheory.E.H2CurveOrder.KummerH0Surjection.resMap_comp_homotopy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:38:40.698071+00:00
-- url     : https://prove2.me/submissions/923c0065-1139-403c-ab2d-5065500eed48

import Definitions.hex_16.hex_5d.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumSeqPf
import Definitions.hex_19.hex_f0.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_KummerH0Surjection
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 LateralTheory.E.H2CurveOrder.LeafKumSeqPf
open CochainComplex CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder LateralTheory.E.H2CurveOrder.KummerH0Surjection
namespace LateralTheory.E.H2CurveOrder.KummerH0Surjection
theorem _root_.solution (R : Type) [CommRing R] {F G L : Shv R} (f : F ⟶ G) (g : G ⟶ L) :
    Nonempty (Homotopy (resMap R (f ≫ g)) (resMap R f ≫ resMap R g)) := by
  refine ⟨?_⟩
  have H : Homotopy (InjectiveResolution.desc (f ≫ g) (injectiveResolution L) (injectiveResolution F))
      (InjectiveResolution.desc f (injectiveResolution G) (injectiveResolution F) ≫
        InjectiveResolution.desc g (injectiveResolution L) (injectiveResolution G)) :=
    InjectiveResolution.descHomotopy (f ≫ g) _ _ (by simp) (by simp)
  exact (H.extend ComplexShape.embeddingUpNat).trans
    (Homotopy.ofEq (HomologicalComplex.extendMap_comp _ _ _))
end LateralTheory.E.H2CurveOrder.KummerH0Surjection
