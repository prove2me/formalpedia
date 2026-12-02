-- Prove2me | solution 1 for LateralTheory.E.CechSqPf.basePush
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T15:25:36.25443+00:00
-- url     : https://prove2.me/submissions/4df6712f-d06d-4044-9564-5e5d27b5fe80

import Definitions.hex_b1.hex_7c.Def_Development_EtaleCohomology_EtaleSheaves_CechSqPf
import Definitions.hex_40.hex_7b.Def_Development_EtaleCohomology_EtaleSheaves_IntegralSurjectiveRingCechAugmentationEtaleEqv
import Theorems.hex_98.hex_04.Thm_P2M_LateralTheory_E_CechSqPf_arrow__8fb119c7e905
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E3Cut LateralTheory.E.StalkCut LateralTheory.E.DescIntPf LateralTheory.E.CechSqPf
open LateralTheory LateralTheory.E LateralTheory.E.CechSqPf
namespace LateralTheory.E.CechSqPf
theorem _root_.solution {C D Y' : CommRingCat.{0}} (g : C ⟶ D) (φ' : C ⟶ Y') (n : SimplexCategory) :
    IsPushout φ' ((coAug g).app n) ((coAug (pushout.inr g φ')).app n)
      ((Arrow.mapCechConerve (sqHom g φ')).app n) := by
  have hw : φ' ≫ (coAug (pushout.inr g φ')).app n =
      (coAug g).app n ≫ (Arrow.mapCechConerve (sqHom g φ')).app n := by
    simp [coAug, sqHom]
    symm; apply WidePushout.head_desc
  refine IsPushout.of_isColimit' ⟨hw⟩ (PushoutCocone.IsColimit.mk _
    (fun s => WidePushout.desc s.inl
      (fun j => pushout.desc ((WidePushout.ι (fun _ : Fin (n.len + 1) => g) j : D ⟶ (Arrow.mk g).cechConerve.obj n) ≫ s.inr) s.inl (by
        exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ s.inr) (arrowι g n j)).trans s.condition.symm)))
      (fun j => pushout.inr_desc _ _ _)) ?_ ?_ ?_)
  · intro s
    apply WidePushout.head_desc
  · intro s
    apply WidePushout.hom_ext
    · intro j
      have key : (WidePushout.ι (fun _ : Fin (n.len + 1) => g) j : D ⟶ (Arrow.mk g).cechConerve.obj n) ≫
          (Arrow.mapCechConerve (sqHom g φ')).app n = pushout.inl g φ' ≫
          (WidePushout.ι (fun _ : Fin (n.len + 1) => pushout.inr g φ') j :
            _ ⟶ (Arrow.mk (pushout.inr g φ')).cechConerve.obj n) := by
        apply WidePushout.ι_desc
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ _) key).trans ?_
      refine (Category.assoc _ _ _).trans ?_
      erw [WidePushout.ι_desc]
      exact pushout.inl_desc _ _ _
    · refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ _) hw.symm).trans ?_
      refine (Category.assoc _ _ _).trans ?_
      erw [WidePushout.head_desc]
      exact s.condition
  · intro s m h1 h2
    apply WidePushout.hom_ext
    · intro j
      apply pushout.hom_ext
      · erw [WidePushout.ι_desc, pushout.inl_desc]
        rw [← h2]
        have key : (WidePushout.ι (fun _ : Fin (n.len + 1) => g) j : D ⟶ (Arrow.mk g).cechConerve.obj n) ≫
            (Arrow.mapCechConerve (sqHom g φ')).app n = pushout.inl g φ' ≫
            (WidePushout.ι (fun _ : Fin (n.len + 1) => pushout.inr g φ') j :
              _ ⟶ (Arrow.mk (pushout.inr g φ')).cechConerve.obj n) := by
          apply WidePushout.ι_desc
        exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ m) key.symm).trans (Category.assoc _ _ _))
      · erw [WidePushout.ι_desc, pushout.inr_desc]
        rw [← h1]
        exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ m) (arrowι (pushout.inr g φ') n j))
    · erw [WidePushout.head_desc]
      rw [← h1]
      rfl
end LateralTheory.E.CechSqPf
