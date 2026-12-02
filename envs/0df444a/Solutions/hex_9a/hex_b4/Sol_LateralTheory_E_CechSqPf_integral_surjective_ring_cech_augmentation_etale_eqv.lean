-- Prove2me | solution 1 for LateralTheory.E.CechSqPf.integral_surjective_ring_cech_augmentation_etale_eqv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T15:23:58.696669+00:00
-- url     : https://prove2.me/submissions/7af13001-f675-4f2b-b281-296e90e28804

import Definitions.hex_b1.hex_7c.Def_Development_EtaleCohomology_EtaleSheaves_CechSqPf
import Definitions.hex_40.hex_7b.Def_Development_EtaleCohomology_EtaleSheaves_IntegralSurjectiveRingCechAugmentationEtaleEqv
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
theorem _root_.solution : IntegralSurjectiveRingCechAugmentationEtaleEqv := by
  intro hB4 q i C D g hgi hgs hq
  haveI : IsIntegralHom (Spec.map g) := IsIntegralHom.SpecMap_iff.mpr hgi
  haveI : Surjective (Spec.map g) := ⟨fun x => by
    obtain ⟨Q, hQ, hQc⟩ := hgs x.asIdeal x.isPrime
    refine ⟨⟨Q, hQ⟩, ?_⟩
    rw [Spec.map_base]
    exact PrimeSpectrum.ext hQc⟩
  have hq' : IsUnit (q : Γ(Spec C, ⊤)) := by
    simpa using hq.map (Scheme.ΓSpecIso C).inv.hom
  exact hB4 q (Spec.map g) hq' i
end LateralTheory.E.CechSqPf
