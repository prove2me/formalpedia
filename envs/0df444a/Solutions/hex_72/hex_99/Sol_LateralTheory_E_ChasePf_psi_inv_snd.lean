-- Prove2me | solution 1 for LateralTheory.E.ChasePf.psi_inv_snd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T07:56:17.27545+00:00
-- url     : https://prove2.me/submissions/ba73e98c-60c6-4286-8c65-af35e17dfd62

import Definitions.hex_9f.hex_6f.Def_Development_EtaleCohomology_EtaleSheaves_DiagramChase
import Definitions.hex_c1.hex_7d.Def_Development_EtaleCohomology_EtaleSheaves_ChasePf
import Theorems.hex_58.hex_af.Thm_LateralTheory_E_ChasePf_psi_inv_fst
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


attribute [reassoc (attr := simp)] LateralTheory.E.ChasePf.psi_inv_fst

set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.ContPf LateralTheory.E.StepSPf
open LateralTheory LateralTheory.E LateralTheory.E.ChasePf
namespace LateralTheory.E.ChasePf
theorem _root_.solution {Z : Scheme.{0}} (A B C : Z.Opens) (hC : C = A ⊓ B) :
    (psi A B C hC).inv ≫ pullback.snd A.ι B.ι ≫ B.ι = C.ι := by
  rw [← pullback.condition, psi_inv_fst]
end LateralTheory.E.ChasePf
