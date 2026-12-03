-- Prove2me | solution 1 for LateralTheory.E.ChaseBPf.cone3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T20:40:22.355619+00:00
-- url     : https://prove2.me/submissions/5d2e77c5-19c6-497e-8a1e-0f476a1626fe

import Definitions.hex_01.hex_b7.Def_Development_EtaleCohomology_EtaleSheaves_KummerInduction_StepKOf
import Definitions.hex_00.hex_e1.Def_Development_EtaleCohomology_EtaleSheaves_ChaseBPf
import Theorems.hex_52.hex_cd.Thm_P2M_LateralTheory_E_StepKPf_ChasePf_rD___62590739c502
import Theorems.hex_6f.hex_cb.Thm_P2M_LateralTheory_E_StepKPf_ChasePf_rL___e90166880b38


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.ContPf LateralTheory.E.ContStepPf LateralTheory.E.StepKPf
  LateralTheory.E.StepKPf.ChasePf
open LateralTheory LateralTheory.E LateralTheory.E.ChaseBPf
variable {J : Type} [SmallCategory J]
namespace LateralTheory.E.ChaseBPf
theorem _root_.solution [IsCofiltered J] {j0 k k1 k2 : J} (f : k ⟶ j0) (f1 : k1 ⟶ j0) (f2 : k2 ⟶ j0) :
    ∃ (l : J) (g : l ⟶ k) (g1 : l ⟶ k1) (g2 : l ⟶ k2), g1 ≫ f1 = g ≫ f ∧ g2 ≫ f2 = g ≫ f := by
  obtain ⟨l1, g, g1, h1⟩ := IsCofiltered.cospan f f1
  obtain ⟨l, h, g2, h2⟩ := IsCofiltered.cospan (g ≫ f) f2
  exact ⟨l, h ≫ g, h ≫ g1, g2, by rw [Category.assoc, Category.assoc, h1], by rw [Category.assoc, h2]⟩
end LateralTheory.E.ChaseBPf
