-- Prove2me | solution 1 for LateralTheory.E.ChernCocycleExistenceAndUniqueness.etale_first_chern_class_represented_of_cocycle_exists_and_evaluations_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:58:25.913546+00:00
-- url     : https://prove2.me/submissions/559a1138-2967-423d-8d10-fa6c3b3c236e

import Definitions.hex_7c.hex_00.Def_Development_EtaleCohomology_EtaleSheaves_CupProductRingLaws
import Definitions.hex_b3.hex_6a.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassSpecialization
import Theorems.hex_7c.hex_e0.Thm_LateralTheory_E_ChernCocycleExistenceAndUniqueness_etale_kummer_chern_cocycle_eq_of_evaluation_uniqueness
import Theorems.hex_56.hex_7e.Thm_GlobalTheory_EtC_pick_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.ChernCocycleExistenceAndUniqueness
open LateralTheory.E.CupProductRingLaws
namespace LateralTheory.E.ChernCocycleExistenceAndUniqueness
theorem _root_.solution (hE : EtaleKummerChernCocycleExists) (hU : EtaleKummerChernCocycleEvaluationsUnique) : EtaleFirstChernClassRepresentedByChernCocycle := by
  intro q _ E L hq
  obtain ⟨γ0, h0⟩ := hE q L hq
  refine ⟨⟨γ0, h0⟩, fun γ hγ => ?_⟩
  have hex : ∃ c : Ht q E 2 1, ∃ γ : Cocycle _ _ 2, CohomologyClass.mk γ = c ∧ IsEtaleFirstChernClassCocycle q L γ :=
    ⟨_, γ0, rfl, h0⟩
  obtain ⟨γ1, hc, h1⟩ := pick_spec hex
  have : γ1 = γ := etale_kummer_chern_cocycle_eq_of_evaluation_uniqueness hU q L hq γ1 γ h1 hγ
  subst this
  exact hc.symm
end LateralTheory.E.ChernCocycleExistenceAndUniqueness
