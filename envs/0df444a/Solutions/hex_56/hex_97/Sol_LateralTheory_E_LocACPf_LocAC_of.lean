-- Prove2me | solution 1 for LateralTheory.E.LocACPf.LocAC_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:14:11.912452+00:00
-- url     : https://prove2.me/submissions/24047eca-972d-4b93-b405-050e48eabd04

import Definitions.hex_ec.hex_4d.Def_Development_EtaleCohomology_EtaleSheaves_CompCut
import Definitions.hex_1c.hex_94.Def_Development_EtaleCohomology_EtaleSheaves_LocACPf
import Theorems.hex_de.hex_7f.Thm_LateralTheory_E_LocACPf_map_zero_of_mem
import Theorems.hex_e7.hex_5a.Thm_LateralTheory_E_LocACPf_surj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.CoverCut LateralTheory.E.BuildCut LateralTheory.E.CompCut
open LateralTheory LateralTheory.E LateralTheory.E.LocACPf
variable {W : Type} [CommRing W]
namespace LateralTheory.E.LocACPf
theorem _root_.solution : LocAC := by
  intro W _ hW q
  have := q.isPrime
  set p := q.asIdeal
  constructor
  · rw [IsLocalRing.isField_iff_maximalIdeal_eq, ← Localization.AtPrime.map_eq_maximalIdeal,
      Ideal.map_eq_bot_iff_le_ker]
    intro a ha
    exact map_zero_of_mem hW p ha
  · intro P hP hdeg
    have hl : P ∈ Polynomial.lifts (algebraMap W (Localization.AtPrime p)) := by
      obtain ⟨Q, hQ⟩ := Polynomial.map_surjective _ (surj hW p) P
      exact Polynomial.mem_lifts _ |>.2 ⟨Q, hQ⟩
    obtain ⟨Q, hQ, hdQ, hmQ⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hP
    obtain ⟨r, hr⟩ := hW.1 Q hmQ (hdQ ▸ hdeg)
    refine ⟨algebraMap W _ r, ?_⟩
    rw [← hQ, Polynomial.eval_map, Polynomial.eval₂_at_apply, hr, map_zero]
end LateralTheory.E.LocACPf
