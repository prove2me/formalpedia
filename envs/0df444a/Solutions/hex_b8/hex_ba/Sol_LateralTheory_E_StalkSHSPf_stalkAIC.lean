-- Prove2me | solution 1 for LateralTheory.E.StalkSHSPf.stalkAIC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:07:49.80087+00:00
-- url     : https://prove2.me/submissions/2a91fef9-722e-47d4-8554-70db09ef4f7e

import Definitions.hex_0a.hex_b3.Def_Development_EtaleCohomology_EtaleSheaves_FibStalkPf
import Definitions.hex_fa.hex_3e.Def_Development_EtaleCohomology_EtaleSheaves_StalkSHSPf
import Theorems.hex_97.hex_ad.Thm_LateralTheory_E_StalkSHSPf_germs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Polynomial LateralTheory.E.t_E2Cut LateralTheory.E.FibStalkPf
open LateralTheory LateralTheory.E LateralTheory.E.StalkSHSPf
namespace LateralTheory.E.StalkSHSPf
theorem _root_.solution : StalkAIC := by
  intro S hS x p hm hd
  obtain ⟨U, hU, hx, f, hf⟩ := germs S x (fun i => p.coeff i) (Finset.range (p.natDegree + 1))
  have hl : p ∈ Polynomial.lifts (S.presheaf.germ U x hx).hom := by
    refine (lifts_iff_coeff_lifts p).2 fun i => ?_
    by_cases hi : i < p.natDegree + 1
    · exact ⟨f i, hf i (Finset.mem_range.2 hi)⟩
    · exact ⟨0, by rw [map_zero, coeff_eq_zero_of_natDegree_lt (by omega)]⟩
  obtain ⟨P, hP, hdeg, hPm⟩ := lifts_and_natDegree_eq_and_monic hl hm
  obtain ⟨r, hr⟩ := hS.2 U hU ⟨x, hx⟩ P hPm (by omega)
  exact ⟨(S.presheaf.germ U x hx).hom r, by rw [← hP, Polynomial.eval_map, eval₂_at_apply, hr, map_zero]⟩
end LateralTheory.E.StalkSHSPf
