-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.HSt.HolTPf.mem_dom_of
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:19:20.530877+00:00
-- url     : https://prove2.me/submissions/eacbf048-4f6a-44f9-b564-08e3e2a74fc4

import Definitions.hex_38.hex_5e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_HolTBase
import Definitions.hex_fb.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_ZOfSurjBdd
import Theorems.hex_91.hex_b0.Thm_PositivityTheory_Rg_Sw_HSt_HolTPf_ImM_herm__91b08f
import Theorems.hex_e3.hex_fe.Thm_PositivityTheory_Rg_Sw_HSt_HolTPf_dom_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt PositivityTheory.Rg.Sw.HSt.HolTPf
open PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.LVs.HolB
variable {n : ℕ}
theorem solution (W : Fin n → Fin n → ℂ) (c : ℝ) (hc : 0 < c)
    (h : ∀ v : Fin n → ℂ, c * ‖v‖ ^ 2 ≤ (star v ⬝ᵥ (ImM W *ᵥ v)).re) : W ∈ Dom n := by
  rw [dom_iff]
  refine PosDef.of_dotProduct_mulVec_pos (ImM_herm W) fun x hx => ?_
  have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hx
  refine Complex.lt_def.mpr ⟨?_, ?_⟩
  · simpa using lt_of_lt_of_le (by positivity) (h x)
  · have := (ImM_herm W).im_star_dotProduct_mulVec_self x
    simpa using this.symm
