-- Prove2me | solution 1 for Formalism.L2.G.Pend.OcC_rank1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:50:44.190152+00:00
-- url     : https://prove2.me/submissions/83815e35-30fc-42f0-bf54-e27238e921f8

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_51.hex_47.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_ICIntCp
import Definitions.hex_09.hex_b3.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WittEmbeddingsCompatible
import Theorems.hex_27.hex_e0.Thm_Formalism_L2_G_Pend_norm_p_pos
import Theorems.hex_93.hex_f6.Thm_Formalism_L2_G_norm_p_lt_one
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem
variable (p : ℕ) [hp : Fact p.Prime]
variable {p}
namespace Formalism.L2.G.Pend
theorem _root_.solution (x : ℂ_[p]) (hx : x ≠ 0) :
    (∃ n : ℕ, (p : ℂ_[p]) ^ n / x ∈ OcC p) ∧ (x⁻¹ ∉ OcC p → ∃ n : ℕ, x ^ n / (p : ℂ_[p]) ∈ OcC p) := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  constructor
  · obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hx0 (norm_p_lt_one (p := p))
    refine ⟨n, ?_⟩
    show ‖(p : ℂ_[p]) ^ n / x‖ ≤ 1
    rw [norm_div, norm_pow, div_le_one hx0]
    exact hn.le
  · intro h
    have h1 : ‖x‖ < 1 := by
      by_contra hc
      refine h ?_
      show ‖x⁻¹‖ ≤ 1
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ (not_lt.1 hc)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (norm_p_pos (p := p)) h1
    refine ⟨n, ?_⟩
    show ‖x ^ n / (p : ℂ_[p])‖ ≤ 1
    rw [norm_div, norm_pow, div_le_one norm_p_pos]
    exact hn.le
end Formalism.L2.G.Pend
