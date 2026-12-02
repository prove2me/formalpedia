-- Prove2me | solution 2 for Formalism.L2.G.Pend.mem_range_of_closure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T11:37:43.052553+00:00
-- url     : https://prove2.me/submissions/0c3f2d59-75aa-4d42-b496-24a2f9555e51

import Definitions.hex_91.hex_aa.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CoeffOneLNe
import Definitions.hex_e0.hex_e0.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne
import Theorems.hex_7c.hex_59.Thm_Formalism_L2_G_Pend_norm_wToC_pow_mul
import Theorems.hex_2c.hex_7a.Thm_Formalism_L2_G_Pend_r_pos
import Theorems.hex_31.hex_ac.Thm_Formalism_L2_G_Pend_dvd_of_norm_le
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
open Filter Topology
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
variable (p : ℕ) [hp : Fact p.Prime]
namespace Formalism.L2.G.Pend
theorem _root_.solution {y : ℂ_[p]} (hy : y ∈ closure (Set.range (wToC p))) : y ∈ Set.range (wToC p) := by
  have h1 : ∀ N : ℕ, ∃ x : WW p, ‖y - wToC p x‖ ≤ ((p : ℝ)⁻¹) ^ N := by
    intro N
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := Metric.mem_closure_iff.1 hy _ (pow_pos (r_pos p) N)
    exact ⟨x, by rw [← dist_eq_norm]; exact hx.le⟩
  choose xs hxs using h1
  obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := Ideal.span {(p : WW p)}) xs (by
    intro m n hmn
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    apply dvd_of_norm_le
    rw [map_sub]
    have : wToC p (xs m) - wToC p (xs n) = (y - wToC p (xs n)) - (y - wToC p (xs m)) := by ring
    rw [this]
    exact nsub p ((hxs n).trans (pow_le_pow_of_le_one (r_nonneg p) (r_lt_one p).le hmn)) (hxs m))
  refine ⟨L, (eq_of_close p fun N => ?_).symm⟩
  have h2 := hL N
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h2
  obtain ⟨c, hc⟩ := h2
  have : y - wToC p L = (y - wToC p (xs N)) + wToC p (xs N - L) := by rw [map_sub]; ring
  rw [this, hc]
  exact nadd p (hxs N) (norm_wToC_pow_mul p N c)
end Formalism.L2.G.Pend
