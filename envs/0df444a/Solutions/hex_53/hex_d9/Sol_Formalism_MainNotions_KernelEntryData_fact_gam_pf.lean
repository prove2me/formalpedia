-- Prove2me | solution 1 for Formalism.MainNotions.KernelEntryData.fact_gam_pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:47:25.592604+00:00
-- url     : https://prove2.me/submissions/3d080509-26c4-4454-ba24-017a2ab96b36

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_bc.hex_68.Def_Formalism_SharpRestriction_GlobalSchurBounds_KernelEntryData

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.KernelEntryData
open Formalism.BasicNotions Formalism.MainNotions.G Finset
namespace Formalism.MainNotions.KernelEntryData
theorem _root_.solution : fact_gam := by
  intro p hp
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have h1 : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have h2 : (p : ℝ) - 1 ≠ 0 := by linarith
  have h0 : (p : ℝ) ≠ 0 := by linarith
  have h3 : (p : ℝ) + 1 ≠ 0 := by linarith
  refine ⟨by unfold gam rho; ring, ?_, ?_⟩
  · have hlt : ((p : ℝ) ^ 2)⁻¹ < 1 := by
      apply inv_lt_one_of_one_lt₀
      nlinarith
    have hg := (hasSum_geometric_of_lt_one (r := ((p : ℝ) ^ 2)⁻¹) (by positivity) hlt).mul_left ((p : ℝ)⁻¹)
    have e1 : (fun e : ℕ => ((p : ℝ) ^ (2 * e + 1))⁻¹) = fun i => (p : ℝ)⁻¹ * ((p : ℝ) ^ 2)⁻¹ ^ i := by
      funext e
      rw [pow_succ, pow_mul, mul_inv, inv_pow]
      ring
    have e2 : gam p = (p : ℝ)⁻¹ * (1 - ((p : ℝ) ^ 2)⁻¹)⁻¹ := by
      unfold gam rho
      have h4 : (1 - ((p : ℝ) ^ 2)⁻¹) = ((p : ℝ) ^ 2 - 1) / (p : ℝ) ^ 2 := by
        field_simp
      rw [h4, inv_div]
      field_simp
    rw [e1, e2]
    exact hg
  · unfold gam rho
    have : (p : ℝ) ^ 2 - 1 = ((p : ℝ) - 1) * ((p : ℝ) + 1) := by ring
    rw [this]
    field_simp
    ring
end Formalism.MainNotions.KernelEntryData
