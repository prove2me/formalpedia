-- Prove2me | solution 1 for Formalism.HermitianLattices.Ext.PrimesInProgressions.Dens.divisor_square_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-25T08:21:11.563901+00:00
-- url     : https://prove2.me/submissions/afe46fd2-b2aa-4aae-b1b5-6fcbba342b7c

import Definitions.hex_08.hex_d6.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_JacobiCharacterSums_PNTDensSt
import Definitions.hex_0b.hex_91.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_JacobiCharacterSums_CountZMoll
import Definitions.hex_af.hex_6c.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_JacobiCharacterSums_PNTDensDiv
import Theorems.hex_65.hex_80.Thm_Formalism_HermitianLattices_Ext_PrimesInProgressions_Dens_divSq_harm
import Theorems.hex_80.hex_de.Thm_Formalism_HermitianLattices_Ext_PrimesInProgressions_Dens_divSq_count
import Theorems.hex_43.hex_c6.Thm_Formalism_HermitianLattices_Ext_PrimesInProgressions_Dens_divSq_cube

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex Finset
noncomputable section
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.Ext Formalism.HermitianLattices.Ext.PrimesInProgressions Formalism.HermitianLattices.Ext.PrimesInProgressions.Dens
open Formalism.HermitianLattices.Ext.PrimitiveCharacterCasts.ZD Formalism.ZeroFreeDirichlet
namespace Formalism.HermitianLattices.Ext.PrimesInProgressions.Dens
theorem _root_.solution : DivSq := by
  intro x hx
  have hlog : 0 ≤ Real.log x := Real.log_natCast_nonneg x
  have hH0 : 0 ≤ ∑ k ∈ Icc 1 x, ((k : ℝ))⁻¹ := sum_nonneg fun k _ => by positivity
  calc ∑ n ∈ Icc 1 x, ((n.divisors.card : ℕ) : ℝ) ^ 2
      = ∑ p ∈ Icc 1 x ×ˢ Icc 1 x, ((x / Nat.lcm p.1 p.2 : ℕ) : ℝ) := divSq_count x
    _ ≤ ∑ p ∈ Icc 1 x ×ˢ Icc 1 x, (x : ℝ) * ((Nat.lcm p.1 p.2 : ℕ) : ℝ)⁻¹ := by
        refine sum_le_sum fun p _ => ?_
        rw [← div_eq_mul_inv]
        exact Nat.cast_div_le
    _ = (x : ℝ) * ∑ p ∈ Icc 1 x ×ˢ Icc 1 x, ((Nat.lcm p.1 p.2 : ℕ) : ℝ)⁻¹ := by rw [mul_sum]
    _ ≤ (x : ℝ) * (1 + Real.log x) ^ 3 := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg x)
        exact (divSq_cube x).trans (pow_le_pow_left₀ hH0 (divSq_harm x) 3)
end Formalism.HermitianLattices.Ext.PrimesInProgressions.Dens
