-- Prove2me | solution 1 for OAI.BalancedTransport.Effectivity.nat_mul_error_shift
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-19T04:47:45.88422+00:00
-- url     : https://prove2.me/submissions/27f79e20-110f-4498-9b29-379cbbb11f7e

import Mathlib
import Definitions.hex_24.hex_5e.Def_BalancedThreeStack
import Definitions.hex_2b.hex_cf.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_FlatBounds
import Definitions.hex_72.hex_9d.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_EffectiveArithmetic
import Definitions.hex_c2.hex_e0.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_RationalAlgorithms
import Definitions.hex_d6.hex_3a.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_EffectiveExp
import Definitions.hex_66.hex_4e.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_RecorderRules
import Definitions.hex_fe.hex_9e.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_PrefixCoding
import Definitions.hex_f0.hex_d4.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_BoxCoding
import Definitions.hex_b2.hex_18.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_Work
import Definitions.hex_23.hex_43.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_TimeRegularity
import Definitions.hex_2a.hex_63.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_FieldBounds
import Definitions.hex_1d.hex_b4.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_CompactFamilies
import Definitions.hex_93.hex_f1.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_ResidualRegularity

open OAI OAI.BalancedTransport OAI.BalancedTransport.Effectivity


theorem solution (n k : ℕ) : (k : ℝ) * error (n + k) ≤ error n := by
  unfold error
  have hk : (k : ℝ) ≤ 2 ^ k := by exact_mod_cast (Nat.lt_two_pow_self).le
  rw [pow_add]
  have h0 : (0:ℝ) ≤ (2:ℝ)⁻¹ ^ n := by positivity
  calc (k : ℝ) * ((2:ℝ)⁻¹ ^ n * (2:ℝ)⁻¹ ^ k) = (2:ℝ)⁻¹ ^ n * ((k:ℝ) * (2:ℝ)⁻¹ ^ k) := by ring
    _ ≤ (2:ℝ)⁻¹ ^ n * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ h0
        rw [inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)]; exact hk
    _ = _ := mul_one _

