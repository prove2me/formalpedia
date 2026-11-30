-- Prove2me | solution 1 for FD1D.V5.Dynamics.expect_combinedEnergy_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:40:29.901196+00:00
-- url     : https://prove2.me/submissions/d33cd08b-aa4a-42c3-bcd7-3a6b62ec3a83

import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Definitions.hex_4d.hex_ae.Def_FD1D_Expectations
import Definitions.hex_c1.hex_f5.Def_FD1D_V5_Energy
import Theorems.hex_76.hex_00.Thm_FD1D_V5_Dynamics_state_combinedEnergy_le_drift
import Theorems.hex_cd.hex_98.Thm_FD1D_FiniteLaw_expect_const
import Theorems.hex_57.hex_88.Thm_FD1D_FiniteLaw_expect_const_mul
import Theorems.hex_6d.hex_5c.Thm_FD1D_FiniteLaw_expect_mono
import Theorems.hex_27.hex_7f.Thm_FD1D_FiniteLaw_expect_sub
attribute [local simp] FD1D.FiniteLaw.expect_const



set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Dynamics
noncomputable section
open scoped BigOperators
variable {L m : ℕ}
namespace FD1D.V5.Dynamics
theorem _root_.solution
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (haL : 2000 * (L : ℝ) ≤ a)
    (μ : FiniteLaw (InventoryState (DyadicNode L) m)) :
    μ.expect (combinedEnergy a) ≤
      501 * a ^ 2 / (m : ℝ) ^ 2 +
        1000 * a *
          (μ.expect (stateDrift a) - μ.expect (stateRemainder a)) := by
  have hmono := μ.expect_mono
    (state_combinedEnergy_le_drift a ha hm haL)
  have hrewrite :
      μ.expect (fun x =>
          combinedEnergy a x - 501 * a ^ 2 / (m : ℝ) ^ 2) =
        μ.expect (combinedEnergy a) -
          501 * a ^ 2 / (m : ℝ) ^ 2 := by
    rw [μ.expect_sub, μ.expect_const]
  have hrewrite' :
      μ.expect (fun x =>
          1000 * a * (stateDrift a x - stateRemainder a x)) =
        1000 * a *
          (μ.expect (stateDrift a) - μ.expect (stateRemainder a)) := by
    rw [μ.expect_const_mul, μ.expect_sub]
  rw [hrewrite, hrewrite'] at hmono
  linarith
end FD1D.V5.Dynamics
