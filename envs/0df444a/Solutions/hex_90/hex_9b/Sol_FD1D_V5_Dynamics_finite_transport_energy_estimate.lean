-- Prove2me | solution 1 for FD1D.V5.Dynamics.finite_transport_energy_estimate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:54:07.963884+00:00
-- url     : https://prove2.me/submissions/9d403435-e4df-45be-bec9-267be79dfadf

import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Definitions.hex_4d.hex_ae.Def_FD1D_Expectations
import Definitions.hex_c1.hex_f5.Def_FD1D_V5_Energy
import Theorems.hex_5b.hex_37.Thm_FD1D_V5_Dynamics_stateRateEnergy_nonneg
import Theorems.hex_fc.hex_a3.Thm_FD1D_V5_Dynamics_master_energy_estimate
import Theorems.hex_cd.hex_98.Thm_FD1D_FiniteLaw_expect_const
import Theorems.hex_6d.hex_5c.Thm_FD1D_FiniteLaw_expect_mono
import Theorems.hex_02.hex_cf.Thm_FD1D_FiniteLaw_expect_nonneg
import Theorems.hex_75.hex_38.Thm_FD1D_HierarchicalDynamics_statePotential_nonneg
import Theorems.hex_04.hex_66.Thm_FD1D_V5_Dynamics_statePotential_le_log_one_add_two_mul_div
import Theorems.hex_9f.hex_67.Thm_FD1D_V5_Dynamics_statePotential_nonneg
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
    (hbudget : Real.log (1 + 2 * (m : ℝ) / a) ≤ a / 2000)
    (μ₀ : FiniteLaw (InventoryState (DyadicNode L) m))
    (T : ℕ) (hT : 0 < T) :
    (∑ t ∈ Finset.range T,
        ((kernel a ha hm).iterate t μ₀).expect
          (stateTransportEnergy a)) / (T : ℝ) ≤
      501 * a ^ 2 / (m : ℝ) ^ 2 + a ^ 2 / (2 * (T : ℝ)) := by
  have hmaster :=
    master_energy_estimate a ha hm haL μ₀ T hT
  have hdrop :
      (∑ t ∈ Finset.range T,
          ((kernel a ha hm).iterate t μ₀).expect
            (stateTransportEnergy a)) / (T : ℝ) ≤
        (∑ t ∈ Finset.range T,
          ((kernel a ha hm).iterate t μ₀).expect
            (combinedEnergy a)) / (T : ℝ) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Finset.sum_le_sum
    intro t ht
    apply FiniteLaw.expect_mono
    intro x
    unfold combinedEnergy
    have hH := stateRateEnergy_nonneg a x L
    nlinarith [sq_nonneg a]
  have hPhiT :
      ((kernel a ha hm).iterate T μ₀).expect (statePotential a) ≤
        Real.log (1 + 2 * (m : ℝ) / a) := by
    calc
      ((kernel a ha hm).iterate T μ₀).expect (statePotential a) ≤
          ((kernel a ha hm).iterate T μ₀).expect
            (fun _ => Real.log (1 + 2 * (m : ℝ) / a)) :=
        ((kernel a ha hm).iterate T μ₀).expect_mono
          (statePotential_le_log_one_add_two_mul_div a ha)
      _ = _ := FiniteLaw.expect_const _ _
  have hPhi0 : 0 ≤ μ₀.expect (statePotential a) :=
    μ₀.expect_nonneg (statePotential_nonneg a ha)
  have hdiff :
      ((kernel a ha hm).iterate T μ₀).expect (statePotential a) -
          μ₀.expect (statePotential a) ≤ a / 2000 := by
    linarith
  have hTR : 0 < (T : ℝ) := by exact_mod_cast hT
  calc
    (∑ t ∈ Finset.range T,
        ((kernel a ha hm).iterate t μ₀).expect
          (stateTransportEnergy a)) / (T : ℝ)
        ≤ (∑ t ∈ Finset.range T,
          ((kernel a ha hm).iterate t μ₀).expect
            (combinedEnergy a)) / (T : ℝ) := hdrop
    _ ≤ 501 * a ^ 2 / (m : ℝ) ^ 2 +
        1000 * a / (T : ℝ) *
          (((kernel a ha hm).iterate T μ₀).expect (statePotential a) -
            μ₀.expect (statePotential a)) := hmaster
    _ ≤ 501 * a ^ 2 / (m : ℝ) ^ 2 +
          1000 * a / (T : ℝ) * (a / 2000) := by
      gcongr
    _ = 501 * a ^ 2 / (m : ℝ) ^ 2 +
          a ^ 2 / (2 * (T : ℝ)) := by
      field_simp [hTR.ne']
      ring
end FD1D.V5.Dynamics
