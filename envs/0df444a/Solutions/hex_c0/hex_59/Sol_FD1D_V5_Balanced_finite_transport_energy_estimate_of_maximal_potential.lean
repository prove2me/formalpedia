-- Prove2me | solution 1 for FD1D.V5.Balanced.finite_transport_energy_estimate_of_maximal_potential
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:54:27.875292+00:00
-- url     : https://prove2.me/submissions/7c6830f1-411b-42e9-ba23-916c052e456c

import Definitions.hex_66.hex_0a.Def_FD1D_V5_CostBounds
import Definitions.hex_a6.hex_38.Def_FD1D_V5_Balanced
import Theorems.hex_cd.hex_98.Thm_FD1D_FiniteLaw_expect_const
import Theorems.hex_6d.hex_5c.Thm_FD1D_FiniteLaw_expect_mono
import Theorems.hex_fc.hex_a3.Thm_FD1D_V5_Dynamics_master_energy_estimate
import Theorems.hex_5b.hex_37.Thm_FD1D_V5_Dynamics_stateRateEnergy_nonneg
attribute [local simp] FD1D.FiniteLaw.expect_const



set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Balanced
noncomputable section
open scoped BigOperators
variable {L m : ℕ}
namespace FD1D.V5.Balanced
theorem _root_.solution
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (haL : 2000 * (L : ℝ) ≤ a)
    (mu0 : FiniteLaw (InventoryState (DyadicNode L) m))
    (hmax : ∀ x : InventoryState (DyadicNode L) m,
      Dynamics.statePotential a x ≤
        mu0.expect (Dynamics.statePotential a))
    (T : ℕ) (hT : 0 < T) :
    (∑ t ∈ Finset.range T,
        ((Dynamics.kernel a ha hm).iterate t mu0).expect
          (Dynamics.stateTransportEnergy a)) / (T : ℝ) ≤
      501 * a ^ 2 / (m : ℝ) ^ 2 := by
  have hmaster :=
    Dynamics.master_energy_estimate a ha hm haL mu0 T hT
  have hdrop :
      (∑ t ∈ Finset.range T,
          ((Dynamics.kernel a ha hm).iterate t mu0).expect
            (Dynamics.stateTransportEnergy a)) / (T : ℝ) ≤
        (∑ t ∈ Finset.range T,
          ((Dynamics.kernel a ha hm).iterate t mu0).expect
            (Dynamics.combinedEnergy a)) / (T : ℝ) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Finset.sum_le_sum
    intro t ht
    apply FiniteLaw.expect_mono
    intro x
    unfold Dynamics.combinedEnergy
    have hH := Dynamics.stateRateEnergy_nonneg a x L
    nlinarith [sq_nonneg a]
  have hterminal :
      ((Dynamics.kernel a ha hm).iterate T mu0).expect
          (Dynamics.statePotential a) ≤
        mu0.expect (Dynamics.statePotential a) := by
    calc
      ((Dynamics.kernel a ha hm).iterate T mu0).expect
          (Dynamics.statePotential a) ≤
        ((Dynamics.kernel a ha hm).iterate T mu0).expect
          (fun _ => mu0.expect (Dynamics.statePotential a)) :=
        ((Dynamics.kernel a ha hm).iterate T mu0).expect_mono hmax
      _ = mu0.expect (Dynamics.statePotential a) :=
        FiniteLaw.expect_const _ _
  have hTreal : 0 < (T : ℝ) := by exact_mod_cast hT
  have hcoef : 0 ≤ 1000 * a / (T : ℝ) := by positivity
  calc
    (∑ t ∈ Finset.range T,
        ((Dynamics.kernel a ha hm).iterate t mu0).expect
          (Dynamics.stateTransportEnergy a)) / (T : ℝ) ≤
      (∑ t ∈ Finset.range T,
        ((Dynamics.kernel a ha hm).iterate t mu0).expect
          (Dynamics.combinedEnergy a)) / (T : ℝ) := hdrop
    _ ≤ 501 * a ^ 2 / (m : ℝ) ^ 2 +
        1000 * a / (T : ℝ) *
          (((Dynamics.kernel a ha hm).iterate T mu0).expect
              (Dynamics.statePotential a) -
            mu0.expect (Dynamics.statePotential a)) := hmaster
    _ ≤ 501 * a ^ 2 / (m : ℝ) ^ 2 := by
      have hdiff :
          ((Dynamics.kernel a ha hm).iterate T mu0).expect
                (Dynamics.statePotential a) -
              mu0.expect (Dynamics.statePotential a) ≤ 0 :=
        sub_nonpos.mpr hterminal
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hcoef hdiff]
end FD1D.V5.Balanced
