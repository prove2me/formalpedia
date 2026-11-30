-- Prove2me | solution 1 for O3.Stage9Certificate.ogmg_value_coefficients_telescope
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:44:11.050554+00:00
-- url     : https://prove2.me/submissions/0f080e88-28c2-45df-8c40-908f2911cafd

import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
import Definitions.hex_38.hex_aa.Def_O3_Stage9Certificate
import Theorems.hex_11.hex_46.Thm_O3_euclideanPhaseTrace_length
import Theorems.hex_35.hex_f7.Thm_O3_euclideanTrialTrace_length
import Theorems.hex_96.hex_68.Thm_O3_finiteDataOGMGTrace_length
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_59.hex_28.Thm_O3_stage9Kappa_zero
import Theorems.hex_80.hex_95.Thm_O3_stage9Theta_endpoint
import Theorems.hex_5e.hex_94.Thm_O3_stage9Theta_zero
attribute [local simp] O3.euclideanPhaseTrace_length
attribute [local simp] O3.euclideanTrialTrace_length
attribute [local simp] O3.finiteDataOGMGTrace_length
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right
attribute [local simp] O3.stage9Kappa_zero
attribute [local simp] O3.stage9Theta_endpoint
attribute [local simp] O3.stage9Theta_zero



set_option autoImplicit true
open O3
open O3.Stage9Certificate
namespace O3.Stage9Certificate
theorem _root_.solution (n : ℕ) (kappa psi : ℕ → ℝ)
    (hkappa0 : kappa 0 = 1) :
    (∑ i ∈ Finset.range n,
        kappa (i + 1) * (psi i - psi (i + 1))) +
      (∑ i ∈ Finset.range n,
        ogmgDelta kappa i * (psi n - psi i)) + psi n = psi 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hdelta :
          (∑ i ∈ Finset.range n, ogmgDelta kappa i) = kappa n - 1 := by
        rw [show (∑ i ∈ Finset.range n, ogmgDelta kappa i) =
            ∑ i ∈ Finset.range n, (kappa (i + 1) - kappa i) by rfl]
        rw [Finset.sum_range_sub, hkappa0]
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hrewrite :
          (∑ i ∈ Finset.range n,
              ogmgDelta kappa i * (psi (n + 1) - psi i)) =
            (∑ i ∈ Finset.range n,
              ogmgDelta kappa i * (psi n - psi i)) +
              (kappa n - 1) * (psi (n + 1) - psi n) := by
        calc
          (∑ i ∈ Finset.range n,
              ogmgDelta kappa i * (psi (n + 1) - psi i)) =
              ∑ i ∈ Finset.range n,
                (ogmgDelta kappa i * (psi n - psi i) +
                  ogmgDelta kappa i * (psi (n + 1) - psi n)) := by
                    apply Finset.sum_congr rfl
                    intro i _
                    ring
          _ = (∑ i ∈ Finset.range n,
                ogmgDelta kappa i * (psi n - psi i)) +
              ∑ i ∈ Finset.range n,
                ogmgDelta kappa i * (psi (n + 1) - psi n) := by
                  rw [Finset.sum_add_distrib]
          _ = (∑ i ∈ Finset.range n,
                ogmgDelta kappa i * (psi n - psi i)) +
              (kappa n - 1) * (psi (n + 1) - psi n) := by
                  rw [← Finset.sum_mul, hdelta]
      rw [hrewrite]
      rw [show ogmgDelta kappa n = kappa (n + 1) - kappa n by
        simp [ogmgDelta]]
      calc
        (∑ i ∈ Finset.range n,
              kappa (i + 1) * (psi i - psi (i + 1))) +
            kappa (n + 1) * (psi n - psi (n + 1)) +
          ((∑ i ∈ Finset.range n,
                ogmgDelta kappa i * (psi n - psi i)) +
              (kappa n - 1) * (psi (n + 1) - psi n) +
            (kappa (n + 1) - kappa n) *
              (psi (n + 1) - psi n)) +
          psi (n + 1) =
            ((∑ i ∈ Finset.range n,
                kappa (i + 1) * (psi i - psi (i + 1))) +
              (∑ i ∈ Finset.range n,
                ogmgDelta kappa i * (psi n - psi i)) + psi n) := by ring
        _ = psi 0 := ih
end O3.Stage9Certificate
