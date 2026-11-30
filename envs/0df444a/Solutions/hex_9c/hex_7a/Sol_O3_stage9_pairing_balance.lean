-- Prove2me | solution 1 for O3.stage9_pairing_balance
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:48:20.495999+00:00
-- url     : https://prove2.me/submissions/c32b93f5-802c-4854-ae22-146487e49a72

import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
import Definitions.hex_0e.hex_94.Def_O3_Stage9Telescoping
import Definitions.hex_38.hex_aa.Def_O3_Stage9Certificate
import Definitions.hex_0e.hex_16.Def_O3_Stage9Pairing
import Theorems.hex_7e.hex_52.Thm_O3_stage9_pairingAggregate_eq_edgeSum
import Theorems.hex_0f.hex_25.Thm_O3_Stage2RouteC_lpNorm_smul
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_36.hex_3a.Thm_O3_Stage2RouteD_pairing_smul_right
import Theorems.hex_11.hex_46.Thm_O3_euclideanPhaseTrace_length
import Theorems.hex_35.hex_f7.Thm_O3_euclideanTrialTrace_length
import Theorems.hex_96.hex_68.Thm_O3_finiteDataOGMGTrace_length
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_dc.hex_93.Thm_O3_stage9Delta_eq_kappa_div_theta
import Theorems.hex_a3.hex_cd.Thm_O3_stage9Kappa_eq_next_mul_one_sub_inv
import Theorems.hex_80.hex_cb.Thm_O3_stage9Kappa_mul_theta_sq
import Theorems.hex_59.hex_28.Thm_O3_stage9Kappa_zero
import Theorems.hex_ed.hex_73.Thm_O3_stage9P_endpoint
import Theorems.hex_32.hex_ba.Thm_O3_stage9P_one
import Theorems.hex_1d.hex_7f.Thm_O3_stage9P_quadratic_step
import Theorems.hex_99.hex_0c.Thm_O3_stage9P_succ
import Theorems.hex_df.hex_17.Thm_O3_stage9P_zero
import Theorems.hex_80.hex_95.Thm_O3_stage9Theta_endpoint
import Theorems.hex_2e.hex_bb.Thm_O3_stage9Theta_ne_zero
import Theorems.hex_c8.hex_41.Thm_O3_stage9Theta_pos
import Theorems.hex_5e.hex_94.Thm_O3_stage9Theta_zero
import Theorems.hex_f4.hex_58.Thm_O3_stage9_delta_gradient_sum
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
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
attribute [local simp] O3.stage9P_succ
attribute [local simp] O3.stage9P_zero
attribute [local simp] O3.stage9Theta_endpoint
attribute [local simp] O3.stage9Theta_zero



set_option autoImplicit true
open scoped BigOperators
open O3
namespace O3
theorem _root_.solution {d : ℕ}
    (n : ℕ) (hn : 1 ≤ n) (M : ℝ) (hM : M ≠ 0)
    (g v : ℕ → Vec d)
    (hvelocity : ∀ k, 1 ≤ k → k ≤ n →
      M • (v k - v (k - 1)) =
        (-stage9Theta n k) •
          (stage9P (stage9Theta n) g k + stage9P (stage9Theta n) g (k + 1))) :
    Stage9Certificate.ogmgPairingAggregate n (stage9Kappa n)
        (stage9PairTerm g v) =
      ((stage9Theta n 0) ^ 2 * (lpNorm 2 (g n)) ^ (2 : ℕ) -
          (lpNorm 2 (g 0)) ^ (2 : ℕ)) / (2 * M) := by
  let delta : ℕ → ℝ := stage9Delta n
  have hweighted : ∀ k, k ≤ n →
      stage9WeightedGradient delta g k =
        stage9Kappa n k • stage9P (stage9Theta n) g k := by
    intro k hk
    exact stage9_delta_gradient_sum n (stage9Theta n) (stage9Kappa n)
      delta g (stage9Theta_ne_zero n)
      (fun j hj ↦ stage9Delta_eq_kappa_div_theta hj)
      (fun j hj ↦ stage9Kappa_eq_next_mul_one_sub_inv hj) k hk
  have hedge := stage9_pairingAggregate_eq_edgeSum n (stage9Kappa n)
    delta g v (fun _ ↦ rfl) hweighted
  rw [hedge]
  have hterm : ∀ k ∈ Finset.range n,
      M * (stage9Kappa n (k + 1) *
        pairing (stage9P (stage9Theta n) g (k + 1) - g (k + 1))
          (v (k + 1) - v k)) =
      -stage9Kappa n (k + 1) * (stage9Theta n (k + 1)) ^ 2 *
        ((lpNorm 2 (stage9P (stage9Theta n) g (k + 1))) ^ (2 : ℕ) -
          (lpNorm 2 (stage9P (stage9Theta n) g (k + 2))) ^ (2 : ℕ)) := by
    intro k hk
    have hv := hvelocity (k + 1) (by omega) (by simpa using hk)
    have hpairv : M * pairing
        (stage9P (stage9Theta n) g (k + 1) - g (k + 1))
        (v (k + 1) - v k) =
      -stage9Theta n (k + 1) * pairing
        (stage9P (stage9Theta n) g (k + 1) - g (k + 1))
        (stage9P (stage9Theta n) g (k + 1) +
          stage9P (stage9Theta n) g (k + 2)) := by
      have hp := congrArg (fun x : Vec d ↦ pairing
        (stage9P (stage9Theta n) g (k + 1) - g (k + 1)) x) hv
      simpa only [Stage2RouteD.pairing_smul_right,
        Nat.add_sub_cancel, Nat.add_assoc] using hp
    have hquad := stage9P_quadratic_step
      (theta := stage9Theta n) (g := g)
      (k := k + 1) (stage9Theta_ne_zero n (k + 1))
    have hquad' : stage9Theta n (k + 1) * pairing
        (stage9P (stage9Theta n) g (k + 1) - g (k + 1))
        (stage9P (stage9Theta n) g (k + 1) +
          stage9P (stage9Theta n) g (k + 2)) =
      stage9Theta n (k + 1) ^ 2 *
        ((lpNorm 2 (stage9P (stage9Theta n) g (k + 1))) ^ (2 : ℕ) -
          (lpNorm 2 (stage9P (stage9Theta n) g (k + 2))) ^ (2 : ℕ)) := by
      simpa [Nat.add_assoc] using hquad
    calc
      M * (stage9Kappa n (k + 1) * pairing
          (stage9P (stage9Theta n) g (k + 1) - g (k + 1))
          (v (k + 1) - v k)) =
        stage9Kappa n (k + 1) *
          (M * pairing
            (stage9P (stage9Theta n) g (k + 1) - g (k + 1))
            (v (k + 1) - v k)) := by ring
      _ = stage9Kappa n (k + 1) *
          (-stage9Theta n (k + 1) * pairing
            (stage9P (stage9Theta n) g (k + 1) - g (k + 1))
            (stage9P (stage9Theta n) g (k + 1) +
              stage9P (stage9Theta n) g (k + 2))) := by rw [hpairv]
      _ = -stage9Kappa n (k + 1) *
          (stage9Theta n (k + 1) * pairing
            (stage9P (stage9Theta n) g (k + 1) - g (k + 1))
            (stage9P (stage9Theta n) g (k + 1) +
              stage9P (stage9Theta n) g (k + 2))) := by ring
      _ = _ := by rw [hquad']; ring
  have hsum : M * (∑ k ∈ Finset.range n,
      stage9Kappa n (k + 1) *
        pairing (stage9P (stage9Theta n) g (k + 1) - g (k + 1))
          (v (k + 1) - v k)) =
      ∑ k ∈ Finset.range n,
        (-stage9Kappa n (k + 1) * (stage9Theta n (k + 1)) ^ 2 *
          ((lpNorm 2 (stage9P (stage9Theta n) g (k + 1))) ^ (2 : ℕ) -
            (lpNorm 2 (stage9P (stage9Theta n) g (k + 2))) ^ (2 : ℕ))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    exact hterm
  let q : ℕ → ℝ := fun k ↦
    (lpNorm 2 (stage9P (stage9Theta n) g k)) ^ (2 : ℕ)
  have hsumFinal : M * (∑ k ∈ Finset.range n,
      stage9Kappa n (k + 1) *
        pairing (stage9P (stage9Theta n) g (k + 1) - g (k + 1))
          (v (k + 1) - v k)) =
      ((stage9Theta n 0) ^ 2 * (lpNorm 2 (g n)) ^ (2 : ℕ) -
        (lpNorm 2 (g 0)) ^ (2 : ℕ)) / 2 := by
    calc
      M * (∑ k ∈ Finset.range n,
          stage9Kappa n (k + 1) *
            pairing (stage9P (stage9Theta n) g (k + 1) - g (k + 1))
              (v (k + 1) - v k)) =
        ∑ k ∈ Finset.range n,
          (-stage9Kappa n (k + 1) * (stage9Theta n (k + 1)) ^ 2 *
            (q (k + 1) - q (k + 2))) := by simpa only [q] using hsum
      _ = ∑ k ∈ Finset.range n,
          (-(stage9Theta n 0) ^ 2 / 2) * (q (k + 1) - q (k + 2)) := by
            apply Finset.sum_congr rfl
            intro k _
            have hc := stage9Kappa_mul_theta_sq (n := n)
              (by omega : 1 ≤ k + 1)
            calc
              -stage9Kappa n (k + 1) * stage9Theta n (k + 1) ^ 2 *
                  (q (k + 1) - q (k + 2)) =
                -(stage9Kappa n (k + 1) * stage9Theta n (k + 1) ^ 2) *
                  (q (k + 1) - q (k + 2)) := by ring
              _ = _ := by rw [hc]; ring
      _ = (-(stage9Theta n 0) ^ 2 / 2) *
          ∑ k ∈ Finset.range n, (q (k + 1) - q (k + 2)) := by
            rw [Finset.mul_sum]
      _ = (-(stage9Theta n 0) ^ 2 / 2) * (q 1 - q (n + 1)) := by
            rw [Finset.sum_range_sub']
      _ = _ := by
        have hp1 := stage9P_one (theta := stage9Theta n) (g := g)
        have hpend := stage9P_endpoint (theta := stage9Theta n) (g := g)
          (stage9Theta_endpoint hn)
        simp only [q]
        rw [hpend, hp1, Stage2RouteC.lpNorm_smul (by norm_num)]
        have hθ0pos := stage9Theta_pos n 0
        rw [abs_of_pos (div_pos (by norm_num) hθ0pos)]
        field_simp [hθ0pos.ne']
        ring
  apply (eq_div_iff (mul_ne_zero (by norm_num) hM)).2
  calc
    (∑ k ∈ Finset.range n,
        stage9Kappa n (k + 1) *
          pairing (stage9P (stage9Theta n) g (k + 1) - g (k + 1))
            (v (k + 1) - v k)) * (2 * M) =
      2 * (M * (∑ k ∈ Finset.range n,
        stage9Kappa n (k + 1) *
          pairing (stage9P (stage9Theta n) g (k + 1) - g (k + 1))
            (v (k + 1) - v k))) := by ring
    _ = _ := by rw [hsumFinal]; ring
end O3
