-- Prove2me | solution 1 for O3.stage9_pairingAggregate_eq_edgeSum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:46:38.450022+00:00
-- url     : https://prove2.me/submissions/8fa772fb-0c82-45a1-bd0f-b3c532e97956

import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
import Definitions.hex_0e.hex_94.Def_O3_Stage9Telescoping
import Definitions.hex_38.hex_aa.Def_O3_Stage9Certificate
import Definitions.hex_0e.hex_16.Def_O3_Stage9Pairing
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_b9.hex_6c.Thm_O3_Stage2RouteD_pairing_smul_left
import Theorems.hex_11.hex_46.Thm_O3_euclideanPhaseTrace_length
import Theorems.hex_35.hex_f7.Thm_O3_euclideanTrialTrace_length
import Theorems.hex_96.hex_68.Thm_O3_finiteDataOGMGTrace_length
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_18.hex_76.Thm_O3_pairing_sub_left
import Theorems.hex_59.hex_28.Thm_O3_stage9Kappa_zero
import Theorems.hex_99.hex_0c.Thm_O3_stage9P_succ
import Theorems.hex_df.hex_17.Thm_O3_stage9P_zero
import Theorems.hex_80.hex_95.Thm_O3_stage9Theta_endpoint
import Theorems.hex_5e.hex_94.Thm_O3_stage9Theta_zero
import Theorems.hex_dd.hex_d8.Thm_O3_stage9_pairing_summation_by_parts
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
    (n : ℕ) (kappa delta : ℕ → ℝ) (g v : ℕ → Vec d)
    (hdelta : ∀ i, delta i = Stage9Certificate.ogmgDelta kappa i)
    (hweighted : ∀ k, k ≤ n →
      stage9WeightedGradient delta g k = kappa k • stage9P (stage9Theta n) g k) :
    Stage9Certificate.ogmgPairingAggregate n kappa (stage9PairTerm g v) =
      ∑ k ∈ Finset.range n,
        kappa (k + 1) *
          pairing (stage9P (stage9Theta n) g (k + 1) - g (k + 1))
            (v (k + 1) - v k) := by
  have hparts := stage9_pairing_summation_by_parts delta g v n
  have hsecond :
      (∑ i ∈ Finset.range n,
          Stage9Certificate.ogmgDelta kappa i *
            stage9PairTerm g v n i) =
        ∑ k ∈ Finset.range n,
          pairing (kappa (k + 1) • stage9P (stage9Theta n) g (k + 1))
            (v (k + 1) - v k) := by
    calc
      (∑ i ∈ Finset.range n,
          Stage9Certificate.ogmgDelta kappa i *
            stage9PairTerm g v n i) =
        ∑ i ∈ Finset.range n,
          delta i * pairing (g i) (v n - v i) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [hdelta]
            rfl
      _ = ∑ k ∈ Finset.range n,
          pairing (stage9WeightedGradient delta g (k + 1))
            (v (k + 1) - v k) := hparts
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [hweighted (k + 1) (by simpa using hk)]
  have hsecond' :
      (∑ i ∈ Finset.range n,
          Stage9Certificate.ogmgDelta kappa i *
            pairing (g i) (v n - v i)) =
        ∑ k ∈ Finset.range n,
          pairing (kappa (k + 1) • stage9P (stage9Theta n) g (k + 1))
            (v (k + 1) - v k) := by
    simpa only [stage9PairTerm] using hsecond
  unfold Stage9Certificate.ogmgPairingAggregate stage9PairTerm
  rw [hsecond', ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [Stage2RouteD.pairing_smul_left, pairing_sub_left]
  have hreverse : pairing (g (k + 1)) (v k - v (k + 1)) =
      -pairing (g (k + 1)) (v (k + 1) - v k) := by
    unfold pairing
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.sub_apply]
    ring
  rw [hreverse]
  ring
end O3
