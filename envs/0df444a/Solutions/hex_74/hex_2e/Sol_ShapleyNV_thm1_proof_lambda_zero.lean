-- Prove2me | solution 1 for ShapleyNV.thm1_proof_lambda_zero
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:13:41.038461+00:00
-- url     : https://prove2.me/submissions/2b95e37b-b561-42ec-8e73-b5d8d0952a57

import Mathlib
import Definitions.hex_0f.hex_21.Def_ShapleyNV_nvCost
import Definitions.hex_9e.hex_94.Def_ShapleyNV_shapley

open MeasureTheory NNReal ENNReal

namespace ShapleyNV

private lemma nvCost_le_of_between (h b u v t z : ℝ) (hh : 0 ≤ h) (hb : 0 ≤ b)
    (hut : u ≤ t) (htv : t ≤ v) :
    nvCost h b t z ≤ max (nvCost h b u z) (nvCost h b v z) := by
  unfold nvCost
  by_cases htz : t ≤ z
  · rw [max_eq_right (sub_nonpos.mpr htz), max_eq_left (sub_nonneg.mpr htz)]
    simp only [mul_zero, zero_add]
    apply le_trans ?_ (le_max_left _ _)
    calc
      b * (z - t) ≤ b * (z - u) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_left hut z) hb
      _ ≤ b * max (z - u) 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) hb
      _ ≤ h * max (u - z) 0 + b * max (z - u) 0 :=
        le_add_of_nonneg_left (mul_nonneg hh (le_max_right _ _))
  · have hzt : z ≤ t := le_of_lt (lt_of_not_ge htz)
    rw [max_eq_left (sub_nonneg.mpr hzt), max_eq_right (sub_nonpos.mpr hzt)]
    simp only [mul_zero, add_zero]
    apply le_trans ?_ (le_max_right _ _)
    calc
      h * (t - z) ≤ h * (v - z) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_right htv z) hh
      _ ≤ h * max (v - z) 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) hh
      _ ≤ h * max (v - z) 0 + b * max (z - v) 0 :=
        le_add_of_nonneg_right (mul_nonneg hb (le_max_right _ _))

private lemma shapleyA_cost_bound {X : Type*} [MetricSpace X] (D : Data X)
    (h b : ℝ) (hh : 0 ≤ h) (hb : 0 ≤ b) (y : Fin D.K → ℝ)
    (j k : Fin D.K) (z : ℝ) (x : X) :
    nvCost h b (shapleyA D y j k x) z ≤
      max (nvCost h b (y j) z) (nvCost h b (y k) z) := by
  classical
  by_cases hjk : j = k
  · subst j
    simp [shapleyA]
  have hd : 0 < dist x (D.xhat j) + dist x (D.xhat k) := by
    have hne : D.xhat j ≠ D.xhat k := fun h => hjk (D.xhat_inj h)
    have hdist : 0 < dist (D.xhat j) (D.xhat k) := dist_pos.mpr hne
    have htri := dist_triangle (D.xhat j) x (D.xhat k)
    rw [dist_comm (D.xhat j) x] at htri
    linarith
  let a := dist x (D.xhat k) / (dist x (D.xhat j) + dist x (D.xhat k))
  let c := dist x (D.xhat j) / (dist x (D.xhat j) + dist x (D.xhat k))
  have ha : 0 ≤ a := div_nonneg dist_nonneg hd.le
  have hc : 0 ≤ c := div_nonneg dist_nonneg hd.le
  have hac : a + c = 1 := by
    dsimp [a, c]
    rw [← add_div, add_comm (dist x (D.xhat k)), div_self hd.ne']
  have havg : shapleyA D y j k x = a * y j + c * y k := by
    simp [shapleyA, hjk, a, c]
  rw [havg]
  rcases le_total (y j) (y k) with hy | hy
  · apply nvCost_le_of_between h b (y j) (y k) _ z hh hb
    · calc
        y j = a * y j + c * y j := by rw [← add_mul, hac, one_mul]
        _ ≤ a * y j + c * y k := add_le_add le_rfl (mul_le_mul_of_nonneg_left hy hc)
    · calc
        a * y j + c * y k ≤ a * y k + c * y k :=
          add_le_add (mul_le_mul_of_nonneg_left hy ha) le_rfl
        _ = y k := by rw [← add_mul, hac, one_mul]
  · rw [max_comm]
    apply nvCost_le_of_between h b (y k) (y j) _ z hh hb
    · calc
        y k = a * y k + c * y k := by rw [← add_mul, hac, one_mul]
        _ ≤ a * y j + c * y k := add_le_add (mul_le_mul_of_nonneg_left hy ha) le_rfl
    · calc
        a * y j + c * y k ≤ a * y j + c * y j :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hy hc)
        _ = y j := by rw [← add_mul, hac, one_mul]

end ShapleyNV

open ShapleyNV

theorem solution {X : Type*} [MetricSpace X] (D : Data X) (h b : ℝ)
    (hb : 0 < b) (hh : 0 ≤ h) (hhb : h ≤ b) (y : Fin D.K → ℝ)
    (hy : ∀ k, 0 ≤ y k) (z : ℝ) (x : X) :
    nvCost h b (shapley D y x) z ≤
      Finset.univ.sup' D.univ_nonempty (fun k => nvCost h b (y k) z) := by
  classical
  obtain ⟨j, hj, hej⟩ := Finset.exists_mem_eq_inf' D.univ_nonempty
    (fun j => Finset.univ.sup' D.univ_nonempty (fun k => shapleyA D y j k x))
  obtain ⟨k, hk, hek⟩ := Finset.exists_mem_eq_sup' D.univ_nonempty
    (fun k => shapleyA D y j k x)
  unfold shapley
  rw [hej, hek]
  apply (shapleyA_cost_bound D h b hh hb.le y j k z x).trans
  exact max_le (Finset.le_sup' (fun i => nvCost h b (y i) z) hj)
    (Finset.le_sup' (fun i => nvCost h b (y i) z) hk)
