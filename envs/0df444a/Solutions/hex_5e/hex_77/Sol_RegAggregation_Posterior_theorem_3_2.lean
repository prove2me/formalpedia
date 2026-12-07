-- Prove2me | solution 1 for RegAggregation.Posterior.theorem_3_2
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T08:14:24.444476+00:00
-- url     : https://prove2.me/submissions/944e5375-11d6-4169-a5d4-fdfc96336bb9

import Mathlib
import Definitions.hex_fc.hex_d0.Def_RegAggregation_Posterior_Model

open RegAggregation
open RegAggregation.Posterior

theorem solution (K : ℕ) (hK : 2 ≤ K) (μ0 : ℝ) (θ : Fin 3 → ℝ) (hθ : θ ∈ PK K)
    (P : Fin K → ℝ) :
    spectrum ℝ (Lam K θ) = {eta1 K θ, eta2 θ} ∧
    lik K μ0 θ P =
      1 / Real.sqrt ((2 * Real.pi) ^ K * eta1 K θ * eta2 θ ^ (K - 1)) *
        Real.exp (-((K : ℝ) / 2) *
          (SP P / eta2 θ + (Pbar P - μ0 / Real.sqrt (1 - θ 1)) ^ 2 / eta1 K θ)) := by
            obtain ⟨h1, h2, h3⟩ := hθ
            have hK1 : (1 : ℝ) < K := by exact_mod_cast hK
            have hρ0 : 0 ≤ θ 2 := le_trans (le_max_left _ _) h1
            have hρ1 : ((K : ℝ) * θ 1 ^ 2 - θ 1) / ((K : ℝ) - 1) ≤ θ 2 := le_trans (le_max_right _ _) h1
            have hγ1 : θ 1 < 1 := by
              rw [div_le_iff₀ (by linarith)] at hρ1
              have := mul_lt_mul_of_pos_right h2 (sub_pos.mpr hK1)
              by_contra hcon
              push Not at hcon
              nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ K) (by linarith : (0:ℝ) ≤ θ 1))
                (by linarith : (0:ℝ) ≤ θ 1 - 1)]
            have hc : 0 < 1 - θ 1 := by linarith
            set J : Matrix (Fin K) (Fin K) ℝ := Matrix.of (fun _ _ => (1 : ℝ)) with hJ
            set e1 := eta1 K θ with he1
            set e2 := eta2 θ with he2
            set b := θ 2 / (1 - θ 1) with hb
            have he2pos : 0 < e2 := by rw [he2, eta2]; apply div_pos <;> linarith
            have he1pos : 0 < e1 := by
              rw [he1, eta1]; apply div_pos _ hc; nlinarith
            have he12 : e1 = e2 + K * b := by
              rw [he1, he2, hb, eta1, eta2]; field_simp; ring
            have hLam : Lam K θ = e2 • (1 : Matrix (Fin K) (Fin K) ℝ) + b • J := by
              ext i j
              simp only [Lam, he2, hb, eta2, hJ, Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply,
                Matrix.one_apply, smul_eq_mul]
              split_ifs <;> field_simp <;> ring
            have hdet : ∀ a c : ℝ, a ≠ 0 →
                (a • (1 : Matrix (Fin K) (Fin K) ℝ) + c • J).det = a ^ (K - 1) * (a + K * c) := by
              intro a c ha
              have : a • (1 : Matrix (Fin K) (Fin K) ℝ) + c • J =
                  a • (1 + Matrix.replicateCol (Fin 1) (fun _ => c / a) *
                    Matrix.replicateRow (Fin 1) (fun _ => (1 : ℝ))) := by
                ext i j
                simp only [hJ, Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply,
                  Matrix.one_apply, smul_eq_mul, Matrix.mul_apply, Matrix.replicateCol_apply,
                  Matrix.replicateRow_apply]
                simp
                split_ifs <;> (field_simp; try ring)
              rw [this, Matrix.det_smul, Matrix.det_one_add_mul_comm]
              simp [Matrix.det_unique, Matrix.mul_apply]
              obtain ⟨n, rfl⟩ : ∃ n, K = n + 1 := ⟨K - 1, by omega⟩
              simp [pow_succ]
              field_simp
            have hdet0 : ∀ c : ℝ, ((0:ℝ) • (1 : Matrix (Fin K) (Fin K) ℝ) + c • J).det = 0 := by
              intro c
              exact Matrix.det_zero_of_row_eq (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩)
                (by simp [Fin.ext_iff]) (by ext k; simp [hJ])
            constructor
            · ext r
              rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
                Algebra.algebraMap_eq_smul_one, hLam]
              have hr : r • (1 : Matrix (Fin K) (Fin K) ℝ) - (e2 • 1 + b • J) = (r - e2) • 1 + (-b) • J := by
                rw [sub_smul, neg_smul]; abel
              rw [hr]
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
              by_cases hre : r - e2 = 0
              · rw [hre, hdet0]; simp only [true_iff]; right; linarith
              · rw [hdet _ _ hre]
                constructor
                · intro h
                  rcases mul_eq_zero.mp h with h | h
                  · exact absurd (pow_eq_zero_iff (by omega) |>.mp h) hre
                  · left; linarith
                · rintro (h | h)
                  · rw [h, he12]; ring
                  · exact absurd (by linarith) hre
            · have hdetL : (Lam K θ).det = e1 * e2 ^ (K - 1) := by
                rw [hLam, hdet e2 b he2pos.ne', he12]; ring
              set y := -(b / (e2 * e1)) with hy
              have hJJ : J * J = (K : ℝ) • J := by
                ext i j; simp [hJ, Matrix.mul_apply]
              have hcoef : e2 * y + b * e2⁻¹ + b * y * K = 0 := by
                rw [hy]; field_simp; rw [he12]; ring
              have hinv : (Lam K θ)⁻¹ = e2⁻¹ • (1 : Matrix (Fin K) (Fin K) ℝ) + y • J := by
                apply Matrix.inv_eq_right_inv
                calc Lam K θ * (e2⁻¹ • (1 : Matrix (Fin K) (Fin K) ℝ) + y • J)
                    = (e2 * e2⁻¹) • (1 : Matrix (Fin K) (Fin K) ℝ)
                      + (e2 * y + b * e2⁻¹ + b * y * K) • J := by
                      rw [hLam]
                      simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
                        Matrix.mul_one, hJJ, smul_smul, add_smul]
                      module
                  _ = 1 := by rw [mul_inv_cancel₀ he2pos.ne', hcoef, zero_smul, one_smul, add_zero]
              set μ := μ0 / Real.sqrt (1 - θ 1) with hμ
              set w : Fin K → ℝ := P - fun _ => μ with hw
              have hJw : Matrix.mulVec J w = fun _ => ∑ k, w k := by
                ext i; simp [hJ, Matrix.mulVec, dotProduct]
              have hq : dotProduct w (Matrix.mulVec (e2⁻¹ • (1 : Matrix (Fin K) (Fin K) ℝ) + y • J) w)
                  = e2⁻¹ * ∑ k, w k ^ 2 + y * (∑ k, w k) ^ 2 := by
                simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
                  dotProduct_smul, smul_eq_mul, hJw]
                simp [dotProduct, sq, Finset.sum_mul]
              have hsw : ∑ k, w k = (∑ k, P k) - K * μ := by
                simp [hw, Finset.sum_sub_distrib]
              have hsw2 : ∑ k, w k ^ 2 = (∑ k, P k ^ 2) - 2 * μ * (∑ k, P k) + K * μ ^ 2 := by
                rw [hw]; simp only [Pi.sub_apply]
                rw [show ∑ k, (P k - μ) ^ 2 = ∑ k, (P k ^ 2 - 2 * μ * P k + μ ^ 2) from
                  Finset.sum_congr rfl (fun k _ => by ring)]
                rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
                simp
              unfold lik DKFAsymptotics.gaussianPDF
              rw [hdetL, hinv]
              change (Real.sqrt _)⁻¹ * Real.exp (-(dotProduct w _) / 2) = _
              rw [hq, hsw, hsw2, one_div]
              congr 1
              · rw [mul_assoc]
              congr 1
              unfold SP Pbar
              have hKpos : (0:ℝ) < K := by linarith
              rw [hy]
              field_simp
              rw [he12]
              ring
