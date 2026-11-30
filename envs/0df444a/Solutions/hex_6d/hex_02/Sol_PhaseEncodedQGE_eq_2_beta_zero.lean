-- Prove2me | solution 1 for PhaseEncodedQGE.eq_2_beta_zero
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-29T03:08:38.709574+00:00
-- url     : https://prove2.me/submissions/46967cdb-32c1-4b3d-af44-2dc2f395cac2

import Mathlib
import Definitions.hex_8b.hex_6f.Def_PhaseEncodedQGE_Circuit

set_option autoImplicit false
open PhaseEncodedQGE Matrix

lemma rot_zero' (P : Axis) : rot P 0 = 1 := by simp [rot]

lemma mixer_zero' {n : ℕ} (P : Axis) : (mixer P 0 : Matrix (Outcome n) (Outcome n) ℂ) = 1 := by
  ext x y
  simp only [mixer, Matrix.of_apply, rot_zero', Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨v, hv⟩ : ∃ v, x v ≠ y v := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv])

lemma norm_edge {n : ℕ} (G : SimpleGraph (Fin n)) (γ : ℝ) (x : Outcome n) : ‖edgePhase G γ x‖ = 1 := by
  unfold edgePhase
  rw [norm_prod]
  refine Finset.prod_eq_one (fun e _ => ?_)
  rw [Complex.norm_exp]
  simp

lemma born_zero {n : ℕ} (prep : Outcome n → ℂ) (P : Axis) (r : ℕ) (G : SimpleGraph (Fin n)) (γ : ℝ)
    (x : Outcome n) : born prep P r G γ 0 x = ‖prep x‖ ^ 2 := by
  unfold born circuitState
  rw [mixer_zero', Matrix.one_mul, edgeMat, Matrix.diagonal_pow, Matrix.mulVec_diagonal,
    Complex.normSq_eq_norm_sq, Pi.pow_apply, norm_mul, norm_pow, norm_edge, one_pow, one_mul]

theorem solution :
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsCubic G → ∀ (P : Axis) (r : ℕ) (η γ : ℝ)
      (x : Outcome n),
        born (degPrep G η) P r G γ 0 x =
          Real.cos (η / 2) ^ (2 * (defects x).card) *
            Real.sin (η / 2) ^ (2 * (n - (defects x).card))) ∧
    (∀ (n ℓ : ℕ) (η : ℝ), Real.cos (η / 2) ≠ 0 → Real.sin (η / 2) ≠ 0 → ℓ < n →
      (Real.cos (η / 2) ^ (2 * (ℓ + 1)) * Real.sin (η / 2) ^ (2 * (n - (ℓ + 1)))) /
          (Real.cos (η / 2) ^ (2 * ℓ) * Real.sin (η / 2) ^ (2 * (n - ℓ))) =
        Real.tan (η / 2) ^ (-2 : ℤ)) ∧
    |Real.tan ((23 / 8 : ℝ) / 2) ^ (-2 : ℤ) - 0.0180| < 5e-5 ∧
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsCubic G → ∀ (P : Axis) (r : ℕ) (γ : ℝ)
      (x : Outcome n), born (hadPrep n) P r G γ 0 x = (2 : ℝ)⁻¹ ^ n) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n G hG P r η γ x
    classical
    rw [born_zero]
    have hfac : ∀ v : Fin n, ‖rot .X (η * (degree G v : ℝ) / (maxDegree G : ℝ)) (x v) false‖ ^ 2 =
        if x v then Real.sin (η / 2) ^ 2 else Real.cos (η / 2) ^ 2 := by
      intro v
      have : Nonempty (Fin n) := ⟨v⟩
      have hmax : maxDegree G = 3 := by
        unfold maxDegree
        have : degree G = fun _ => 3 := funext hG
        rw [this]; exact Finset.sup_const Finset.univ_nonempty 3
      rw [hG v, hmax]
      have : η * ((3 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = η := by push_cast; field_simp
      rw [this]
      cases x v
      · simp [rot, pauli, QAlgorithms.pauliX]
        rw [show (η : ℂ) / 2 = ((η / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cos,
          Complex.norm_real, Real.norm_eq_abs, sq_abs]
      · simp [rot, pauli, QAlgorithms.pauliX, norm_mul]
        rw [show (η : ℂ) / 2 = ((η / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_sin,
          Complex.norm_real, Real.norm_eq_abs, sq_abs]
    unfold degPrep
    rw [norm_prod, ← Finset.prod_pow, Finset.prod_congr rfl (fun v _ => hfac v), Finset.prod_ite,
      Finset.prod_const, Finset.prod_const, mul_comm, ← pow_mul, ← pow_mul, mul_comm 2, mul_comm 2]
    have h1 : (Finset.univ.filter (fun v => ¬ x v = true)).card = (defects x).card := by
      unfold defects; congr 1; ext v; simp
    have h2 : (Finset.univ.filter (fun v => x v = true)).card = n - (defects x).card := by
      rw [← h1]
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (fun v => x v = true)
      rw [Finset.card_univ, Fintype.card_fin] at this
      omega
    rw [h1, h2]
    ring
  · intro n ℓ η hc hs hl
    have : n - ℓ = (n - (ℓ + 1)) + 1 := by omega
    rw [this, Real.tan_eq_sin_div_cos]
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by norm_num, _root_.zpow_neg, zpow_natCast]
    field_simp
    ring
  · have hpi1 := Real.pi_gt_d6
    have hpi2 := Real.pi_lt_d6
    set y := Real.pi / 2 - 23 / 16 with hy
    have hy1 : (0.133296 : ℝ) ≤ y := by rw [hy]; linarith
    have hy2 : y ≤ (0.1332965 : ℝ) := by rw [hy]; linarith
    have hy0 : 0 ≤ y := by linarith
    have habs : |y| ≤ 1 := by rw [abs_of_nonneg hy0]; linarith
    have hs := abs_le.mp (Real.sin_bound habs)
    have hc := abs_le.mp (Real.cos_bound habs)
    rw [abs_of_nonneg hy0] at hs hc
    have p2 := pow_le_pow_left₀ (by norm_num) hy1 2
    have p2' := pow_le_pow_left₀ hy0 hy2 2
    have p3 := pow_le_pow_left₀ (by norm_num) hy1 3
    have p3' := pow_le_pow_left₀ hy0 hy2 3
    have p4' := pow_le_pow_left₀ hy0 hy2 4
    have p5' := pow_le_pow_left₀ hy0 hy2 5
    norm_num at p2 p2' p3 p3' p4' p5'
    have hS1 : (0.1329 : ℝ) ≤ Real.sin y := by linarith [hs.1]
    have hS2 : Real.sin y ≤ 0.13291 := by linarith [hs.2]
    have hC1 : (0.99109 : ℝ) ≤ Real.cos y := by linarith [hc.1]
    have hC2 : Real.cos y ≤ 0.99114 := by linarith [hc.2]
    have harg : (23 / 8 : ℝ) / 2 = Real.pi / 2 - y := by rw [hy]; ring
    clear_value y
    have key : Real.tan ((23 / 8 : ℝ) / 2) ^ (-2 : ℤ) = (Real.sin y / Real.cos y) ^ 2 := by
      rw [harg, Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub,
        show (-2 : ℤ) = -((2 : ℕ) : ℤ) by norm_num, _root_.zpow_neg, zpow_natCast, ← inv_pow, inv_div]
    rw [key]
    have hq1 : (0.1329 / 0.99114 : ℝ) ≤ Real.sin y / Real.cos y := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]; nlinarith
    have hq2 : Real.sin y / Real.cos y ≤ (0.13291 / 0.99109 : ℝ) := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
    have hq3 := pow_le_pow_left₀ (by norm_num) hq1 2
    have hq4 := pow_le_pow_left₀ (le_trans (by norm_num) hq1) hq2 2
    generalize Real.sin y / Real.cos y = q at hq3 hq4 ⊢
    rw [abs_sub_lt_iff]
    norm_num at hq3 hq4 ⊢
    constructor <;> linarith
  · intro n G hG P r γ x
    rw [born_zero]
    unfold hadPrep
    rw [norm_pow, ← pow_mul, mul_comm, pow_mul, norm_inv]
    simp
