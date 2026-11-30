-- Prove2me | solution 1 for QuantumAdviceAmplification.Separation.lemma_2_1
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-29T15:19:44.34186+00:00
-- url     : https://prove2.me/submissions/2a61ec91-93f8-4c3f-b6bd-69fb2796e705

import Definitions.hex_d0.hex_74.Def_QuantumAdviceAmplification_Separation_parameters

open Real

theorem qa_logineq (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 2) :
    2 * (1 - 2 * t) ≤ Real.log (1 - t) - Real.log t := by
  let h : ℝ → ℝ := fun s => Real.log (1 - s) - Real.log s - 2 * (1 - 2 * s)
  have hanti : AntitoneOn h (Set.Icc t (1 / 2)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · intro s hs
      have hs0 : 0 < s := lt_of_lt_of_le ht0 hs.1
      have hs1 : 0 < 1 - s := by linarith [hs.2]
      apply ContinuousAt.continuousWithinAt
      have : ContinuousAt (fun s : ℝ => 1 - s) s := by fun_prop
      exact (((this.log hs1.ne').sub (Real.continuousAt_log hs0.ne'))).sub (by fun_prop)
    · intro s hs
      rw [interior_Icc] at hs
      have hs0 : 0 < s := lt_trans ht0 (lt_of_le_of_lt le_rfl hs.1) |>.trans_le' le_rfl
      have hs1 : 0 < 1 - s := by linarith [hs.2]
      apply DifferentiableAt.differentiableWithinAt
      have : DifferentiableAt ℝ (fun s : ℝ => 1 - s) s := by fun_prop
      exact ((this.log hs1.ne').sub (Real.differentiableAt_log hs0.ne')).sub (by fun_prop)
    · intro s hs
      rw [interior_Icc] at hs
      have hs0 : 0 < s := lt_of_le_of_lt ht0.le hs.1
      have hs1 : 0 < 1 - s := by linarith [hs.2]
      have hd : HasDerivAt h (-1 / (1 - s) - 1 / s + 4) s := by
        have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) s := by
          simpa using (hasDerivAt_id s).const_sub (1:ℝ)
        have h2 := (h1.log hs1.ne').sub (Real.hasDerivAt_log hs0.ne')
        have h3 : HasDerivAt (fun s : ℝ => 2 * (1 - 2 * s)) (-4) s := by
          have := (((hasDerivAt_id' s).const_mul (2:ℝ)).const_sub (1:ℝ)).const_mul (2:ℝ)
          exact this.congr_deriv (by norm_num)
        exact (h2.sub h3).congr_deriv (by simp only [one_div]; ring)
      rw [hd.deriv]
      have hprod : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1/2)]
      have hpos : 0 < s * (1 - s) := mul_pos hs0 hs1
      have : -1 / (1 - s) - 1 / s = -(1 / (s * (1 - s))) := by field_simp; ring
      rw [this]
      have : 4 ≤ 1 / (s * (1 - s)) := by rw [le_div_iff₀ hpos]; linarith
      linarith
  have := hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  simp only [h] at this
  norm_num at this
  linarith

theorem qa_key (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / 2) :
    2 * (b - a) * (1 - a - b) ≤ Real.binEntropy b - Real.binEntropy a := by
  let g : ℝ → ℝ := fun t => Real.binEntropy t - Real.binEntropy a - 2 * (t - a) * (1 - t - a)
  have hmono : MonotoneOn g (Set.Icc a (1 / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact (by fun_prop : Continuous g).continuousOn
    · intro s hs
      rw [interior_Icc] at hs
      have hs0 : 0 < s := lt_of_le_of_lt ha hs.1
      have hs1 : s ≠ 1 := by linarith [hs.2]
      apply DifferentiableAt.differentiableWithinAt
      exact (((Real.hasDerivAt_binEntropy hs0.ne' hs1).differentiableAt).sub_const _).sub
        (by fun_prop)
    · intro s hs
      rw [interior_Icc] at hs
      have hs0 : 0 < s := lt_of_le_of_lt ha hs.1
      have hs1 : s ≠ 1 := by linarith [hs.2]
      have hd : HasDerivAt g (Real.log (1 - s) - Real.log s - 2 * (1 - 2 * s)) s := by
        have h1 := (Real.hasDerivAt_binEntropy hs0.ne' hs1).sub_const (Real.binEntropy a)
        have h2 : HasDerivAt (fun t : ℝ => 2 * (t - a) * (1 - t - a)) (2 * (1 - 2 * s)) s := by
          have := (((hasDerivAt_id s).sub_const a).const_mul 2).mul
            (((hasDerivAt_const s (1:ℝ)).sub (hasDerivAt_id s)).sub_const a)
          exact this.congr_deriv (by simp; ring)
        exact h1.sub h2
      rw [hd.deriv]
      have := qa_logineq s hs0 hs.2.le
      linarith
  have := hmono ⟨le_rfl, hab.trans hb⟩ ⟨hab, hb⟩ hab
  simp only [g] at this
  simp at this
  linarith

open QuantumAdviceAmplification.Separation in
theorem solution (ε1 ε0 : ℝ) (h1 : 0 ≤ ε1) (h10 : ε1 ≤ ε0) (h0 : ε0 ≤ 1 / 2) :
    ε0 - ε1 ≤ Φ ε1 (H ε0 - H ε1) ∧
    ∀ θ : ℝ, H ε0 ≤ H ε1 + θ → ε0 ≤ ε1 + Φ ε1 θ := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK := qa_key ε1 ε0 h1 h10 h0
  have hΔ : H ε0 - H ε1 = (Real.binEntropy ε0 - Real.binEntropy ε1) / Real.log 2 := by
    simp only [H, QAlgorithms.binEntropy2]; ring
  have hκ0 : 0 ≤ Real.log 2 / 2 := by positivity
  have hκ2 : κ ^ 2 = Real.log 2 / 2 := by rw [κ, Real.sq_sqrt hκ0]
  have hδ : 0 ≤ ε0 - ε1 := by linarith
  have claim : ∀ η : ℝ, H ε0 - H ε1 ≤ η → ε0 - ε1 ≤ Φ ε1 η := by
    intro η hη
    rw [hΔ, div_le_iff₀ hl2] at hη
    have hη' : (ε0 - ε1) * (1 - ε1 - ε0) ≤ Real.log 2 / 2 * η := by nlinarith
    have hsq : ε0 - ε1 ≤ κ * Real.sqrt η := by
      rw [κ, ← Real.sqrt_mul hκ0]
      refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
      nlinarith
    unfold Φ
    split_ifs with he
    · exact hsq
    · have hlt : ε1 < 1 / 2 := lt_of_le_of_ne (h10.trans h0) he
      refine le_min hsq ?_
      rw [le_div_iff₀ (by linarith), hκ2]
      nlinarith
  refine ⟨claim _ le_rfl, fun θ hθ => ?_⟩
  have := claim θ (by linarith)
  linarith
