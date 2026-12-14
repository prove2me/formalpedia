-- Prove2me | solution 1 for TBSGStrategyIteration.l1_dist_ge_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:13:32.887655+00:00
-- url     : https://prove2.me/submissions/99328e51-f121-41b8-a1b9-a7aad0162288

import Mathlib
import Definitions.hex_3f.hex_e5.Def_TBSGStrategyIteration_modCost

open TBSGStrategyIteration

section

variable {S A : Type*} [Fintype S] [DecidableEq S] (G : Game S A)

omit [DecidableEq S] in
private lemma row_bound (a : A) (x : S → ℝ) (b : ℝ) (h : ∀ j, x j ≤ b) :
    ∑ j, G.P a j * x j ≤ b := by
  calc
    _ ≤ ∑ j, G.P a j * b :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (G.P_nonneg a j)
    _ = b := by rw [← Finset.sum_mul, G.P_sum_one, one_mul]

private lemma bellman (σ : Profile G) (i : S) :
    value G σ i = G.c (σ.act i) + G.γ * ∑ j, G.P (σ.act i) j * value G σ j := by
  -- The powers of the transition matrix do not increase the sup norm.
  have hpow (k : ℕ) : ‖(σ.transMat ^ k).mulVec σ.costVec‖ ≤ ‖σ.costVec‖ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
      intro j
      rw [Matrix.mulVec_apply_eq_sum]
      refine (norm_sum_le _ _).trans ?_
      simp only [Profile.transMat, norm_mul, Real.norm_eq_abs, abs_of_nonneg (G.P_nonneg _ _)]
      apply row_bound G
      intro l
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm _ l).trans ih
  let f := fun k : ℕ => G.γ ^ k • (σ.transMat ^ k).mulVec σ.costVec
  have hs : Summable f := by
    apply Summable.of_norm_bounded
      ((summable_geometric_of_lt_one G.γ_pos.le G.γ_lt_one).mul_right ‖σ.costVec‖)
    intro k
    dsimp only [f]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg G.γ_pos.le _)]
    exact mul_le_mul_of_nonneg_left (hpow k) (pow_nonneg G.γ_pos.le _)
  -- Apply the discounted transition map termwise to obtain the tail.
  have htail : HasSum (fun k => f (k + 1)) (G.γ • σ.transMat.mulVec (value G σ)) := by
    have step : (fun k => f (k + 1)) = (fun k => G.γ • σ.transMat.mulVecLin (f k)) := by
      funext k
      simp only [f, pow_succ', Matrix.mulVecLin_apply, Matrix.mulVec_smul,
        Matrix.mulVec_mulVec, mul_smul]
    rw [step]
    exact (hs.hasSum.map σ.transMat.mulVecLin
      σ.transMat.mulVecLin.continuous_of_finiteDimensional).const_smul G.γ
  have hval : value G σ = σ.costVec + G.γ • σ.transMat.mulVec (value G σ) := by
    calc
      _ = f 0 + ∑' k, f (k + 1) := hs.tsum_eq_zero_add
      _ = _ := by rw [htail.tsum_eq, show f 0 = σ.costVec by simp [f]]
  exact congrFun hval i

private lemma gap_eq (π σ : Profile G) (i : S) :
    value G σ i - value G π i = modCost G π (σ.act i) +
      G.γ * ∑ j, G.P (σ.act i) j * (value G σ j - value G π j) := by
  have hsrc : G.src (σ.act i) = i := by
    unfold Profile.act
    split
    · exact σ.1.act_mem _
    · exact σ.2.act_mem _
  rw [modCost, hsrc, bellman G σ i]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

end

theorem solution {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (G : Game S A) (π'' π' π : Profile G)
    (h₁ : value G π' ≤ value G π'') (h₂ : value G π ≤ value G π') (i₀ : S)
    (hmax : ∀ i : S, modCost G π (π''.act i) ≤ modCost G π (π''.act i₀))
    (hmem : ∃ i : S, π'.act i = π''.act i₀) :
    (1 - G.γ) / (Fintype.card S : ℝ) * ∑ i, |value G π'' i - value G π i| ≤
      ∑ i, |value G π' i - value G π i| := by
  let d := fun j => value G π'' j - value G π j
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ d ⟨i₀, Finset.mem_univ _⟩
  have hd (j : S) : d j ≤ d k := hk j (Finset.mem_univ j)
  have hcost : (1 - G.γ) * d k ≤ modCost G π (π''.act i₀) := by
    rw [sub_mul, one_mul, sub_le_iff_le_add]
    exact (gap_eq G π π'' k).le.trans (add_le_add (hmax k)
      (mul_le_mul_of_nonneg_left (row_bound G (π''.act k) d (d k) hd) G.γ_pos.le))
  obtain ⟨i, hi⟩ := hmem
  have hret : modCost G π (π''.act i₀) ≤ value G π' i - value G π i := by
    rw [← hi, gap_eq G π π' i]
    exact le_add_of_nonneg_right (mul_nonneg G.γ_pos.le
      (Finset.sum_nonneg fun j _ => mul_nonneg (G.P_nonneg _ j) (sub_nonneg.mpr (h₂ j))))
  have hsum : ∑ j, |value G π'' j - value G π j| ≤ (Fintype.card S : ℝ) * d k := by
    calc
      _ ≤ ∑ _j : S, d k := Finset.sum_le_sum fun j _ => by
        rw [abs_of_nonneg (sub_nonneg.mpr ((h₂ j).trans (h₁ j)))]
        exact hd j
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hn : (0 : ℝ) < Fintype.card S := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨i₀⟩)
  calc
    _ ≤ (1 - G.γ) / (Fintype.card S : ℝ) * ((Fintype.card S : ℝ) * d k) :=
      mul_le_mul_of_nonneg_left hsum (div_nonneg (sub_nonneg.mpr G.γ_lt_one.le) hn.le)
    _ = (1 - G.γ) * d k := by rw [← mul_assoc, div_mul_cancel₀ _ hn.ne']
    _ ≤ value G π' i - value G π i := hcost.trans hret
    _ ≤ |value G π' i - value G π i| := le_abs_self _
    _ ≤ ∑ j, |value G π' j - value G π j| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (value G π' j - value G π j))
        (Finset.mem_univ i)
