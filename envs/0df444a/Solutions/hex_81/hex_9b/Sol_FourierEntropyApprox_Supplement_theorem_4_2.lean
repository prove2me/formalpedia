-- Prove2me | solution 1 for FourierEntropyApprox.Supplement.theorem_4_2
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T16:50:44.730542+00:00
-- url     : https://prove2.me/submissions/f16268a3-336d-4c7c-89a1-ac9e72f83492

import Definitions.hex_9f.hex_62.Def_FourierEntropyApprox_entropyFun
import Theorems.hex_cd.hex_8e.Thm_FourierEntropyApprox_Supplement_theorem_4_1
import Theorems.hex_0e.hex_dd.Thm_FourierEntropyApprox_fact_2_1

open FourierEntropyApprox Set Filter
open scoped BigOperators Topology

private theorem spectralNorm_pos_of_nonzero {n : ℕ} {g : Cube n → ℂ} (hg : g ≠ 0) :
    0 < spectralNorm g ∧ 0 < l2NormSq g := by
  have hgx : ∃ x, g x ≠ 0 := by
    by_contra! h
    exact hg (funext h)
  obtain ⟨x, hx⟩ := hgx
  have hp : 0 < l2NormSq g := by
    unfold l2NormSq
    refine mul_pos (by positivity) ?_
    exact Finset.sum_pos' (fun y _ => sq_nonneg ‖g y‖)
      ⟨x, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr hx) _⟩
  have hself : cubeInner g g = (l2NormSq g : ℂ) := by
    simp only [cubeInner, avg, l2NormSq, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_sum, Complex.star_def,
      ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  refine ⟨?_, hp⟩
  by_contra! hL
  have hz (s : Finset (Fin n)) : ‖fourierCoeff g s‖ = 0 := by
    apply le_antisymm _ (norm_nonneg _)
    exact (Finset.single_le_sum (f := fun t => ‖fourierCoeff g t‖) (fun t _ => norm_nonneg _)
      (Finset.mem_univ s)).trans hL
  rw [fact_2_1] at hself
  simp [norm_eq_zero.mp (hz _)] at hself
  exact hp.ne' (Complex.ofReal_eq_zero.mp hself.symm)

private theorem power_derivative_at_two (a : ℝ) (ha : 0 ≤ a) :
    HasDerivAt (fun r : ℝ => a ^ r) (a ^ 2 * Real.log a) 2 := by
  rcases ha.eq_or_lt with rfl | ha
  · simp only [Real.log_zero, mul_zero]
    refine (hasDerivAt_const (2 : ℝ) (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 2 by norm_num)] with r hr
    exact Real.zero_rpow (ne_of_gt hr)
  · simpa [Real.rpow_two, mul_comm] using (hasDerivAt_id (2 : ℝ)).const_rpow ha

private theorem product_derivative_at_two {l p : ℝ} (hl : 0 < l) (hp : 0 < p) :
    HasDerivAt (fun r : ℝ => l ^ (2 - r) * p ^ (r - 1))
      (p * (Real.log p - Real.log l)) 2 := by
  have hleft := ((hasDerivAt_const (2 : ℝ) (c := (2 : ℝ))).sub
    (hasDerivAt_id (2 : ℝ))).const_rpow hl
  have hright := ((hasDerivAt_id (2 : ℝ)).sub
    (hasDerivAt_const (2 : ℝ) (c := (1 : ℝ)))).const_rpow hp
  have h := hleft.fun_mul hright
  change HasDerivAt (fun r : ℝ => l ^ (2 - r) * p ^ (r - 1))
    (Real.log l * (0 - 1) * l ^ ((2 : ℝ) - 2) * p ^ ((2 : ℝ) - 1) +
      l ^ ((2 : ℝ) - 2) * (Real.log p * (1 - 0) * p ^ ((2 : ℝ) - 1))) 2 at h
  convert h using 1
  norm_num [Real.rpow_zero, Real.rpow_one]
  ring

/-- Inequalities meeting at the right endpoint reverse order after taking left slopes. -/
private theorem derivative_le_of_le_left {A B : ℝ → ℝ} {a b : ℝ}
    (hA : HasDerivAt A a 2) (hB : HasDerivAt B b 2)
    (hle : ∀ r ∈ Ioo (1 : ℝ) 2, A r ≤ B r) (heq : A 2 = B 2) : b ≤ a := by
  have hnhds : 𝓝[Ioo (1 : ℝ) 2] (2 : ℝ) = 𝓝[<] (2 : ℝ) :=
    nhdsWithin_Ioo_eq_nhdsLT (by norm_num)
  have hslopes : ∀ᶠ r in 𝓝[<] (2 : ℝ), slope B 2 r ≤ slope A 2 r := by
    rw [← hnhds]
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [slope_def_field, slope_def_field, heq, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonpos_right (sub_le_sub_right (hle r hr) _)
      (inv_nonpos.mpr (sub_nonpos.mpr hr.2.le))
  exact le_of_tendsto_of_tendsto
    (hasDerivAt_iff_tendsto_slope_left_right.mp hB).1
    (hasDerivAt_iff_tendsto_slope_left_right.mp hA).1 hslopes

theorem solution (n m : ℕ) (f : Cube n → ℂ) (g : Fin m → Cube n → ℂ)
    (hf : f = ∑ i, g i) (hg : ∀ i, g i ≠ 0)
    (horth : ∀ i j, i ≠ j → cubeInner (g i) (g j) = 0) :
    entropyFun f ≤
      2 * ∑ i, l2NormSq (g i) * Real.logb 2 (spectralNorm (g i) / l2NormSq (g i)) := by
  let a (s : Finset (Fin n)) := ‖fourierCoeff f s‖
  let l (i : Fin m) := spectralNorm (g i)
  let p (i : Fin m) := l2NormSq (g i)
  have hl (i : Fin m) : 0 < l i := (spectralNorm_pos_of_nonzero (hg i)).1
  have hp (i : Fin m) : 0 < p i := (spectralNorm_pos_of_nonzero (hg i)).2
  have hA : HasDerivAt (fun r : ℝ => ∑ s, a s ^ r)
      (∑ s, a s ^ 2 * Real.log (a s)) 2 :=
    HasDerivAt.fun_sum (fun s _ => power_derivative_at_two (a s) (norm_nonneg _))
  have hB : HasDerivAt (fun r : ℝ => ∑ i, l i ^ (2 - r) * p i ^ (r - 1))
      (∑ i, p i * (Real.log (p i) - Real.log (l i))) 2 :=
    HasDerivAt.fun_sum (fun i _ => product_derivative_at_two (hl i) (hp i))
  obtain ⟨hle, heq⟩ := Supplement.theorem_4_1 n m f g hf hg horth
  have hderiv := derivative_le_of_le_left hA hB (fun r hr => hle r hr.1.le hr.2.le) heq
  have hentropy : entropyFun f = -2 / Real.log 2 * ∑ s, a s ^ 2 * Real.log (a s) := by
    unfold entropyFun
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    change Real.negMulLog (a s ^ 2) / Real.log 2 = _
    rw [Real.negMulLog, Real.log_pow]
    push_cast
    ring
  have hbound : (2 * ∑ i, p i * Real.logb 2 (l i / p i)) =
      -2 / Real.log 2 * ∑ i, p i * (Real.log (p i) - Real.log (l i)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Real.logb, Real.log_div (hl i).ne' (hp i).ne']
    ring
  change entropyFun f ≤ 2 * ∑ i, p i * Real.logb 2 (l i / p i)
  rw [hentropy, hbound]
  exact mul_le_mul_of_nonpos_left hderiv
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
