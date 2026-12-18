-- Prove2me | solution 1 for AdessoEoF.eq_S63
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:56:03.736762+00:00
-- url     : https://prove2.me/submissions/94b8f7eb-9a18-4415-a15e-78be50b28f61
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_e5.hex_85.Def_AdessoEoF_Scalars
import Definitions.hex_e7.hex_74.Def_AdessoEoF_Fock
import Theorems.hex_b5.hex_58.Thm_AdessoEoF_theorem_1

set_option autoImplicit false

open scoped ENNReal
open AdessoEoF Filter Topology

namespace WS63

lemma gFun_nonneg (y : ℝ) (hy : 0 ≤ y) : 0 ≤ gFun y := by
  unfold gFun Real.negMulLog
  rcases eq_or_lt_of_le hy with h | h
  · subst h; simp
  · have h1 : Real.log y < Real.log (y + 1) := Real.log_lt_log h (by linarith)
    have h2 : 0 ≤ Real.log (y + 1) := Real.log_nonneg (by linarith)
    nlinarith

lemma calE_nonneg (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) : 0 ≤ calE q :=
  gFun_nonneg _ (div_nonneg (sq_nonneg q) (by nlinarith))

lemma calE_zero : calE 0 = 0 := by simp [calE, gFun]

lemma calE_contAt (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) : ContinuousAt calE t := by
  unfold calE gFun
  have hden : (1 : ℝ) - t ^ 2 ≠ 0 := by nlinarith
  have hy : ContinuousAt (fun q : ℝ => q ^ 2 / (1 - q ^ 2)) t :=
    ((continuous_pow 2).continuousAt).div (continuous_const.sub (continuous_pow 2)).continuousAt hden
  exact (Real.continuous_negMulLog.continuousAt.comp hy).sub
    (Real.continuous_negMulLog.continuousAt.comp (hy.add continuousAt_const))

lemma dt_contAt (t q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) : ContinuousAt (dt t) q := by
  unfold dt
  have hden : (1 : ℝ) - q ^ 2 ≠ 0 := by nlinarith
  exact ((continuous_const.sub (continuous_const.mul continuous_id)).pow 2).continuousAt.div
    (continuous_const.sub (continuous_pow 2)).continuousAt hden

end WS63

open WS63 in
theorem solution (ψ : TwoModeIdx → ℂ) (hψ : IsUnitVec ψ) (hE : energyVec ψ < ⊤) (q t : ℝ)
    (hq0 : 0 ≤ q) (hqt : q ≤ t) (hq1 : q < 1) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hent : entEntropy ψ ≤ ENNReal.ofReal (calE q)) :
    ENNReal.ofReal (dt t q) ≤ eprExp false t () () ψ := by
  have hT := (AdessoEoF.theorem_1 ψ hψ hE).1
  by_cases hD : eprExp false t () () ψ = ⊤
  · rw [hD]; exact le_top
  set Dr := (eprExp false t () () ψ).toReal with hDrdef
  have hDeq : eprExp false t () () ψ = ENNReal.ofReal Dr := (ENNReal.ofReal_toReal hD).symm
  have hDr0 : 0 ≤ Dr := ENNReal.toReal_nonneg
  have hEtop : entEntropy ψ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hent
  set Er := (entEntropy ψ).toReal with hErdef
  have hEeq : entEntropy ψ = ENNReal.ofReal Er := (ENNReal.ofReal_toReal hEtop).symm
  have hEr0 : 0 ≤ Er := ENNReal.toReal_nonneg
  have hEr : Er ≤ calE q := by
    rw [hEeq] at hent
    exact (ENNReal.ofReal_le_ofReal_iff (calE_nonneg q hq0 hq1)).mp hent
  have key : ∀ q', 0 < q' → q' < t → calE q' + lam q' t * dt t q' ≤ Er + lam q' t * Dr := by
    intro q' h1 h2
    obtain ⟨hl, h⟩ := hT q' t h1 h2 ht1
    rw [hEeq, hDeq, ← ENNReal.ofReal_mul hl.le, ← ENNReal.ofReal_add hEr0 (mul_nonneg hl.le hDr0)] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by have := hl.le; positivity)).mp h
  have hlam : ∀ q', 0 < q' → q' < t → 0 < lam q' t := fun q' h1 h2 => (hT q' t h1 h2 ht1).1
  rw [hDeq]
  apply ENNReal.ofReal_le_ofReal
  rcases eq_or_lt_of_le hq0 with hq | hq
  · -- `q = 0`: the separable boundary, by the limit `q' → 0⁺`
    rw [← hq] at hEr ⊢
    rw [calE_zero] at hEr
    have hb : ∀ q', 0 < q' → q' < t → dt t q' ≤ Dr := by
      intro q' h1 h2
      have h3 := key q' h1 h2
      have hc := calE_nonneg q' h1.le (by linarith)
      have hl := hlam q' h1 h2
      have h4 : lam q' t * dt t q' ≤ lam q' t * Dr := by linarith
      exact le_of_mul_le_mul_left h4 hl
    have hseq : Tendsto (fun n : ℕ => t / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have := tendsto_const_div_atTop_nhds_zero_nat t
      have h2 : Tendsto (fun n : ℕ => (n + 2 : ℕ)) atTop atTop := tendsto_add_atTop_nat 2
      have h3 := this.comp h2
      refine h3.congr (fun n => ?_)
      simp
    have hlim : Tendsto (fun n : ℕ => dt t (t / ((n : ℝ) + 2))) atTop (𝓝 (dt t 0)) :=
      (dt_contAt t 0 le_rfl (by norm_num)).tendsto.comp hseq
    refine le_of_tendsto' hlim (fun n => hb _ (by positivity) ?_)
    rw [div_lt_iff₀ (by positivity)]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  · rcases eq_or_lt_of_le hqt with hqt' | hqt'
    · -- `q = t < 1`: by the limit `q' → t⁻`
      subst hqt'
      have ht1' : q < 1 := hq1
      set f : ℝ → ℝ := fun q' => dt q q' - (calE q - calE q') * ((q - q') * (1 - q * q')) /
        (-2 * q' * Real.log q') with hfdef
      have hb : ∀ q', 0 < q' → q' < q → f q' ≤ Dr := by
        intro q' h1 h2
        have h3 := key q' h1 h2
        have hl := hlam q' h1 h2
        have hlog : Real.log q' < 0 := Real.log_neg h1 (by linarith)
        have hden : 0 < -2 * q' * Real.log q' := by nlinarith
        have hlamv : lam q' q = -2 * q' * Real.log q' / ((q - q') * (1 - q * q')) := rfl
        have hp1 : 0 < q - q' := by linarith
        have hp2 : 0 < 1 - q * q' := by nlinarith
        have h4 : lam q' q * (dt q q' - Dr) ≤ calE q - calE q' := by nlinarith
        simp only [hfdef]
        rw [hlamv] at h4
        have h5 : dt q q' - Dr ≤ (calE q - calE q') * ((q - q') * (1 - q * q')) /
            (-2 * q' * Real.log q') := by
          rw [le_div_iff₀ hden]
          have hne1 : (q - q') ≠ 0 := hp1.ne'
          have hne2 : (1 - q * q') ≠ 0 := hp2.ne'
          have hne3 : (1 - q' * q) ≠ 0 := by rw [mul_comm]; exact hne2
          have e : -2 * q' * Real.log q' / ((q - q') * (1 - q * q')) * (dt q q' - Dr) *
              ((q - q') * (1 - q * q')) = (dt q q' - Dr) * (-2 * q' * Real.log q') := by
            field_simp
          have hpos : 0 < (q - q') * (1 - q * q') := mul_pos hp1 hp2
          nlinarith [mul_le_mul_of_nonneg_right h4 hpos.le]
        linarith
      have hlog0 : Real.log q < 0 := Real.log_neg hq hq1
      have hcont : ContinuousAt f q := by
        simp only [hfdef]
        refine (dt_contAt q q hq.le hq1).sub ?_
        refine ContinuousAt.div ?_ ?_ ?_
        · exact (continuousAt_const.sub (calE_contAt q hq.le hq1)).mul
            ((continuousAt_const.sub continuousAt_id).mul
              (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)))
        · exact (continuousAt_const.mul continuousAt_id).mul
            (Real.continuousAt_log hq.ne')
        · nlinarith
      have hfq : f q = dt q q := by simp [hfdef]
      have hseq : Tendsto (fun n : ℕ => q - q / ((n : ℝ) + 2)) atTop (𝓝 q) := by
        have := tendsto_const_div_atTop_nhds_zero_nat q
        have h2 : Tendsto (fun n : ℕ => (n + 2 : ℕ)) atTop atTop := tendsto_add_atTop_nat 2
        have h3 := (this.comp h2).const_sub q
        rw [sub_zero] at h3
        refine h3.congr (fun n => ?_)
        simp
      have hlim : Tendsto (fun n : ℕ => f (q - q / ((n : ℝ) + 2))) atTop (𝓝 (f q)) :=
        hcont.tendsto.comp hseq
      rw [hfq] at hlim
      refine le_of_tendsto' hlim (fun n => hb _ ?_ ?_)
      · have : q / ((n : ℝ) + 2) < q := by
          rw [div_lt_iff₀ (by positivity)]
          have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          nlinarith
        linarith
      · have : 0 < q / ((n : ℝ) + 2) := by positivity
        linarith
    · -- `0 < q < t`: directly
      have h3 := key q hq hqt'
      have hl := hlam q hq hqt'
      have h4 : lam q t * dt t q ≤ lam q t * Dr := by linarith
      exact le_of_mul_le_mul_left h4 hl
