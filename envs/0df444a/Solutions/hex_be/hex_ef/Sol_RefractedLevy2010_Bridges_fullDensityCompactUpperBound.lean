-- Prove2me | solution 1 for RefractedLevy2010.Bridges.fullDensityCompactUpperBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:00:53.051389+00:00
-- url     : https://prove2.me/submissions/8c9dc377-679f-4a1c-9a28-be974ee0f986

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_46.hex_a6.Thm_RefractedLevy2010_Bridges_refractedKernelNonnegative
import Theorems.hex_72.hex_3c.Thm_RefractedLevy2010_Bridges_scaleDerivativeTailFormula
import Theorems.hex_33.hex_9b.Thm_RefractedLevy2010_Bridges_translateTailLaplace
import Theorems.hex_7f.hex_6a.Thm_LoeffenRenaud2010_Bridges_weighted_laplace_tail_bound

open MeasureTheory Set Filter RefractedLevy2010 AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 750000

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    (𝓕n : ℕ → Filtration ℝ≥0 mΩ) (Xn : ∀ n, SpectrallyNegativeLevy P (𝓕n n))
    (hXn : ∀ n, ¬ ((Xn n).BoundedVariation ∧ (Xn n).drift ≤ 0))
    (q : ℝ) (hq : 0 ≤ q) (Wn Vn : ℕ → ℝ → ℝ)
    (hWn : ∀ n, IsScaleFunction (Xn n) q (Wn n))
    (δ b x l : ℝ) (hδ : 0 < δ)
    (hVn : ∀ n, IsScale (fun θ => (Xn n).ψ θ - δ*θ) q (Vn n))
    (pn rn : ℕ → ℝ) (r s : ℝ) (hs : 0 ≤ s) (hsr : s < r)
    (hR : Tendsto rn atTop (𝓝 r))
    (C M : ℝ) (hC : 0 < C) (hM : 0 < M)
    (hCn : ∀ᶠ n in atTop, |h (Vn n) δ b (pn n) x * Real.exp (-pn n*b) *
      (rn n-pn n) / pn n| ≤ C)
    (hIn : ∀ᶠ n in atTop, IntegrableOn (fun z => Real.exp (-s*z)*Wn n z) (Ioi 0))
    (hMn : ∀ᶠ n in atTop, (∫ z in Ioi (0 : ℝ), Real.exp (-s*z)*Wn n z) ≤ M) :
    ∃ B : ℝ, ∀ᶠ n in atTop, ∀ y ≥ l, fullDensity (Wn n) (Vn n) δ b (pn n) (rn n) x y ≤ B := by
  let R := r+1
  let K := max 0 (b-l)
  have hR0 : 0 ≤ R := by dsimp [R]; linarith
  have hK : 0 ≤ K := le_max_left _ _
  let M₂ := Real.exp (R*K)*(R*M)
  have hM₂ : 0 ≤ M₂ := mul_nonneg (Real.exp_pos _).le (mul_nonneg hR0 hM.le)
  refine ⟨C*(1/δ+M₂),?_⟩
  filter_upwards [hCn,hIn,hMn,(tendsto_order.mp hR).1 s hsr,
    (tendsto_order.mp hR).2 R (by dsimp [R]; linarith)] with n hcn hin hmn hLow hHigh
  intro y hy
  let p := pn n
  let ρ := rn n
  let W := Wn n
  let V := Vn n
  have hρ : 0 < ρ := hs.trans_lt hLow
  have hWn' (z : ℝ) : 0 ≤ W z := by
    by_cases hz : 0 ≤ z
    · exact (hWn n).2.1 z hz
    · change 0 ≤ Wn n z; rw [(hWn n).1 z (lt_of_not_ge hz)]
  have hVn' (z : ℝ) : 0 ≤ V z := by
    by_cases hz : 0 ≤ z
    · exact (hVn n).2.1 z hz
    · change 0 ≤ Vn n z; rw [(hVn n).1 z (lt_of_not_ge hz)]
  have hWm : Monotone W := by
    intro i j hij
    by_cases hj : j < 0
    · change Wn n i ≤ Wn n j; rw [(hWn n).1 i (hij.trans_lt hj),(hWn n).1 j hj]
    by_cases hi : i < 0
    · change Wn n i ≤ Wn n j; rw [(hWn n).1 i hi]
      exact hWn' j
    exact (hWn n).2.2.2.1 (mem_Ici.mpr (le_of_not_gt hi)) (mem_Ici.mpr (le_of_not_gt hj)) hij
  have hk := Bridges.refractedKernelNonnegative W V δ b x y hδ.le hWm hWn' hVn' (hVn n).1
  let c := if b ≤ y then Real.exp (-ρ*(y-b))/δ else
    Real.exp (ρ*b)*tailLaplace (fun z => deriv W (z-y)) ρ b
  have hc0 : 0 ≤ c := by
    dsimp only [c]
    split
    · positivity
    · exact mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ =>
        mul_nonneg (Real.exp_pos _).le hWm.deriv_nonneg)
  have hcB : c ≤ 1/δ+M₂ := by
    by_cases hby : b ≤ y
    · have H : Real.exp (-ρ*(y-b)) ≤ 1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hρ.le) (sub_nonneg.mpr hby))
      dsimp only [c]; rw [if_pos hby]
      exact (div_le_div_of_nonneg_right H hδ.le).trans (le_add_of_nonneg_right hM₂)
    · let c₀ := b-y
      have hc₀ : 0 ≤ c₀ := sub_nonneg.mpr (le_of_not_ge hby)
      have hCK : c₀ ≤ K := (sub_le_sub_left hy b).trans (le_max_right _ _)
      obtain ⟨hIρ,hWρ⟩ := LoeffenRenaud2010.Bridges.weighted_laplace_tail_bound W s ρ c₀
        hLow.le hc₀ (fun _ _ => hWn' _) hin
      have hTailW : tailLaplace W ρ c₀ ≤ M := hWρ.trans
        ((mul_le_mul_of_nonneg_left hmn (Real.exp_pos _).le).trans
          (mul_le_of_le_one_left hM.le (Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr hLow.le)) hc₀))))
      obtain ⟨hInt,hF⟩ := Bridges.scaleDerivativeTailFormula (Xn n) (hXn n) q hq W (hWn n) c₀ ρ hc₀ hρ hIρ
      have hS : b + -y = c₀ := by dsimp [c₀]; ring
      have hNN : IntegrableOn (fun z => Real.exp (-ρ*z)*deriv W z) (Ioi (-y + b)) := by rw [show -y + b = c₀ from by rw [add_comm,hS]]; exact hInt
      have hT := (Bridges.translateTailLaplace (deriv W) ρ (-y) b hNN).2
      have hCeq : c = Real.exp (ρ*c₀)*tailLaplace (deriv W) ρ c₀ := by
        rw [show c = Real.exp (ρ*b)*tailLaplace (fun z => deriv W (z-y)) ρ b from if_neg hby]
        rw [show tailLaplace (fun z => deriv W (z-y)) ρ b =
            Real.exp (-ρ*y)*tailLaplace (deriv W) ρ c₀ from by
          simpa only [sub_eq_add_neg,add_comm,hS,mul_neg,neg_mul] using hT]
        rw [← mul_assoc,← Real.exp_add]
        congr 2
        dsimp [c₀]
        ring
      have hD : tailLaplace (deriv W) ρ c₀ ≤ R*M := by
        rw [hF]
        refine (sub_le_self _ (mul_nonneg (Real.exp_pos _).le (hWn' _))).trans ?_
        exact (mul_le_mul_of_nonneg_left hTailW hρ.le).trans
          (mul_le_mul_of_nonneg_right hHigh.le hM.le)
      rw [hCeq]
      have hExp : Real.exp (ρ*c₀) ≤ Real.exp (R*K) :=
        Real.exp_le_exp.mpr (mul_le_mul hHigh.le hCK hc₀ hR0)
      exact ((mul_le_mul_of_nonneg_left hD (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_right hExp (mul_nonneg hR0 hM.le))).trans
        (le_add_of_nonneg_left (div_nonneg zero_le_one hδ.le))
  change h V δ b p x * Real.exp (-p*b) * (ρ-p) / p * c - kernel W V δ b x y ≤ _
  exact (sub_le_self _ hk).trans (mul_le_mul
    ((le_abs_self _).trans hcn) hcB hc0 hC.le)
