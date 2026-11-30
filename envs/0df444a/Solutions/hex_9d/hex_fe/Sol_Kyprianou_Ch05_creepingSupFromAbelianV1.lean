-- Prove2me | solution 1 for Kyprianou.Ch05.creepingSupFromAbelianV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T23:25:42.253284+00:00
-- url     : https://prove2.me/submissions/4bb3773d-30b8-42fc-9b3b-79181e925ded

import Mathlib
import Theorems.hex_dc.hex_86.Thm_AvramDividend_Classical_positiveLIntegral_exp_neg_mul_Ioi
open MeasureTheory Filter Set
open scoped ENNReal Topology
set_option autoImplicit false
/-- Normalised exponential averages force every positive neighbourhood supremum to equal one. -/
theorem solution
    (p : ℝ → ℝ) (hp : ∀ x : ℝ, 0 < x → p x ∈ Icc 0 1)
    (hLim : Tendsto (fun θ : ℝ => θ *
      (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (p x) *
        ENNReal.ofReal (Real.exp (-θ * x))).toReal) atTop (nhds 1)) :
    ∀ ε : ℝ, 0 < ε → sSup (p '' Ioo (0 : ℝ) ε) = 1 := by
  intro ε hε
  let S := sSup (p '' Ioo (0 : ℝ) ε)
  have hbd : BddAbove (p '' Ioo (0 : ℝ) ε) := by
    refine ⟨1, ?_⟩
    rintro y ⟨x, hx, rfl⟩
    exact (hp x hx.1).2
  have hmem : ε / 2 ∈ Ioo (0 : ℝ) ε := ⟨by linarith, by linarith⟩
  have hS0 : 0 ≤ S := (hp _ hmem.1).1.trans (le_csSup hbd ⟨_, hmem, rfl⟩)
  have hS1 : S ≤ 1 := by
    have hn : (p '' Ioo (0 : ℝ) ε).Nonempty := ⟨p (ε/2), ε/2,hmem,rfl⟩
    apply csSup_le hn
    rintro y ⟨x, hx, rfl⟩
    exact (hp x hx.1).2
  have hestimate : ∀ θ : ℝ, 0 < θ →
      θ * (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (p x) *
        ENNReal.ofReal (Real.exp (-θ * x))).toReal
        ≤ S + Real.exp (-θ * (ε / 2)) := by
    intro θ hθ
    let k : ℝ → ENNReal := fun x => ENNReal.ofReal (Real.exp (-θ * x))
    let f : ℝ → ENNReal := fun x => ENNReal.ofReal (p x) * k x
    have hk : Measurable k := by dsimp [k]; fun_prop
    have hcover : Ioi (0 : ℝ) ⊆ Ioo 0 ε ∪ Ioi (ε / 2) := by
      intro x hx
      by_cases h : x < ε
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr (show ε/2 < x from (by linarith : ε/2 < ε).trans_le (le_of_not_gt h))
    have hnear : (∫⁻ x in Ioo (0 : ℝ) ε, f x) ≤
        ENNReal.ofReal S * (∫⁻ x in Ioi (0 : ℝ), k x) := by
      calc
        _ ≤ ∫⁻ x in Ioo (0 : ℝ) ε, ENNReal.ofReal S * k x := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
          exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
            (le_csSup hbd ⟨x, hx, rfl⟩)) (show 0 ≤ k x from zero_le)
        _ ≤ ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal S * k x :=
          lintegral_mono_set (fun _ hx => hx.1)
        _ = _ := lintegral_const_mul _ hk
    have htail : (∫⁻ x in Ioi (ε / 2), f x) ≤ ∫⁻ x in Ioi (ε / 2), k x := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := (by linarith : 0 < ε/2).trans (show ε/2 < x from hx)
      calc
        f x ≤ ENNReal.ofReal 1 * k x :=
          mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hp x hx0).2) (show 0 ≤ k x from zero_le)
        _ = k x := by simp
    have htotal : (∫⁻ x in Ioi (0 : ℝ), f x) ≤
        ENNReal.ofReal S * ENNReal.ofReal (1 / θ) +
          ENNReal.ofReal (Real.exp (-θ * (ε / 2)) / θ) := by
      calc
        _ ≤ ∫⁻ x in Ioo (0 : ℝ) ε ∪ Ioi (ε / 2), f x :=
          lintegral_mono_set hcover
        _ ≤ _ := lintegral_union_le f _ _
        _ ≤ _ := add_le_add hnear htail
        _ = _ := by
          dsimp [k]
          rw [AvramDividend.Classical.positiveLIntegral_exp_neg_mul_Ioi θ 0 hθ,
            AvramDividend.Classical.positiveLIntegral_exp_neg_mul_Ioi θ (ε / 2) hθ]
          simp
    have hfinite : ENNReal.ofReal S * ENNReal.ofReal (1 / θ) +
        ENNReal.ofReal (Real.exp (-θ * (ε / 2)) / θ) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
    have hr := ENNReal.toReal_mono hfinite htotal
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hS0, ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / θ),
      ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.exp (-θ * (ε / 2)) / θ)] at hr
    have hh := mul_le_mul_of_nonneg_left hr hθ.le
    have hscalar : θ * (S * (1 / θ) + Real.exp (-θ * (ε / 2)) / θ) =
        S + Real.exp (-θ * (ε / 2)) := by
      rw [mul_add]
      congr 1
      · rw [← mul_assoc, mul_comm θ S, mul_assoc, mul_one_div_cancel hθ.ne', mul_one]
      · rw [← mul_div_assoc]
        exact mul_div_cancel_left₀ _ hθ.ne'
    rw [hscalar] at hh
    exact hh
  have hneg : Tendsto (fun θ : ℝ => -θ * (ε / 2)) atTop atBot := by
    apply tendsto_atBot.mpr
    intro b
    filter_upwards [eventually_ge_atTop (-b / (ε / 2))] with θ hθ
    have := (div_le_iff₀ (show 0 < ε / 2 by positivity)).mp hθ
    nlinarith
  have hexp := Real.tendsto_exp_atBot.comp hneg
  have hupper : Tendsto (fun θ : ℝ => S + Real.exp (-θ * (ε / 2)))
      atTop (nhds S) := by simpa using tendsto_const_nhds.add hexp
  have hSge : 1 ≤ S := le_of_tendsto_of_tendsto hLim hupper (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with θ hθ
    exact hestimate θ hθ)
  exact le_antisymm hS1 hSge
