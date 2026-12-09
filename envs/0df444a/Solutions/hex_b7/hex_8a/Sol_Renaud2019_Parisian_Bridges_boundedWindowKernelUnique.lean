-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.boundedWindowKernelUnique
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:57:25.001618+00:00
-- url     : https://prove2.me/submissions/b9cefd84-0218-414e-9eaf-a8dc8b421a2a

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Theorems.hex_29.hex_64.Thm_Renaud2019_Parisian_Bridges_upperExitContraction
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

open MeasureTheory Set Filter Renaud2019.Parisian
open scoped ENNReal
noncomputable section

theorem solution (a : ℝ) (ha : 0 ≤ a)
    (k : ℝ → ℝ → ℝ) (b : ℝ → ℝ)
    (hkm : ∀ x ≤ a, Measurable (k x)) (hkn : ∀ x ≤ a, ∀ y ∈ Icc 0 a, 0 ≤ k x y)
    (hb : ∀ x ≤ a, 0 ≤ b x)
    (c : ℝ) (hc : 0 ≤ c) (hc' : c < 1)
    (hfin : ∀ x ≤ a, (∫⁻ y in Icc (0:ℝ) a, ENNReal.ofReal (k x y)) < ⊤)
    (hcap : ∀ x ∈ Icc 0 a, (∫⁻ y in Icc (0:ℝ) a, ENNReal.ofReal (k x y)) ≤ ENNReal.ofReal c)
    (F : ℝ → ℝ≥0∞) (V : ℝ → ℝ) (hF : Measurable F) (hV : Measurable V)
    (hF1 : ∀ x, F x ≤ 1) (hV0 : ∀ x ≤ a, 0 ≤ V x) (hV1 : ∀ x ≤ a, V x ≤ 1)
    (hEF : ∀ x ≤ a, F x = ENNReal.ofReal (b x) +
      (∫⁻ y in Icc (0:ℝ) a, ENNReal.ofReal (k x y)*F y))
    (hEV : ∀ x ≤ a, V x = b x + (∫ y in Icc (0:ℝ) a, k x y*V y)) :
    ∀ x ≤ a, F x = ENNReal.ofReal (V x) := by
  let S := Icc (0:ℝ) a
  let μ := (volume : Measure ℝ).restrict S
  let K (x : ℝ) := μ.withDensity (fun y => ENNReal.ofReal (k x y))
  let u := fun x => (F x).toReal
  have hFs (x : ℝ) : F x ≠ ⊤ := ne_of_lt ((hF1 x).trans_lt ENNReal.one_lt_top)
  have hu0 (x : ℝ) : 0 ≤ u x := ENNReal.toReal_nonneg
  have hu1 (x : ℝ) : u x ≤ 1 := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top (hF1 x)
  have hkS (x : ℝ) : K x Sᶜ = 0 := by
    unfold K μ
    rw [withDensity_apply _ measurableSet_Icc.compl,
      Measure.restrict_restrict measurableSet_Icc.compl, compl_inter_self, Measure.restrict_empty]
    simp
  have hkF (x : ℝ) (hx : x ≤ a) : K x univ < ⊤ := by
    dsimp only [K]
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact hfin x hx
  have hkAE (x : ℝ) : ∀ᵐ y ∂K x, y ∈ S := ae_iff.2 (hkS x)
  have hKu (x : ℝ) (hx : x ≤ a) : Integrable u (K x) := by
    letI : IsFiniteMeasure (K x) := ⟨hkF x hx⟩
    exact Integrable.of_mem_Icc (0:ℝ) 1 hF.ennreal_toReal.aemeasurable
      (Eventually.of_forall (fun y => ⟨hu0 y,hu1 y⟩))
  have hKV (x : ℝ) (hx : x ≤ a) : Integrable V (K x) := by
    letI : IsFiniteMeasure (K x) := ⟨hkF x hx⟩
    exact Integrable.of_mem_Icc (0:ℝ) 1 hV.aemeasurable
      ((hkAE x).mono (fun y hy => ⟨hV0 y hy.2,hV1 y hy.2⟩))
  have hEu (x : ℝ) (hx : x ≤ a) : u x = b x + ∫ y, u y ∂K x := by
    have huF : (fun y => ENNReal.ofReal (u y)) = F := funext (fun y => ENNReal.ofReal_toReal (hFs y))
    have hL : (∫⁻ y in Icc (0:ℝ) a, ENNReal.ofReal (k x y)*F y) = ENNReal.ofReal (∫ y, u y ∂K x) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hKu x hx) (Eventually.of_forall hu0),huF]
      exact (lintegral_withDensity_eq_lintegral_mul μ (hkm x hx).ennreal_ofReal hF).symm
    have he := hEF x hx
    rw [hL, ← ENNReal.ofReal_add (hb x hx) (integral_nonneg hu0)] at he
    exact (by
      simpa only [u,ENNReal.toReal_ofReal (add_nonneg (hb x hx) (integral_nonneg hu0))] using congrArg ENNReal.toReal he)
  have hEqV (x : ℝ) (hx : x ≤ a) : V x = b x+∫ y, V y ∂K x := by
    have hkn' : ∀ᵐ y ∂μ, 0 ≤ k x y :=
      (ae_restrict_mem (μ := volume) measurableSet_Icc).mono (hkn x hx)
    have h := integral_withDensity_eq_integral_toReal_smul (μ := μ) ((hkm x hx).ennreal_ofReal)
      (by exact Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) V
    have hRw : (∫ y in Icc (0:ℝ) a, k x y*V y) = ∫ y, V y ∂K x := by
      dsimp only [K]
      rw [h]
      apply integral_congr_ae
      filter_upwards [hkn'] with y hy
      simp only [smul_eq_mul,ENNReal.toReal_ofReal hy]
    simpa only [hRw] using hEV x hx
  have hSame : ∀ x ∈ S, u x = V x := by
    apply Bridges.upperExitContraction S K c hc hc' u V
    · exact fun x hx => hKu x hx.2
    · exact fun x hx => hKV x hx.2
    · intro x hx
      refine ⟨hkS x,hkF x hx.2,?_⟩
      dsimp only [K]
      rw [Measure.real_def,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hcap x hx)).trans_eq (ENNReal.toReal_ofReal hc)
    · intro x hx
      rw [abs_le]
      exact ⟨by linarith [hu0 x,hV1 x hx.2],by linarith [hV0 x hx.2,hu1 x]⟩
    · intro x hx
      rw [integral_sub (hKu x hx.2) (hKV x hx.2),hEu x hx.2,hEqV x hx.2]
      ring
  intro x hx
  have huV : u x = V x := by
    rw [hEu x hx,hEqV x hx]
    congr 1
    apply integral_congr_ae
    exact (hkAE x).mono (fun y hy => hSame y hy)
  exact (ENNReal.ofReal_toReal (hFs x)).symm.trans (congrArg ENNReal.ofReal huV)
