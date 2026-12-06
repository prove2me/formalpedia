-- Prove2me | solution 1 for Kyprianou.Ch09.B1.sourceRussianHighGameFromTailV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T21:22:56.592376+00:00
-- url     : https://prove2.me/submissions/0bbc2393-3181-48d9-b658-bebd4ac7a571

import Definitions.hex_78.hex_2c.Def_Kyprianou_Ch09_SourceReflected
import Theorems.hex_93.hex_40.Thm_Kyprianou_Ch09_B1_sourceRussianScaleZBasicV1
import Theorems.hex_27.hex_15.Thm_Kyprianou_Ch09_B1_sourceRussianGameSettlementAndOrderV1
import Theorems.hex_3e.hex_0c.Thm_Kyprianou_Ch09_B1_sourceRussianGamePremiumAndAllStopsV1
import Mathlib.Probability.Process.Stopping
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch09.B1

/-- In the high-penalty regime, the finite minimum of the Russian optimal
holder time and any writer time is before all of the positive occupation.
Cancellation pays at least the discounted continuation value. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (q x z δ : ℝ) (W : ℝ → ℝ)
    (hq : 0 ≤ q) (hδ : 0 ≤ δ) (hWc : ContinuousOn W (Ici 0))
    (hWp : ∀ y ≥ 0, 0 ≤ W y)
    (hPrem : ∀ y ≥ 0, Real.exp y * scaleZ q W (z-y) ≤ Real.exp y + δ)
    (hGood : ∀ᵐ w ∂P, ∀ t, BddAbove ((fun u => X u w) '' Icc 0 t))
    (τs : Ω → WithTop ℝ≥0) (hτs : AdmissibleFiniteStop P F τs)
    (hHit : ∀ᵐ w ∂P, z ≤ max x (pathSupAt X (τs w) w) - X ((τs w).untopD 0) w)
    (hI : ∀ τ, AdmissibleStop F τ → Integrable (russianGain X q x τ) P)
    (hM : ∀ τ, AdmissibleFiniteStop P F τ →
      Measurable (fun w => X ((τ w).untopD 0) w)) :
    let v := Real.exp x * scaleZ q W (z-x)
    let C := fun (τ : Ω → WithTop ℝ≥0) (w : Ω) =>
      russianGain X q x τ w * scaleZ q W
        (z - (max x (pathSupAt X (τ w) w) - X ((τ w).untopD 0) w))
    (∀ τ, AdmissibleFiniteStop P F τ → (∫ w, russianGain X q x τ w ∂P) ≤ v) →
    (∀ τ, AdmissibleFiniteStop P F τ → (∀ᵐ w ∂P, τ w ≤ τs w) →
      Integrable (C τ) P ∧ (∫ w, C τ w ∂P) = v) →
    russianGameValue P F X q x δ = v ∧
      RussianGameSaddle P F X q x δ τs (fun _ => ⊤) := by
  intro v C hU hFrozen
  obtain ⟨_,hZ0,hZ⟩ := sourceRussianScaleZBasicV1 q W hq hWc hWp
  have hv : 0 ≤ v := mul_nonneg (Real.exp_nonneg _) (zero_le_one.trans (hZ _))
  have hAll := sourceRussianGamePremiumAndAllStopsV1.2 P F X q x v hv hI hU
  have hs : AdmissibleStop F (fun _ => ⊤) := by
    intro t
    have he : {w : Ω | (⊤ : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} = ∅ := by
      ext w
      simp only [mem_setOf_eq, mem_empty_iff_false, top_le_iff, WithTop.coe_ne_top]
    change MeasurableSet[F t] {w : Ω | (⊤ : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)}
    rw [he]
    exact @MeasurableSet.empty Ω (F t)
  refine sourceRussianGameSettlementAndOrderV1.1 P F X q x δ v τs (fun _ => ⊤) hτs.1 hs hv ?_ ?_
  · intro τ hτ
    simpa only [russianGameGain,le_top,if_true] using hAll τ hτ
  · intro σ hσ
    let ρ := fun w => min (τs w) (σ w)
    let T := fun w => (ρ w).untopD (0 : ℝ≥0)
    let Y := fun w => max x (pathSupAt X (↑(T w) : WithTop ℝ≥0) w) - X (T w) w
    let A := fun w => Real.exp (-q * (T w : ℝ) + X (T w) w)
    have hρ : AdmissibleFiniteStop P F ρ := ⟨
      (show IsStoppingTime F τs from hτs.1).min (show IsStoppingTime F σ from hσ),
      hτs.2.mono (fun w hw => ne_top_of_le_ne_top hw (min_le_left _ _))⟩
    have he (w : Ω) (hw : ρ w ≠ ⊤) : ρ w = (T w : WithTop ℝ≥0) := by
      change ρ w = (↑((ρ w).untopD (0 : ℝ≥0)) : WithTop ℝ≥0)
      lift ρ w to ℝ≥0 using hw with n
      rfl
    have hy0 : ∀ᵐ w ∂P, 0 ≤ Y w := by
      filter_upwards [hGood] with w hw
      have hS : {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ ↑(T w)} = Icc 0 (T w) := by
        ext t
        exact ⟨fun h => ⟨bot_le, WithTop.coe_le_coe.mp h⟩, fun h => WithTop.coe_le_coe.mpr h.2⟩
      change 0 ≤ max x (pathSupAt X (↑(T w) : WithTop ℝ≥0) w) - X (T w) w
      rw [pathSupAt,hS]
      exact sub_nonneg.mpr ((le_csSup (hw _) ⟨_,⟨bot_le,le_rfl⟩,rfl⟩).trans (le_max_right _ _))
    obtain ⟨hGI,hGE⟩ := sourceRussianGameSettlementAndOrderV1.2 P F X q x δ hδ τs σ
      hτs.1 hσ hρ.2 (hM ρ hρ) hy0 (hI ρ hρ.1)
    obtain ⟨hCI,hCeq⟩ := hFrozen ρ hρ (ae_of_all P (fun _ => min_le_left _ _))
    rw [← hCeq]
    apply integral_mono_ae hCI hGI
    filter_upwards [hGE,hy0,hρ.2,hHit] with w hw hy hwρ hwHit
    have hBase : russianGain X q x ρ w = A w * Real.exp (Y w) := by
      unfold russianGain
      rw [he w hwρ]
      change Real.exp (-q * (T w : ℝ) + max x (pathSupAt X (↑(T w) : WithTop ℝ≥0) w)) =
        A w * Real.exp (Y w)
      unfold A Y
      rw [← Real.exp_add]
      congr 1
      ring
    have hArg : max x (pathSupAt X (ρ w) w) - X (T w) w = Y w := by
      unfold Y
      rw [he w hwρ]
    have hC : C ρ w = A w * (Real.exp (Y w) * scaleZ q W (z-Y w)) := by
      change russianGain X q x ρ w * scaleZ q W
        (z - (max x (pathSupAt X (ρ w) w) - X (T w) w)) = _
      rw [hBase,hArg,mul_assoc]
    rw [hC, hw]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
    by_cases h : τs w ≤ σ w
    · have ht : ρ w = τs w := min_eq_left h
      have hy' : z ≤ Y w := by
        change z ≤ max x (pathSupAt X (↑(T w) : WithTop ℝ≥0) w) - X (T w) w
        rw [← he w hwρ]
        change z ≤ max x (pathSupAt X (ρ w) w) - X ((ρ w).untopD 0) w
        rw [ht]
        exact hwHit
      rw [if_pos h,add_zero,hZ0 _ (sub_nonpos.mpr hy'),mul_one]
    · rw [if_neg h]
      exact hPrem _ hy
