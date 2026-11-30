-- Prove2me | solution 1 for RobustPower.StochGap.Supplement.theorem_2_5_tight_cube
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:12:35.796848+00:00
-- url     : https://prove2.me/submissions/3f355686-4d37-4e78-9548-1ceb07176af8

import Mathlib
import Definitions.hex_7c.hex_fe.Def_RobustPower_StochGap_Problems

open MeasureTheory Matrix

open RobustPower
open RobustPower.StochGap

/-- Theorem 2.5 (p. 18): the instance of §2.2 with `n₁ = 0`, `n₂ = m = n`, `A = 0`, `c = 0`,
`d = (1, …, 1)`, `B = Iₙ`, no integer variables, uncertainty set the unit cube `[0, 1]ⁿ`, and
`μ` making the coordinates of `b` independent and uniform on `[0, 1]` (the law of `b` is
Lebesgue measure on the unit cube). Then `z_Rob(b) = 2 · z_Stoch(b)`. -/
theorem solution {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (b : Ω → Fin n → ℝ)
    (hbmeas : Measurable b) (hrange : Set.range b = Set.Icc (0 : Fin n → ℝ) 1)
    (hlaw : μ.map b = volume.restrict (Set.Icc (0 : Fin n → ℝ) 1)) :
    RobustPower.StochGap.zRob (0 : Matrix (Fin n) (Fin 0) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ)
        b ∅ ∅ 0 (fun _ => 1) =
      2 * RobustPower.StochGap.zStoch μ (0 : Matrix (Fin n) (Fin 0) ℝ)
        (1 : Matrix (Fin n) (Fin n) ℝ) b ∅ ∅ 0 (fun _ => 1) := by
          have hb01 : ∀ ω, 0 ≤ b ω ∧ b ω ≤ 1 := by
            intro ω
            have : b ω ∈ Set.Icc (0 : Fin n → ℝ) 1 := hrange ▸ Set.mem_range_self ω
            exact this
          have hone : ∃ ω, b ω = 1 := by
            have : (1 : Fin n → ℝ) ∈ Set.range b := by
              rw [hrange]; exact ⟨zero_le_one, le_refl _⟩
            exact this
          have hobj : ∀ (x : Fin 0 → ℝ) (y : Fin n → ℝ),
              (0 : Fin 0 → ℝ) ⬝ᵥ x + (fun _ => (1:ℝ)) ⬝ᵥ y = ∑ i, y i := by
            intro x y; simp [dotProduct]
          have hmv : ∀ (x : Fin 0 → ℝ) (y : Fin n → ℝ),
              (0 : Matrix (Fin n) (Fin 0) ℝ) *ᵥ x + (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ y = y := by
            intro x y; simp
          have hR : RobustPower.StochGap.zRob (0 : Matrix (Fin n) (Fin 0) ℝ)
              (1 : Matrix (Fin n) (Fin n) ℝ) b ∅ ∅ 0 (fun _ => 1) = ((n : ℝ) : EReal) := by
            apply le_antisymm
            · refine iInf_le_of_le 0 (iInf_le_of_le 1 (iInf_le_of_le ?_ ?_))
              · refine ⟨⟨le_refl _, by simp⟩, ⟨zero_le_one, by simp⟩, fun ω => ?_⟩
                rw [hmv]; exact (hb01 ω).2
              · rw [hobj]; simp
            · refine le_iInf fun x => le_iInf fun y => le_iInf fun h => ?_
              rw [hobj]
              obtain ⟨ω, hω⟩ := hone
              have := h.2.2 ω
              rw [hmv, hω] at this
              apply EReal.coe_le_coe_iff.mpr
              calc (n : ℝ) = ∑ _i : Fin n, (1 : ℝ) := by simp
                _ ≤ ∑ i, y i := Finset.sum_le_sum fun i _ => this i
          have hbint : Integrable b μ := by
            refine Integrable.of_bound (C := 1) hbmeas.aestronglyMeasurable (Filter.Eventually.of_forall ?_)
            intro ω
            rw [pi_norm_le_iff_of_nonneg zero_le_one]
            intro i
            rw [Real.norm_eq_abs, abs_le]
            constructor
            · have := (hb01 ω).1 i
              simp only [Pi.zero_apply] at this
              linarith
            · exact (hb01 ω).2 i
          have hcoord : ∀ i : Fin n,
              ∫ v, v i ∂(volume.restrict (Set.Icc (0 : Fin n → ℝ) 1)) = 1 / 2 := by
            intro i
            rw [← Set.pi_univ_Icc, volume_pi, Measure.restrict_pi_pi]
            have : IsProbabilityMeasure (volume.restrict (Set.Icc (0:ℝ) 1)) := ⟨by simp⟩
            have := integral_eval (μ := fun _ : Fin n => volume.restrict (Set.Icc (0:ℝ) 1)) (i := i)
            simp only [Pi.zero_apply, Pi.one_apply]
            rw [this, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
              integral_id]
            norm_num
          have hint : ∫ ω, (fun _ => (1:ℝ)) ⬝ᵥ b ω ∂μ = (n : ℝ) / 2 := by
            have h1 : ∫ ω, (fun _ => (1:ℝ)) ⬝ᵥ b ω ∂μ
                = ∫ v, (∑ i, v i) ∂(μ.map b) := by
              rw [integral_map hbmeas.aemeasurable (by fun_prop)]
              simp [dotProduct]
            rw [h1, hlaw, integral_finsetSum]
            · simp only [hcoord]; simp; ring
            · intro i _
              exact (continuous_apply i).continuousOn.integrableOn_compact isCompact_Icc
          have hS : RobustPower.StochGap.zStoch μ (0 : Matrix (Fin n) (Fin 0) ℝ)
              (1 : Matrix (Fin n) (Fin n) ℝ) b ∅ ∅ 0 (fun _ => 1) = (((n : ℝ) / 2 : ℝ) : EReal) := by
            apply le_antisymm
            · refine iInf_le_of_le 0 (iInf_le_of_le b (iInf_le_of_le ?_ ?_))
              · refine ⟨⟨le_refl _, by simp⟩, hbint, fun ω => ⟨⟨(hb01 ω).1, by simp⟩, ?_⟩⟩
                rw [hmv]
              · rw [← hint]; simp [dotProduct]
            · refine le_iInf fun x => le_iInf fun y => le_iInf fun h => ?_
              apply EReal.coe_le_coe_iff.mpr
              rw [← hint]
              have hx : (0 : Fin 0 → ℝ) ⬝ᵥ x = 0 := by simp
              rw [hx, zero_add]
              have hyi := integrable_pi_iff.mp h.2.1
              have hbi := integrable_pi_iff.mp hbint
              simp only [dotProduct, one_mul]
              apply integral_mono (integrable_finsetSum _ fun i _ => hbi i)
                (integrable_finsetSum _ fun i _ => hyi i)
              intro ω
              have := (h.2.2 ω).2
              rw [hmv] at this
              exact Finset.sum_le_sum fun i _ => this i
          rw [hR, hS, show (2 : EReal) = ((2 : ℝ) : EReal) by rfl, ← EReal.coe_mul]
          congr 1; ring
