-- Prove2me | solution 1 for FoundationsML.MultiClass.levy_distance_integral_difference_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:11:55.020664+00:00
-- url     : https://prove2.me/submissions/b5037efc-a781-4cfd-a287-d2df05f42cb3

import Mathlib

open intervalIntegral

theorem solution (F G : ℝ → ℝ) (hF : Monotone F) (hG : Monotone G)
    (hF01 : ∀ t, 0 ≤ F t ∧ F t ≤ 1) (hG01 : ∀ t, 0 ≤ G t ∧ G t ≤ 1) (M : ℝ) (hM : 0 ≤ M) :
    |∫ t in (-M)..M, (F t - G t)| ≤
      (2 * M + 1) * sInf {ε : ℝ | 0 < ε ∧ ∀ t, F t ≤ G (t + ε) + ε ∧ G t ≤ F (t + ε) + ε} := by
  set S := {ε : ℝ | 0 < ε ∧ ∀ t, F t ≤ G (t + ε) + ε ∧ G t ≤ F (t + ε) + ε} with hS
  have hne : S.Nonempty := ⟨1, one_pos, fun t => ⟨by linarith [(hF01 t).2, (hG01 (t + 1)).1],
    by linarith [(hG01 t).2, (hF01 (t + 1)).1]⟩⟩
  have hMM : -M ≤ M := by linarith
  -- shifting a `[0,1]`-valued monotone function raises its integral by at most the shift
  have hshift : ∀ (H : ℝ → ℝ), Monotone H → (∀ t, 0 ≤ H t ∧ H t ≤ 1) → ∀ ε, 0 < ε →
      ∫ t in (-M)..M, (H (t + ε) - H t) ≤ ε := by
    intro H hH h01 ε hε
    have hi : ∀ a b : ℝ, IntervalIntegrable H MeasureTheory.volume a b :=
      fun a b => hH.intervalIntegrable
    rw [intervalIntegral.integral_sub (show Monotone fun t => H (t + ε) from fun a b h => hH (by linarith)).intervalIntegrable (hi _ _),
      intervalIntegral.integral_comp_add_right H ε]
    have e1 : ∫ t in (-M + ε)..(M + ε), H t =
        (∫ t in (-M + ε)..M, H t) + ∫ t in M..(M + ε), H t :=
      (intervalIntegral.integral_add_adjacent_intervals (hi (-M + ε) M) (hi M (M + ε))).symm
    have e2 : ∫ t in (-M)..M, H t = (∫ t in (-M)..(-M + ε), H t) + ∫ t in (-M + ε)..M, H t :=
      (intervalIntegral.integral_add_adjacent_intervals (hi (-M) (-M + ε)) (hi (-M + ε) M)).symm
    have b1 : ∫ t in M..(M + ε), H t ≤ ε := by
      have := intervalIntegral.integral_mono_on (by linarith : M ≤ M + ε) (hi _ _)
        (intervalIntegrable_const : IntervalIntegrable (fun _ => (1 : ℝ)) MeasureTheory.volume M (M + ε))
        (fun t _ => (h01 t).2)
      simpa using this
    have b2 : 0 ≤ ∫ t in (-M)..(-M + ε), H t :=
      intervalIntegral.integral_nonneg (by linarith) (fun t _ => (h01 t).1)
    linarith
  have hiF : ∀ a b : ℝ, IntervalIntegrable F MeasureTheory.volume a b := fun a b => hF.intervalIntegrable
  have hiG : ∀ a b : ℝ, IntervalIntegrable G MeasureTheory.volume a b := fun a b => hG.intervalIntegrable
  have hiFs : ∀ ε : ℝ, IntervalIntegrable (fun t => F (t + ε)) MeasureTheory.volume (-M) M :=
    fun ε => (show Monotone fun t => F (t + ε) from fun a b h => hF (by linarith)).intervalIntegrable
  have hiGs : ∀ ε : ℝ, IntervalIntegrable (fun t => G (t + ε)) MeasureTheory.volume (-M) M :=
    fun ε => (show Monotone fun t => G (t + ε) from fun a b h => hG (by linarith)).intervalIntegrable
  -- the bound for every admissible `ε`
  have hbound : ∀ ε ∈ S, |∫ t in (-M)..M, (F t - G t)| ≤ (2 * M + 1) * ε := by
    intro ε hε
    have hε0 := hε.1
    have up : ∫ t in (-M)..M, (F t - G t) ≤ (2 * M + 1) * ε := by
      have h1 : ∫ t in (-M)..M, (F t - G t) ≤ ∫ t in (-M)..M, ((G (t + ε) - G t) + ε) :=
        intervalIntegral.integral_mono_on hMM ((hiF _ _).sub (hiG _ _))
          (((hiGs ε).sub (hiG _ _)).add intervalIntegrable_const)
          (fun t _ => by linarith [(hε.2 t).1])
      rw [intervalIntegral.integral_add ((hiGs ε).sub (hiG _ _)) intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul] at h1
      have := hshift G hG hG01 ε hε0
      nlinarith
    have lo : -((2 * M + 1) * ε) ≤ ∫ t in (-M)..M, (F t - G t) := by
      have h1 : ∫ t in (-M)..M, (G t - F t) ≤ ∫ t in (-M)..M, ((F (t + ε) - F t) + ε) :=
        intervalIntegral.integral_mono_on hMM ((hiG _ _).sub (hiF _ _))
          (((hiFs ε).sub (hiF _ _)).add intervalIntegrable_const)
          (fun t _ => by linarith [(hε.2 t).2])
      rw [intervalIntegral.integral_add ((hiFs ε).sub (hiF _ _)) intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul] at h1
      have := hshift F hF hF01 ε hε0
      have e : ∫ t in (-M)..M, (G t - F t) = -∫ t in (-M)..M, (F t - G t) := by
        rw [← intervalIntegral.integral_neg]; congr 1; funext t; ring
      rw [e] at h1
      nlinarith
    exact abs_le.2 ⟨lo, up⟩
  -- pass to the infimum
  have hc : (0 : ℝ) < 2 * M + 1 := by linarith
  rw [← div_le_iff₀' hc]
  apply le_csInf hne
  intro ε hε
  rw [div_le_iff₀' hc]
  exact hbound ε hε
