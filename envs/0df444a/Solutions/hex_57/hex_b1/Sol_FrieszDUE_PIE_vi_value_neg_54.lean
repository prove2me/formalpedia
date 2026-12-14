-- Prove2me | solution 1 for FrieszDUE.PIE.vi_value_neg_54
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:05:40.189771+00:00
-- url     : https://prove2.me/submissions/b67747ec-f13b-49ec-83e6-9d398da3619d

import Mathlib
import Definitions.hex_6c.hex_be.Def_FrieszDUE_PIE_Setting

open MeasureTheory FrieszDUE.PIE

theorem solution {P W : Type*} [Fintype P] [DecidableEq P] [DecidableEq W]
    (T : ℝ) (od : P → W) (C : P → ℝ → (P → ℝ → ℝ) → ℝ) (hs : P → ℝ → ℝ)
    (hC_L2 : ∀ p, MemLp (fun t => C p t hs) 2 (ν T))
    (p q : P) (hpq : p ≠ q) (hod : od p = od q) (ε δ α : ℝ) (hε : 0 < ε) (hδ : 0 < δ)
    (hα : 0 < α) (A B : Set ℝ) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAα : ν T A = ENNReal.ofReal α) (hBα : ν T B = ENNReal.ofReal α)
    (hCA : ∀ᵐ t ∂(ν T), t ∈ A → muOD T od C hs (od p) + 2 * ε < C p t hs)
    (hCB : ∀ᵐ t ∂(ν T), t ∈ B → C q t hs < muOD T od C hs (od p) + ε) :
    ∑ r, ∫ t, C r t hs * (massShift hs p q A B δ r t - hs r t) ∂(ν T) ≤ -ε * δ * α := by
  let m := muOD T od C hs (od p)
  have hint (r : P) : Integrable (fun t => C r t hs) (ν T) :=
    (hC_L2 r).integrable (by norm_num)
  have hp : α * (m + 2 * ε) ≤ ∫ t in A, C p t hs ∂(ν T) := by
    calc
      _ = ∫ _ in A, m + 2 * ε ∂(ν T) := by
        rw [setIntegral_const, smul_eq_mul, measureReal_def, hAα, ENNReal.toReal_ofReal hα.le]
      _ ≤ _ := setIntegral_mono_on_ae (integrable_const _).integrableOn
        (hint p).integrableOn hA (hCA.mono fun _ ht ha => (ht ha).le)
  have hq : (∫ t in B, C q t hs ∂(ν T)) ≤ α * (m + ε) := by
    calc
      _ ≤ ∫ _ in B, m + ε ∂(ν T) := setIntegral_mono_on_ae (hint q).integrableOn
        (integrable_const _).integrableOn hB (hCB.mono fun _ ht hb => (ht hb).le)
      _ = _ := by
        rw [setIntegral_const, smul_eq_mul, measureReal_def, hBα, ENNReal.toReal_ofReal hα.le]
  have hshift (r : P) (S : Set ℝ) (hS : MeasurableSet S) :
      (∫ t, C r t hs * S.indicator (fun _ => δ) t ∂(ν T)) =
        (∫ t in S, C r t hs ∂(ν T)) * δ := by
    simp_rw [← Set.indicator_mul_right S (fun t => C r t hs) (fun _ => δ)]
    rw [integral_indicator hS, integral_mul_const]
  rw [← Finset.sum_subset (Finset.subset_univ ({p, q} : Finset P)) ?_, Finset.sum_pair hpq]
  · simp only [massShift, if_true, hpq.symm, if_false, sub_sub_cancel_left,
      add_sub_cancel_left, mul_neg]
    rw [integral_neg, hshift p A hA, hshift q B hB]
    calc
      _ ≤ -(α * (m + 2 * ε) * δ) + α * (m + ε) * δ :=
        add_le_add (neg_le_neg (mul_le_mul_of_nonneg_right hp hδ.le))
          (mul_le_mul_of_nonneg_right hq hδ.le)
      _ = _ := by ring
  · intro r _ hr
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    simp [massShift, hr.1, hr.2]
