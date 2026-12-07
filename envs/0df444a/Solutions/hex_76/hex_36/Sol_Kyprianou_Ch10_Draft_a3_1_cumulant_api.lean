-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.a3_1_cumulant_api
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-07T10:33:29.459974+00:00
-- url     : https://prove2.me/submissions/60a4dbeb-7702-49a1-8445-6fd96ad5477f

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_f7.hex_ed.Thm_Kyprianou_Ch10_Draft_a3_0a_laplace_pos_le_one
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open MeasureTheory Set
open scoped NNReal ENNReal
open Kyprianou.Ch10

/-- A3-1: cumulant API. (1) `v 0 θ = θ`: under `law 1`, `process 0 = 1` a.s.
(`starts_at`), so `laplace Y 1 0 θ = ofReal (exp (-θ))` and `-log` of it is `θ`.
(2) `v t 0 = 0`: A3-0a's `laplace Y 1 t 0 = 1`. (3) `0 ≤ v` is trivial in `ℝ≥0`.
(4) `v t` monotone in `θ`: `expNegMass` is antitone in `θ` pointwise, the
lintegral is monotone, and `Real.log`/`Real.toNNReal` are monotone.
(5) `ũ` is the explicit if-then-else repackaging; its clauses are `rfl`-level
once (1) is known. -/
theorem solution {Ω : Type} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (hB : HasBranching Y) (hM : HasPathMarkov Y)
    (hCd : HasCadlagPaths Y) (hC : ConservativePopulation Y) :
    (∀ θ : Time, Real.toNNReal (-Real.log (laplace Y 1 0 θ).toReal) = θ) ∧
    (∀ t : Time, Real.toNNReal (-Real.log (laplace Y 1 t 0).toReal) = 0) ∧
    (∀ t θ : Time, 0 ≤ Real.toNNReal (-Real.log (laplace Y 1 t θ).toReal)) ∧
    (∀ t : Time, Monotone (fun θ => Real.toNNReal (-Real.log (laplace Y 1 t θ).toReal))) ∧
    (∃ ũ : ℝ → Time → ℝ, (∀ θ : Time, ũ 0 θ = (θ : ℝ)) ∧
      (∀ (t : ℝ) (θ : Time), 0 ≤ t →
        ũ t θ = (Real.toNNReal (-Real.log (laplace Y 1 t.toNNReal θ).toReal) : ℝ)) ∧
      (∀ (t : ℝ) (θ : Time), t < 0 → ũ t θ = (θ : ℝ))) := by
  have h0a := Draft.a3_0a_laplace_pos_le_one Y hB hM hCd hC
  have hpos : ∀ (x t θ : Time), 0 < laplace Y x t θ := fun x t θ => (h0a.1 x t θ).1
  have hle : ∀ (x t θ : Time), laplace Y x t θ ≤ 1 := fun x t θ => (h0a.1 x t θ).2
  have hposR : ∀ (x t θ : Time), 0 < (laplace Y x t θ).toReal := by
    intro x t θ
    exact ENNReal.toReal_pos (hpos x t θ).ne' ((hle x t θ).trans_lt ENNReal.one_lt_top).ne
  -- (1) key computation: laplace at time 0, mass 1
  have hlap0 : ∀ θ : Time, laplace Y 1 0 θ = ENNReal.ofReal (Real.exp (-(θ : ℝ))) := by
    intro θ
    letI := Y.probability 1
    have hstart : (Y.law 1) {ω | Y.process 0 ω = (1 : Mass)} = 1 := Y.starts_at 1
    have hmeas : MeasurableSet {ω | Y.process 0 ω = (1 : Mass)} :=
      Y.measurable_coordinate 0 (measurableSet_singleton 1)
    have hcompl : (Y.law 1) {ω | Y.process 0 ω = (1 : Mass)}ᶜ = 0 := by
      rw [measure_compl hmeas (measure_ne_top _ _), hstart, measure_univ]
      simp
    have hae : ∀ᵐ ω ∂ Y.law 1, Y.process 0 ω = (1 : Mass) := by
      rw [ae_iff]
      exact hcompl
    have hexp1 : expNegMass θ (1 : Mass) = ENNReal.ofReal (Real.exp (-(θ : ℝ))) := by
      unfold expNegMass
      rw [if_neg ENNReal.one_ne_top, ENNReal.toReal_one, mul_one]
    unfold laplace
    rw [lintegral_congr_ae (g := fun _ => expNegMass θ (1 : Mass)) ?_]
    · rw [lintegral_const, measure_univ, mul_one, hexp1]
    · filter_upwards [hae] with ω hω
      rw [hω]
  have h1 : ∀ θ : Time, Real.toNNReal (-Real.log (laplace Y 1 0 θ).toReal) = θ := by
    intro θ
    rw [hlap0 θ, ENNReal.toReal_ofReal (Real.exp_nonneg _), Real.log_exp, neg_neg,
      Real.toNNReal_coe]
  have h2 : ∀ t : Time, Real.toNNReal (-Real.log (laplace Y 1 t 0).toReal) = 0 := by
    intro t
    rw [h0a.2 1 t]
    simp
  have h4 : ∀ t : Time,
      Monotone (fun θ => Real.toNNReal (-Real.log (laplace Y 1 t θ).toReal)) := by
    intro t θ₁ θ₂ h
    have hL : laplace Y 1 t θ₂ ≤ laplace Y 1 t θ₁ := by
      apply lintegral_mono_ae
      filter_upwards with ω
      unfold expNegMass
      by_cases hm : Y.process t ω = ⊤
      · rw [if_pos hm, if_pos hm]
      · rw [if_neg hm, if_neg hm]
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        have hm0 : 0 ≤ (Y.process t ω).toReal := ENNReal.toReal_nonneg
        have hmul : (θ₁ : ℝ) * (Y.process t ω).toReal ≤
            (θ₂ : ℝ) * (Y.process t ω).toReal :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast h) hm0
        linarith
    have hR : (laplace Y 1 t θ₂).toReal ≤ (laplace Y 1 t θ₁).toReal :=
      ENNReal.toReal_mono ((hle 1 t θ₁).trans_lt ENNReal.one_lt_top).ne hL
    have hlog := (Real.log_le_log_iff (hposR 1 t θ₂) (hposR 1 t θ₁)).mpr hR
    exact Real.toNNReal_mono (neg_le_neg hlog)
  refine ⟨h1, h2, fun _ _ => bot_le, h4, ?_⟩
  refine ⟨fun t θ => if 0 ≤ t then
    (Real.toNNReal (-Real.log (laplace Y 1 t.toNNReal θ).toReal) : ℝ) else (θ : ℝ),
    ?_, ?_, ?_⟩
  · intro θ
    show (if (0 : ℝ) ≤ 0 then
      (Real.toNNReal (-Real.log (laplace Y 1 (0 : ℝ).toNNReal θ).toReal) : ℝ)
      else (θ : ℝ)) = (θ : ℝ)
    rw [if_pos le_rfl, Real.toNNReal_zero, h1 θ]
  · intro t θ ht
    show (if (0 : ℝ) ≤ t then
      (Real.toNNReal (-Real.log (laplace Y 1 t.toNNReal θ).toReal) : ℝ)
      else (θ : ℝ)) = (Real.toNNReal (-Real.log (laplace Y 1 t.toNNReal θ).toReal) : ℝ)
    rw [if_pos ht]
  · intro t θ ht
    show (if (0 : ℝ) ≤ t then
      (Real.toNNReal (-Real.log (laplace Y 1 t.toNNReal θ).toReal) : ℝ)
      else (θ : ℝ)) = (θ : ℝ)
    rw [if_neg (not_le.mpr ht)]
