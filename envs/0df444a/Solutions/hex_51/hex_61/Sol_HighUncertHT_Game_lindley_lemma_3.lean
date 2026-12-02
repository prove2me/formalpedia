-- Prove2me | solution 1 for HighUncertHT.Game.lindley_lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:39:45.97381+00:00
-- url     : https://prove2.me/submissions/07285411-3d14-4645-aa4d-728667d7737c

import Mathlib
import Definitions.hex_77.hex_69.Def_HighUncertHT_Game_Setting
import Definitions.hex_bd.hex_49.Def_HighUncertHT_Game_System
import Definitions.hex_58.hex_91.Def_HighUncertHT_Game_Strategy
import Definitions.hex_b7.hex_8d.Def_HighUncertHT_Game_Control
import Definitions.hex_f4.hex_5b.Def_HighUncertHT_Game_Priority
import Definitions.hex_73.hex_35.Def_HighUncertHT_Game_Lindley
import Theorems.hex_ac.hex_2e.Thm_HighUncertHT_Game_eq_57
import Theorems.hex_fb.hex_5a.Thm_HighUncertHT_Game_lemma_3
import Theorems.hex_4a.hex_0f.Thm_HighUncertHT_Game_betaStar_admissible
import Theorems.hex_e4.hex_53.Thm_HighUncertHT_Game_ae_ctrlPath_mem_pathSpace
import Theorems.hex_19.hex_c4.Thm_HighUncertHT_Game_aemeasurable_supNorm

open MeasureTheory Filter Topology
open scoped ENNReal

namespace HighUncertHT.Game.C3

variable {L : ℕ}

instance law_isProb {S : Setting L} {n : ℕ} (f : AdversaryControl S n) :
    IsProbabilityMeasure f.law := by
  unfold AdversaryControl.law; infer_instance

lemma lindley_congr (n : ℕ) {J J' : ℕ → Fin L → ℝ} (h : ∀ k, 1 ≤ k → J k = J' k) (m : ℕ) :
    lindley n J m = lindley n J' m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [lindley, lindley, ih, h (m + 1) (Nat.succ_pos m)]

lemma lindley_ctrlPath {S : Setting L} {n : ℕ} (f : AdversaryControl S n) (ω : ℕ → Fin L → ℝ)
    (m : ℕ) : lindley n (fun k => (f.ctrlPath ω (k - 1)).2) m = lindley n ω m := by
  apply lindley_congr
  intro k hk
  simp only [AdversaryControl.ctrlPath]
  congr 1; omega

lemma sq_add_le (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  rcases eq_or_ne a ⊤ with ha | ha
  · simp [ha]
  rcases eq_or_ne b ⊤ with hb | hb
  · simp [hb]
  lift a to NNReal using ha
  lift b to NNReal using hb
  rw [← ENNReal.coe_add, ← ENNReal.coe_pow, ← ENNReal.coe_pow, ← ENNReal.coe_pow, ← ENNReal.coe_add,
    ← ENNReal.coe_two, ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
  push_cast
  nlinarith [sq_nonneg ((a : ℝ) - b)]

/-- pathwise: `max_{k ≤ K} W_k ≤ ‖Ŵ^{tot}‖_{K/n} + 2` -/
lemma max_le_supNorm (S : Setting L) {n : ℕ} (hn : 1 ≤ n) (f : AdversaryControl S n)
    {ω : ℕ → Fin L → ℝ} (hω : f.ctrlPath ω ∈ pathSpace S n) (K : ℕ) :
    ENNReal.ofReal ((Finset.range (K + 1)).sup' Finset.nonempty_range_add_one
        (fun k => lindley n ω k)) ≤
      supNorm (fun s => scaledTotalWorkload n (f.ctrlPath ω)
        (betaStar S n (f.ctrlPath ω)) s) ((K : ℝ) / n) + 2 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨k, hk, hkeq⟩ := Finset.exists_mem_eq_sup' Finset.nonempty_range_add_one
    (fun k => lindley n ω k)
  rw [hkeq]
  have hkK : k ≤ K := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have h57 := eq_57 S n hn (betaStar S n) (betaStar_admissible S n hn) (f.ctrlPath ω) hω
    ((k : ℝ) / n) (by positivity)
  have hfl : ⌊(n : ℝ) * ((k : ℝ) / n)⌋₊ = k := by
    rw [show (n : ℝ) * ((k : ℝ) / n) = k by field_simp, Nat.floor_natCast]
  rw [hfl, lindley_ctrlPath] at h57
  have hs : 1 ≤ Real.sqrt n := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have h2 : 2 / Real.sqrt n ≤ 2 := div_le_self (by norm_num) hs
  set W := scaledTotalWorkload n (f.ctrlPath ω) (betaStar S n (f.ctrlPath ω)) ((k : ℝ) / n)
  have hle : lindley n ω k ≤ |W| + 2 := by
    have := (abs_le.1 h57).1; have := le_abs_self W; linarith
  have hmem : (k : ℝ) / n ∈ Set.Icc (0 : ℝ) ((K : ℝ) / n) :=
    ⟨by positivity, div_le_div_of_nonneg_right (by exact_mod_cast hkK) hnpos.le⟩
  calc ENNReal.ofReal (lindley n ω k) ≤ ENNReal.ofReal (|W| + 2) := ENNReal.ofReal_le_ofReal hle
    _ = ENNReal.ofReal |W| + 2 := by
        rw [ENNReal.ofReal_add (abs_nonneg _) (by norm_num)]; simp
    _ ≤ _ := by
        gcongr
        exact le_iSup₂ (f := fun s (_ : s ∈ Set.Icc (0 : ℝ) ((K : ℝ) / n)) =>
          ENNReal.ofReal |scaledTotalWorkload n (f.ctrlPath ω) (betaStar S n (f.ctrlPath ω)) s|)
          ((k : ℝ) / n) hmem

theorem lindley_lemma_3 (S : Setting L) :
    ∃ c : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ f : AdversaryControl S n, ∀ K : ℕ,
      ∫⁻ ω, ENNReal.ofReal ((Finset.range (K + 1)).sup' Finset.nonempty_range_add_one
          (fun k => lindley n ω k)) ^ 2 ∂f.law ≤ ENNReal.ofReal (c * ((K : ℝ) / n + 1) ^ 2) := by
  obtain ⟨c0, hc0⟩ := lemma_3 S
  set c := max c0 0
  refine ⟨2 * c + 8, fun n hn f K => ?_⟩
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  set t := (K : ℝ) / n with ht
  have ht0 : 0 ≤ t := by positivity
  have hβ := betaStar_admissible S n hn
  have hW := (hc0 n hn t ht0 f _ hβ).1
  have hWc : ∫⁻ ω, supNorm (fun s => scaledTotalWorkload n (f.ctrlPath ω)
      (betaStar S n (f.ctrlPath ω)) s) t ^ 2 ∂f.law ≤ ENNReal.ofReal (c * (t + 1) ^ 2) :=
    hW.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))
  have haem : AEMeasurable (fun ω => supNorm (fun s => scaledTotalWorkload n (f.ctrlPath ω)
      (betaStar S n (f.ctrlPath ω)) s) t) f.law := by
    refine (aemeasurable_supNorm S n hn f _ hβ (fun _ => 0) (fun _ => 1) t).congr
      (Filter.Eventually.of_forall fun ω => ?_)
    simp only
    congr 1
    funext s
    simp [scaledTotalWorkload]
  calc ∫⁻ ω, ENNReal.ofReal ((Finset.range (K + 1)).sup' Finset.nonempty_range_add_one
          (fun k => lindley n ω k)) ^ 2 ∂f.law
      ≤ ∫⁻ ω, (2 * supNorm (fun s => scaledTotalWorkload n (f.ctrlPath ω)
          (betaStar S n (f.ctrlPath ω)) s) t ^ 2 + 8) ∂f.law := by
        apply lintegral_mono_ae
        filter_upwards [ae_ctrlPath_mem_pathSpace S n f] with ω hω
        refine (pow_le_pow_left₀ bot_le (max_le_supNorm S hn f hω K) 2).trans ?_
        refine (sq_add_le _ _).trans (le_of_eq ?_)
        rw [mul_add]; congr 1; norm_num
    _ = 2 * ∫⁻ ω, supNorm (fun s => scaledTotalWorkload n (f.ctrlPath ω)
          (betaStar S n (f.ctrlPath ω)) s) t ^ 2 ∂f.law + 8 := by
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul'' _ (haem.pow_const 2)]
        simp
    _ ≤ 2 * ENNReal.ofReal (c * (t + 1) ^ 2) + 8 := by gcongr
    _ ≤ ENNReal.ofReal ((2 * c + 8) * (t + 1) ^ 2) := by
        have hc : 0 ≤ c := le_max_right _ _
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by simp,
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        have : 1 ≤ (t + 1) ^ 2 := by nlinarith
        nlinarith

end HighUncertHT.Game.C3

open HighUncertHT.Game MeasureTheory in
theorem solution {L : ℕ} (S : Setting L) :
    ∃ c : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ f : AdversaryControl S n, ∀ K : ℕ,
      ∫⁻ ω, ENNReal.ofReal ((Finset.range (K + 1)).sup' Finset.nonempty_range_add_one
          (fun k => lindley n ω k)) ^ 2 ∂f.law ≤ ENNReal.ofReal (c * ((K : ℝ) / n + 1) ^ 2) :=
  C3.lindley_lemma_3 S
