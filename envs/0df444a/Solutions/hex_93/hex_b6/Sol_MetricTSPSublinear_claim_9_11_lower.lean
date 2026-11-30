-- Prove2me | solution 1 for MetricTSPSublinear.claim_9_11_lower
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:38:37.968946+00:00
-- url     : https://prove2.me/submissions/14c6b4ee-4c26-411c-8d07-569d7bff6eeb

import Mathlib

open MeasureTheory

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    (NI Xp muH muHat : Ω → ℝ) (muG Ustar ε : ℝ) (G : Set Ω) (hG : MeasurableSet G)
    (hNI : MeasureTheory.Integrable NI P)
    (hHat : MeasureTheory.Integrable muHat P)
    (hU : 0 ≤ Ustar) (hε : 0 ≤ ε)
    (hdel : ∀ ω, muG - NI ω - Xp ω ≤ muH ω)
    (hXp : ∀ ω, Xp ω ≤ ε * Ustar)
    (hgood : ∀ ω ∈ G, muH ω ≤ 2 * muHat ω + ε * Ustar / 8)
    (hhat0 : ∀ ω, 0 ≤ muHat ω) (hHle : ∀ ω, muH ω ≤ Ustar)
    (hfail : P.real Gᶜ ≤ ε / 8) :
    muG - 5 * (ε * Ustar) / 4 ≤ ∫ ω, (NI ω + 2 * muHat ω) ∂P := by
  set ind : Ω → ℝ := Gᶜ.indicator (fun _ => Ustar) with hind
  have hindI : Integrable ind P := (integrable_const Ustar).indicator hG.compl
  have hεU : 0 ≤ ε * Ustar := mul_nonneg hε hU
  have hpt : ∀ ω, muG - ε * Ustar - ε * Ustar / 8 - ind ω ≤ NI ω + 2 * muHat ω := by
    intro ω
    by_cases hω : ω ∈ G
    · have : ind ω = 0 := by
        simp only [hind]; exact Set.indicator_of_notMem (show ω ∉ Gᶜ from fun h => h hω) _
      rw [this]
      linarith [hdel ω, hXp ω, hgood ω hω]
    · have : ind ω = Ustar := by
        simp only [hind]; exact Set.indicator_of_mem (show ω ∈ Gᶜ from hω) _
      rw [this]
      linarith [hdel ω, hXp ω, hhat0 ω, hHle ω]
  have hint := integral_mono (f := fun ω => muG - ε * Ustar - ε * Ustar / 8 - ind ω)
    (g := fun ω => NI ω + 2 * muHat ω)
    ((integrable_const (muG - ε * Ustar - ε * Ustar / 8)).sub hindI)
    (hNI.add (hHat.const_mul 2)) hpt
  rw [integral_sub (integrable_const _) hindI, integral_const, probReal_univ, one_smul] at hint
  have hindv : ∫ ω, ind ω ∂P = Ustar * P.real Gᶜ := by
    simp only [hind]; rw [integral_indicator_const _ hG.compl, smul_eq_mul, mul_comm]
  have hb : Ustar * P.real Gᶜ ≤ Ustar * (ε / 8) := mul_le_mul_of_nonneg_left hfail hU
  rw [hindv] at hint
  nlinarith
