-- Prove2me | solution 1 for DynPricingCov.corollary_1
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-16T18:23:12.390486+00:00
-- url     : https://prove2.me/submissions/13d4735a-fe7f-41ce-8be8-d40b39c55dd2

import Mathlib
import Definitions.hex_e4.hex_b5.Def_SelfNormalizedProcess
import Definitions.hex_96.hex_87.Def_DynPricingCov_Model
import Definitions.hex_4c.hex_56.Def_DynPricingCov_UCBPricing
import Theorems.hex_c0.hex_e3.Thm_DynPricingCov_proposition_1
import Theorems.hex_90.hex_0f.Thm_BanditAlgorithm_elliptical_potential_lemma

open MeasureTheory ProbabilityTheory Matrix DynPricingCov

theorem solution {Ω : Type} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d T : ℕ} (hd : 1 ≤ d) (hT : 1 ≤ T)
    {X : Set (Fin d → ℝ)} {x : ℕ → Fin d → ℝ} (hx : ∀ t ∈ Finset.Icc 1 T, x t ∈ X)
    {θbar plo phi Dbar glo ghi σbar : ℝ} {g : ℝ → ℝ} {θstar : Fin (d + d) → ℝ}
    (h1 : Assumption1 X θbar plo phi Dbar g θstar) (h2 : Assumption2 X θbar plo phi glo ghi g)
    {ℱ : Filtration ℕ mΩ} {ε : ℕ → Ω → ℝ} (h3 : Assumption3 P ℱ σbar ε)
    {p : ℕ → Ω → ℝ}
    (hp : ∀ t ∈ Finset.Icc 1 T, Measurable[ℱ (t - 1)] (p t) ∧ ∀ ω, p t ω ∈ Set.Icc plo phi)
    {lam : ℝ} (hlam : 0 < lam) {θhat : ℕ → Ω → Fin (d + d) → ℝ}
    (hθhat : ∀ t ∈ Finset.Icc 1 T, ∀ ω, IsQMLE g glo lam θbar θstar x ε p t ω (θhat t ω)) :
    P.real {ω | ∃ t ∈ Finset.Icc 1 T,
      radius d T θbar σbar glo lam ≤ mNorm (designM lam x p t ω) (θhat t ω - θstar)} ≤
      1 / (T : ℝ) := by
  by_cases hT1 : T = 1
  · subst hT1
    simp only [Nat.cast_one, div_one]
    calc P.real {ω | ∃ t ∈ Finset.Icc 1 1,
          radius d 1 θbar σbar glo lam ≤ mNorm (designM lam x p t ω) (θhat t ω - θstar)}
        ≤ P.real Set.univ := measureReal_mono (Set.subset_univ _)
      _ = 1 := by simp [Measure.real]
  · have hT2 : 2 ≤ T := by omega
    have hTpos : (0 : ℝ) < T := by positivity
    have hTgt1 : (1 : ℝ) < T := by exact_mod_cast (by omega : 1 < T)
    set δ : ℝ := 1 / (T : ℝ)
    have hδ : δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨one_div_pos.mpr hTpos, (div_lt_one hTpos).mpr hTgt1⟩
    have hprop := DynPricingCov.proposition_1 hd hT hx h1 h2 h3 hp hlam hθhat hδ
    refine le_trans (measureReal_mono ?_) hprop
    intro ω hω
    rcases hω with ⟨t, ht, hrad⟩
    refine ⟨t, ht, le_trans ?_ hrad⟩
    have h1δ : 1 / δ = (T : ℝ) := by simp [δ]
    rw [h1δ]
    unfold radius
    have hcoef : 0 ≤ 2 * σbar / glo := by
      have := h3.sigma_pos
      have := h2.glo_pos
      positivity
    gcongr
    -- Bound log(det M_t / lam^(d+d)) ≤ 2 * d * log((2*d*lam + T) / (2*d*lam))
    have hd' : 0 < d + d := by omega
    set V₀ : Matrix (Fin (d + d)) (Fin (d + d)) ℝ := lam • 1
    have hV₀ : V₀.PosDef := Matrix.PosDef.one.smul hlam
    have hdetV₀ : V₀.det = lam ^ (d + d) := by
      simp [V₀, Fintype.card_fin]
    have htrV₀ : V₀.trace = (2 * d : ℝ) * lam := by
      simp [V₀, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
      ring
    have htT : t ≤ T := (Finset.mem_Icc.mp ht).2
    have ha : ∀ s ∈ Finset.range t,
        Real.sqrt (zProc x p (s + 1) ω ⬝ᵥ zProc x p (s + 1) ω) ≤ 1 := by
      intro s hs
      have hsT : s + 1 ∈ Finset.Icc 1 T := by
        simp only [Finset.mem_range] at hs
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      exact h1.z_norm_le (x (s + 1)) (hx (s + 1) hsT) (p (s + 1) ω) ((hp (s + 1) hsT).2 ω)
    have hepl := (BanditAlgorithm.elliptical_potential_lemma hd' hV₀ (fun s => zProc x p s ω) ha).2
    have hMeq : V₀ + ∑ s ∈ Finset.range t,
        vecMulVec (zProc x p (s + 1) ω) (zProc x p (s + 1) ω) = designM lam x p t ω := rfl
    rw [hMeq, hdetV₀, htrV₀] at hepl
    have hrpow : (lam ^ (d + d)) ^ ((1 : ℝ) / ((d + d : ℕ) : ℝ)) = lam := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlam.le]
      have hne : ((d + d : ℕ) : ℝ) ≠ 0 := by positivity
      rw [mul_one_div_cancel hne, Real.rpow_one]
    rw [hrpow] at hepl
    have hcast : ((d + d : ℕ) : ℝ) = 2 * (d : ℝ) := by push_cast; ring
    rw [hcast] at hepl
    have hlog_t : Real.log ((designM lam x p t ω).det / lam ^ (d + d)) ≤
        2 * (d : ℝ) * Real.log ((2 * (d : ℝ) * lam + (t : ℝ)) / (2 * (d : ℝ) * lam)) := by
      have h1' : (2 * (d : ℝ) * lam + (t : ℝ) * 1 ^ 2) / (2 * (d : ℝ) * lam) =
          (2 * (d : ℝ) * lam + (t : ℝ)) / (2 * (d : ℝ) * lam) := by ring
      rw [h1'] at hepl
      linarith
    have hlog_mono :
        Real.log ((2 * (d : ℝ) * lam + (t : ℝ)) / (2 * (d : ℝ) * lam)) ≤
          Real.log ((2 * (d : ℝ) * lam + (T : ℝ)) / (2 * (d : ℝ) * lam)) := by
      have hdpos : (0 : ℝ) < d := by positivity
      have hden : 0 < 2 * (d : ℝ) * lam := by positivity
      have hnum_pos : 0 < 2 * (d : ℝ) * lam + (t : ℝ) := by positivity
      apply Real.log_le_log (div_pos hnum_pos hden)
      apply div_le_div_of_nonneg_right _ hden.le
      have htT' : (t : ℝ) ≤ (T : ℝ) := by exact_mod_cast htT
      linarith
    have h2d : 0 ≤ 2 * (d : ℝ) := by positivity
    calc Real.log ((designM lam x p t ω).det / lam ^ (d + d))
        ≤ 2 * (d : ℝ) * Real.log ((2 * (d : ℝ) * lam + (t : ℝ)) / (2 * (d : ℝ) * lam)) := hlog_t
      _ ≤ 2 * (d : ℝ) * Real.log ((2 * (d : ℝ) * lam + (T : ℝ)) / (2 * (d : ℝ) * lam)) :=
          mul_le_mul_of_nonneg_left hlog_mono h2d
