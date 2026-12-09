-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.zeroDiscountInfiniteBarrier
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T23:54:37.156645+00:00
-- url     : https://prove2.me/submissions/26748f87-4808-4a4f-bea0-3b4f1d31c080

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (p : ℝ)
    (g : ℝ → ℝ) (hg : ∀ b ≥ 0, 0 < g b) (hlim : Tendsto g atTop (𝓝 0))
    (hval : ∀ b ≥ 0, IsParisianPolicy L 0 (barrierStrategy L 0 b) ∧
      actualBarrierValue L p 0 b 0 = ENNReal.ofReal (1 / g b)) :
    (∀ b ≥ 0, actualBarrierValue L p 0 b 0 < ⊤) ∧
    (⨆ (b : ℝ) (_ : 0 ≤ b), actualBarrierValue L p 0 b 0) = ⊤ ∧
    optimalValue L p 0 0 = ⊤ ∧
    ¬ ∃ b : ℝ, IsOptimalBarrier L p 0 b := by
  have hf (b : ℝ) (hb : 0 ≤ b) : actualBarrierValue L p 0 b 0 < ⊤ := by
    rw [(hval b hb).2]
    exact ENNReal.ofReal_lt_top
  have hs : (⨆ (b : ℝ) (_ : 0 ≤ b), actualBarrierValue L p 0 b 0) = ⊤ := by
    apply ENNReal.eq_top_of_forall_nnreal_le
    intro z
    have hz : (0 : ℝ) < (z : ℝ) + 1 := by positivity
    have he := hlim (Iio_mem_nhds (inv_pos.mpr hz))
    obtain ⟨b, hb, hgb⟩ := (eventually_ge_atTop (0 : ℝ)).and he |>.exists
    have hh : (z : ℝ) ≤ 1 / g b := by
      change g b < ((z : ℝ)+1)⁻¹ at hgb
      have hh := (lt_div_iff₀ hz).1 (show g b < 1 / ((z : ℝ)+1) by simpa [one_div] using hgb)
      have hz0 : 0 ≤ (z : ℝ) := z.coe_nonneg
      apply (le_div_iff₀ (hg b hb)).2
      nlinarith
    calc
      (z : ℝ≥0∞) = ENNReal.ofReal (z : ℝ) := ENNReal.ofReal_coe_nnreal.symm
      _ ≤ actualBarrierValue L p 0 b 0 := by
        rw [(hval b hb).2]
        exact ENNReal.ofReal_le_ofReal hh
      _ ≤ _ := le_iSup_of_le b (le_of_eq (iSup_pos (f := fun _ : 0 ≤ b => actualBarrierValue L p 0 b 0) hb).symm)
  have ho : optimalValue L p 0 0 = ⊤ := by
    apply top_unique
    rw [← hs]
    refine iSup_le (fun b => iSup_le (fun hb => ?_))
    unfold actualBarrierValue optimalValue
    exact le_iSup_of_le (barrierStrategy L 0 b) (le_iSup_of_le (hval b hb).1 le_rfl)
  refine ⟨hf, hs, ho, ?_⟩
  rintro ⟨b, hb, hv⟩
  have h := hf b hb
  rw [(hv 0).2, ho] at h
  exact (lt_irrefl _) h
