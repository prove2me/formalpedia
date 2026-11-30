-- Prove2me | solution 1 for MetricTSPSublinear.lemma_8_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:36:52.12526+00:00
-- url     : https://prove2.me/submissions/b77e517e-0cf2-4ac7-9cae-da696ab834ce

import Definitions.hex_ff.hex_dc.Def_MTSPR_S8Y

open scoped Classical

theorem solution {n : ℕ} {I : MTSPS8.Inst n} {Co : MTSPS8.Core I} (Cm : MTSPS8.Cmp I Co)
    (pr : MTSPS8.Par) {Ω : Type} [Fintype Ω] [Nonempty Ω] (dec : Ω → MTSPS8.CellDec Co)
    {δ βbuf κ : ℝ} (hPD : MTSPS8.PortDensity Co dec pr.ℓ δ βbuf κ) (hok : MTSPS8.ParOK Co pr δ)
    (KP : ∀ ω, (dec ω).Idx → ℝ)
    (hKP : ∀ ω P, ¬ (dec ω).Contracted pr P → (dec ω).IsKPBound P (KP ω P)) :
    MTSPS8.avg (fun ω => ∑ P ∈ Finset.univ.filter (fun P => ¬ (dec ω).Contracted pr P),
        ((dec ω).wP P - (dec ω).wBP Cm P + (dec ω).RP Cm P)) -
      pr.Q * MTSPS8.cDam Co.r pr.ℓ δ Co.μ * Cm.wB -
      12 * Co.r * (MetricTSPSublinear.cutLP I.d Co.S / pr.ℓ + κ) -
      n * Co.r * (36 * Co.r / pr.ℓ + δ) ≤
    MTSPS8.avg (fun ω => ∑ P ∈ Finset.univ.filter (fun P => ¬ (dec ω).Contracted pr P), KP ω P) := by
  exact MTSPS8.lemma_8_3_final Cm pr dec hPD hok KP hKP
