-- Prove2me | solution 1 for MetricTSPSublinear.claim_8_12
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:19:27.658877+00:00
-- url     : https://prove2.me/submissions/8f76855f-23d4-4111-981b-f47f24934ffd

import Definitions.hex_e2.hex_03.Def_MTSPR_S8X

open scoped Classical

open MTSPS8 in
theorem solution {n : ℕ} {I : MTSPS8.Inst n} {Co : MTSPS8.Core I} (Cm : MTSPS8.Cmp I Co)
    (pr : MTSPS8.Par) {Ω : Type} [Fintype Ω] [Nonempty Ω] (dec : Ω → MTSPS8.CellDec Co)
    {δ βbuf κ : ℝ} (hPD : MTSPS8.PortDensity Co dec pr.ℓ δ βbuf κ) (hok : MTSPS8.ParOK Co pr δ) :
    MTSPS8.avg (fun ω => ∑ P ∈ Finset.univ.filter (fun P => (dec ω).Contracted pr P),
        (dec ω).GPcon pr Cm P) ≤ 3 * n * Co.r * (6 * pr.lam * Co.r / pr.ℓ + δ) := by
  exact MTSPS8.claim_8_12_pf Cm pr dec hPD hok
