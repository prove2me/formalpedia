-- Prove2me | solution 1 for PhoenixPeakSensitivityV2.phoenix_manski_he17_vs_he18_certification
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T07:50:56.713458+00:00
-- url     : https://prove2.me/submissions/9b2003ea-c156-48dd-9929-926e12b3caab

import Definitions.hex_bb.hex_55.Def_PhoenixPeakSensitivityV2_9AGVKP

open PhoenixPeakSensitivityV2

theorem solution :
    qLt ⟨49, 50, by decide⟩ qRatioHE16S ∧
    qLt ⟨2216, 10000, by decide⟩ (qSub ⟨49, 50, by decide⟩ qRatioHE17S) ∧
    qLt (qSub ⟨49, 50, by decide⟩ qRatioHE17S) ⟨2217, 10000, by decide⟩ ∧
    qLt ⟨1965, 10000, by decide⟩ (qSub ⟨49, 50, by decide⟩ qRatioHE20S) ∧
    qLt (qSub ⟨49, 50, by decide⟩ qRatioHE20S) ⟨1966, 10000, by decide⟩ := by
  decide +kernel
