-- Prove2me | solution 1 for PhoenixPeakSensitivityV2.phoenix_may3_may4_author_brackets
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:50:29.328208+00:00
-- url     : https://prove2.me/submissions/f0bb60f9-127a-49cc-9750-81c1d9555c5d

import Definitions.hex_bb.hex_55.Def_PhoenixPeakSensitivityV2_9AGVKP

open PhoenixPeakSensitivityV2

theorem solution :
    qLt ⟨7583, 10000, by decide⟩ qRatioHE17S ∧ qLt qRatioHE17S ⟨7584, 10000, by decide⟩ ∧
    qLt ⟨7534, 10000, by decide⟩ qRatioHE17E ∧ qLt qRatioHE17E ⟨7535, 10000, by decide⟩ ∧
    qLt ⟨9898, 10000, by decide⟩ qRatioHE16S ∧ qLt qRatioHE16S ⟨9899, 10000, by decide⟩ ∧
    qLt ⟨9896, 10000, by decide⟩ qRatioHE16E ∧ qLt qRatioHE16E ⟨9897, 10000, by decide⟩ ∧
    qLt ⟨6874, 10000, by decide⟩ qRatioHE18S ∧ qLt qRatioHE18S ⟨6875, 10000, by decide⟩ ∧
    qLt ⟨7660, 10000, by decide⟩ qDirectStart ∧ qLt qDirectStart ⟨7661, 10000, by decide⟩ ∧
    qLt ⟨7612, 10000, by decide⟩ qDirectEnd ∧ qLt qDirectEnd ⟨7613, 10000, by decide⟩ := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
