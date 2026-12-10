-- Prove2me | solution 1 for PhoenixPeakSensitivityV2.phoenix_csv_xlsx_sub_ulp
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:50:17.993194+00:00
-- url     : https://prove2.me/submissions/e6cb1f5a-1c49-4076-b6bf-36f4e4b1674e

import Definitions.hex_bb.hex_55.Def_PhoenixPeakSensitivityV2_9AGVKP

open PhoenixPeakSensitivityV2

theorem solution :
    qLt ⟨7, 1000000000000, by decide⟩ ⟨1, 137438953472, by decide⟩ ∧
    qLt ⟨4, 1000000000000, by decide⟩ ⟨1, 137438953472, by decide⟩ := by
  exact ⟨by decide, by decide⟩
