-- Prove2me | solution 1 for SensitivityPublishing213303.periodic_upper
-- status  : ACCEPTED   (prove)
-- author  : @yousofy
-- created : 2026-10-27T20:06:27.274783+00:00
-- url     : https://prove2.me/submissions/1e51f5a3-3870-4f37-9f76-8b0fcdcf5040

import Definitions.hex_f6.hex_1a.Def_BS2_b3ba934b_Endpoint40Campaign
import Definitions.hex_89.hex_85.Def_BS2_b3ba934b_Endpoint40Assembly
import Theorems.hex_99.hex_be.Thm_BS2_b3ba934b_Cert_40_RawNumerical0
import Theorems.hex_7e.hex_88.Thm_BS2_b3ba934b_Cert_40_RawNumerical1
import Theorems.hex_b7.hex_14.Thm_BS2_b3ba934b_Cert_40_RawNumerical2
import Theorems.hex_da.hex_9b.Thm_BS2_b3ba934b_Cert_40_RawNumerical3
import Theorems.hex_90.hex_5b.Thm_BS2_b3ba934b_Cert_RecordsComplete
set_option autoImplicit false

theorem solution : ∀ m : ℕ, ThreeBoundFullProfile.Upper (Sensitivity10007Endpoint40.family (4*m))
  (ThreeBoundFullProfile.scale (31739938^m) ThreeBoundNumeric.Endpoint40.profile0) := by
  have hraw : ThreeBoundNumeric.Endpoint40.RawNumericalBounds := by
    intro p
    fin_cases p
    · exact BS2_b3ba934b_Cert_40_RawNumerical0
    · exact BS2_b3ba934b_Cert_40_RawNumerical1
    · exact BS2_b3ba934b_Cert_40_RawNumerical2
    · exact BS2_b3ba934b_Cert_40_RawNumerical3
  exact ThreeBoundNumeric.Endpoint40.periodic_upper
    (ThreeBoundEndpoint40Campaign.raw_preserves_of_records BS2_b3ba934b_Cert_RecordsComplete) hraw
