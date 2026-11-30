-- Prove2me | solution 1 for ThreeSum.LightTernaryBankCoordinate.time_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T09:02:49.999875+00:00
-- url     : https://prove2.me/submissions/b49d41c1-d4e6-4b01-9483-d9e92394c170

import Definitions.hex_44.hex_21.Def_Submission_ThreeSum_LightTernaryBankAssembly
import Definitions.hex_fd.hex_d8.Def_Submission_ThreeSum_LightTernaryBankResources
import Theorems.hex_08.hex_34.Thm_ThreeSum_LightMaskBits_time_bound
import Theorems.hex_53.hex_e2.Thm_ThreeSum_LightTernaryInversePass_time_bound
import Theorems.hex_2e.hex_b6.Thm_ThreeSum_LightTernaryLookup_time_bound
import Theorems.hex_92.hex_3a.Thm_ThreeSum_LightTernaryMetadata_time_bound
import Theorems.hex_2a.hex_e2.Thm_ThreeSum_LightTernaryPass_time_bound


set_option autoImplicit false
open ThreeSum ThreeSum.LightTernaryBankCoordinate
namespace ThreeSum.LightTernaryBankCoordinate
theorem _root_.solution (N L n : ℕ) : time N L n≤3000*(N+L+1)*(n+1) := by
  have hm := LightTernaryMetadata.time_bound (2*N) n
  have hp := LightTernaryPass.time_bound L n
  unfold time
  nlinarith only [hm,hp]
end ThreeSum.LightTernaryBankCoordinate
