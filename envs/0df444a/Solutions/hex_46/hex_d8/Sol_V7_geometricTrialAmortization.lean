-- Prove2me | solution 1 for V7.geometricTrialAmortization
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:55:04.121076+00:00
-- url     : https://prove2.me/submissions/53fa4805-5ea1-4146-bcf9-56f9ca0ef6b0

import Definitions.hex_28.hex_fd.Def_V7_Proofs_Stage2Resume_Transport
import Definitions.hex_81.hex_3d.Def_V7_Proofs_Stage2Resume_Amortization
import Theorems.hex_66.hex_64.Thm_V7_Stage2Resume_geometricTrialAmortization

set_option autoImplicit true
open V7
namespace V7
theorem _root_.solution : V7.GeometricTrialAmortizationStatement :=
  Stage2Resume.geometricTrialAmortization
end V7
