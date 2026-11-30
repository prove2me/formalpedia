-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5F.unitBeta_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:27:51.253236+00:00
-- url     : https://prove2.me/submissions/b268927e-81fc-4d16-bc1b-24f206f36d21

import Definitions.hex_e6.hex_fd.Def_V7_Proofs_Stage5AboveTwoLowerS5F_CompletionData
import Definitions.hex_c8.hex_d8.Def_V7_Proofs_Stage5AboveTwoLowerS5F_ObjectiveData
import Theorems.hex_a5.hex_04.Thm_V7_Stage5AboveTwoLowerS5F_unitChi_pos
import Theorems.hex_3a.hex_81.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_repairMpd_pos


set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5F
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLowerS5A2Envelope
namespace V7.Stage5AboveTwoLowerS5F
theorem _root_.solution {p : ℝ} {d T : ℕ} (hp : 2 < p) (hd : 2 ≤ d) (hT : 1 ≤ T) :
    0 < unitChi p T / repairMpd p d :=
  div_pos (unitChi_pos hT) (repairMpd_pos hp hd)
end V7.Stage5AboveTwoLowerS5F
