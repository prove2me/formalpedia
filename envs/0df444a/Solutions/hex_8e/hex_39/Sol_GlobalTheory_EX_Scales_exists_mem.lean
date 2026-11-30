-- Prove2me | solution 1 for GlobalTheory.EX.Scales.exists_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T05:01:01.615798+00:00
-- url     : https://prove2.me/submissions/b049bff1-da6c-4a57-9204-c90dc48e5972

import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_87.hex_10.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_Scales
import Theorems.hex_64.hex_16.Thm_GlobalTheory_EX_Scales_unb
import Theorems.hex_c3.hex_87.Thm_GlobalTheory_EX_Scales_scale_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EX
open Formalism.BasicNotions
open GlobalTheory.EX.Scales
variable {la : ℝ}
namespace GlobalTheory.EX.Scales
theorem _root_.solution (S : Scales la) (hla : 1 ≤ la) {eps : ℝ} (h0 : 0 < eps) (h1 : eps < 1 / 52) (y : ℝ) :
    ∃ s : Scale, s.eps = eps ∧ y ≤ s.x ∧ S.Mem s := by
  obtain ⟨x, hw, hx⟩ := S.unb hla (max y 2)
  have h2 : 1 < x := lt_of_lt_of_le (by norm_num) (le_of_max_le_right hx)
  exact ⟨S.scale x eps h2 h0 h1, rfl, le_of_max_le_left hx, S.scale_mem h2 h0 h1 hw⟩
end GlobalTheory.EX.Scales
