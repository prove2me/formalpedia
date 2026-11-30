-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.adPhys_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:14:10.842134+00:00
-- url     : https://prove2.me/submissions/ae5ff3b6-9143-4e82-88de-5d2d180872d0

import Definitions.hex_d2.hex_c7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_IsPhysSet
import Definitions.hex_ab.hex_ca.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AdMatConjTranspose
import Theorems.hex_f6.hex_56.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_adMat_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ} {ε : Fin n → Bool}
namespace ReciprocityTheory.ChartRestriction.DS.TRGap
theorem _root_.solution {k k' : Matrix (Fin n) (Fin n) ℂ} (hk : k ∈ Kset ε) (hk' : k' ∈ Kset ε) :
    adPhys ε (k * k') = adPhys ε k ∘ₗ adPhys ε k' := by
  rw [adPhys, adPhys, adPhys, adMat_mul hk hk', Matrix.mulVecLin_mul]
end ReciprocityTheory.ChartRestriction.DS.TRGap
