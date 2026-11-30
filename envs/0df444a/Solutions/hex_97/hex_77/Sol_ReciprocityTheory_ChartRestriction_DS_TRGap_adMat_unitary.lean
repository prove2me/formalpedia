-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.adMat_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:16:19.107146+00:00
-- url     : https://prove2.me/submissions/a24c1136-9780-47dc-a149-f234e12491d2

import Definitions.hex_d2.hex_c7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_IsPhysSet
import Definitions.hex_ab.hex_ca.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AdMatConjTranspose
import Theorems.hex_f6.hex_56.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_adMat_mul
import Theorems.hex_e9.hex_6c.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_adMat_one
import Theorems.hex_3b.hex_b2.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_adMat_conjTranspose
import Theorems.hex_c1.hex_00.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_kset_conjTranspose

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
theorem _root_.solution {k : Matrix (Fin n) (Fin n) ℂ} (hk : k ∈ Kset ε) : (adMat ε k)ᴴ * adMat ε k = 1 := by
  rw [adMat_conjTranspose, ← adMat_mul (kset_conjTranspose hk) hk]
  have : kᴴ * k = 1 := by
    have := hk.1
    rw [Matrix.mem_unitaryGroup_iff'] at this
    rwa [star_eq_conjTranspose] at this
  rw [this, adMat_one]
end ReciprocityTheory.ChartRestriction.DS.TRGap
