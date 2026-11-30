-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.pmat_adK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:42:12.82524+00:00
-- url     : https://prove2.me/submissions/7593d689-cfa7-4e0c-8654-5f809d5f59c8

import Definitions.hex_8a.hex_c6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_TraceMulSelfEqSumEigenvaluesSq
import Definitions.hex_31.hex_5c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_AdKMeasurePreserving
import Theorems.hex_44.hex_15.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_inP_conj__55ffd0fcff5e
import Theorems.hex_68.hex_e9.Thm_ReciprocityTheory_ChartRestriction_DS_pmat_coords
import Theorems.hex_33.hex_21.Thm_ReciprocityTheory_ChartRestriction_DS_pmat_inP


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution {ε : Fin n → Bool} (k : KG ε) (z : PCoord ε → ℂ) :
    pmat (adK k z) = toMK k * pmat z * (toMK k)ᴴ := pmat_coords _ (inP_conj₂ k _ (pmat_inP z))
end ReciprocityTheory.ChartRestriction.DS
