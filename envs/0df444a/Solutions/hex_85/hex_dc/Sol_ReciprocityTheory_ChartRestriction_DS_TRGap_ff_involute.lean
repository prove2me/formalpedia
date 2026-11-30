-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.ff_involute
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:16:31.978168+00:00
-- url     : https://prove2.me/submissions/428e3d5e-d797-4213-94b8-7678b96e0925

import Definitions.hex_d2.hex_c7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_IsPhysSet
import Definitions.hex_ab.hex_ca.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AdMatConjTranspose
import Theorems.hex_08.hex_d4.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_ff_comp_involute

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
theorem _root_.solution (k : Matrix (Fin n) (Fin n) ℂ) (x : Fock n) :
    ff ε k (CliffordAlgebra.involute x) = CliffordAlgebra.involute (ff ε k x) :=
  AlgHom.congr_fun (ff_comp_involute k) x
end ReciprocityTheory.ChartRestriction.DS.TRGap
