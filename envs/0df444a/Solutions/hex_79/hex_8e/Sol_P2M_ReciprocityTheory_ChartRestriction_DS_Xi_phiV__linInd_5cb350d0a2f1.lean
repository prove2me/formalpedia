-- Prove2me | solution 1 for P2M_ReciprocityTheory_ChartRestriction_DS_Xi_phiV__linInd_5cb350d0a2f1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T03:32:54.916051+00:00
-- url     : https://prove2.me/submissions/be5b4cf4-6473-4f4d-baf9-c70cc3b51edf

import Definitions.hex_10.hex_48.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_ExistsKmat
import Definitions.hex_03.hex_8c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_ProdIicCastLE
import Theorems.hex_39.hex_8d.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Xi_GS_phiV__linInd__045855674bf9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Xi
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B
namespace ReciprocityTheory.ChartRestriction.DS.Xi
theorem _root_.solution (k r : ℕ) (hk : 1 ≤ k) : LinearIndependent ℂ (phiV' k r) := GS.phiV'_linInd' hk
end ReciprocityTheory.ChartRestriction.DS.Xi
