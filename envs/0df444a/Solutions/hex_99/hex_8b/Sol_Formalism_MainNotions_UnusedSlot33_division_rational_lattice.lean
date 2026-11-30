-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot33.division_rational_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:11:51.343168+00:00
-- url     : https://prove2.me/submissions/17b3d4fc-175a-4723-9332-906c1f01af93

import Definitions.hex_ca.hex_a9.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_LemmaOneSevenOfFiniteOrder
import Definitions.hex_35.hex_d3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_CMFieldLemmas
import Definitions.hex_e3.hex_8e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_PairwiseIndependenceComplementHolds
import Definitions.hex_0d.hex_c4.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_FinOrdAd
import Definitions.hex_6b.hex_ae.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_DivisionRationalLattice
import Theorems.hex_cf.hex_0c.Thm_Formalism_MainNotions_Ext_finOrdG_holds
import Theorems.hex_0e.hex_03.Thm_Formalism_MainNotions_UnusedSlot33_finiteModel_of_heckeEstimate
import Theorems.hex_54.hex_9d.Thm_Formalism_MainNotions_UnusedSlot33_finite_order_of_totally_real


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot33
namespace Formalism.MainNotions.UnusedSlot33
theorem _root_.solution (D : Formalism.BasicNotions.D7) : division_rows_rational_lattice D :=
  finiteModel_of_heckeEstimate D (finite_order_of_totally_real Formalism.MainNotions.Ext.finOrdG_holds D)
end Formalism.MainNotions.UnusedSlot33
