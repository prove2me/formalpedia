-- Prove2me | solution 1 for Formalism.MainNotions.KernelEntryData.corollary_valuation_of_theorem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:37:46.341658+00:00
-- url     : https://prove2.me/submissions/7469fb28-44fb-48e3-af84-256b94dbb3c2

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_bc.hex_68.Def_Formalism_SharpRestriction_GlobalSchurBounds_KernelEntryData

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.KernelEntryData
open Formalism.BasicNotions Formalism.MainNotions.G Finset
variable (p : ℕ) {Kc : Type} [Field Kc] (Oc : Subring Kc) (Sh : Shape)
namespace Formalism.MainNotions.KernelEntryData
theorem _root_.solution {rb : ℕ} {nu : Sh.Wt} {Th : MvPowerSeries Sh.ZV Kc} (h : ValuationOneKernel p Oc Sh rb nu Th) :
    KernelValuationBoundGains p Oc Sh rb nu Th := fun TT y hy => (h TT y hy).1
end Formalism.MainNotions.KernelEntryData
