-- Prove2me | solution 1 for Formalism.MainNotions.KernelEntryData.jet_integrality_of_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:36:16.474348+00:00
-- url     : https://prove2.me/submissions/8ec576d4-88af-451b-96e6-f2f3580a5047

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
open TaylorLogMetric
namespace Formalism.MainNotions.KernelEntryData
theorem _root_.solution (D : D7) (T : Tor D) (e : FamE D) (h : int22 D T e) : JetIntegralityAwayFromD D T e :=
  fun p _ lam hp N N' L L' F hA hC => ((h p lam N N' L L' hA).1 hp F hC).2.1
end Formalism.MainNotions.KernelEntryData
