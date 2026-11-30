-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Rec.cQ_cQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:31:10.352127+00:00
-- url     : https://prove2.me/submissions/d30c626e-e581-43c2-858b-86f0b73f6332

import Definitions.hex_38.hex_70.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_Assemble
import Definitions.hex_53.hex_5d.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_SplitElementExistsHolds
import Theorems.hex_b2.hex_f2.Thm_Formalism_L2_PairingIndexBounds_Rec_mem_cQ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped nonZeroDivisors
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Rec
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.L2.PairingIndexBounds.Mv Formalism.L2.Th1.H Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
namespace Formalism.L2.PairingIndexBounds.Rec
theorem _root_.solution (D : D7) (Q : HeightOneSpectrum (𝓞 D.host.E)) : cQ D (cQ D Q) = Q := by
  ext x; rw [mem_cQ, mem_cQ, cO_cO]
end Formalism.L2.PairingIndexBounds.Rec
