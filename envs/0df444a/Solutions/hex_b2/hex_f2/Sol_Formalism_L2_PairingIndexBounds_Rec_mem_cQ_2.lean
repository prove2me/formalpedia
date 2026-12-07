-- Prove2me | solution 2 for Formalism.L2.PairingIndexBounds.Rec.mem_cQ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:59:24.049489+00:00
-- url     : https://prove2.me/submissions/21f1bbb8-99d3-4018-afbc-26d4723da3e8

import Definitions.hex_38.hex_70.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_Assemble
import Definitions.hex_53.hex_5d.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_SplitElementExistsHolds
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
theorem solution (D : D7) (Q : HeightOneSpectrum (𝓞 D.host.E)) (x : 𝓞 D.host.E) :
    x ∈ (cQ D Q).asIdeal ↔ cO D x ∈ Q.asIdeal := by 
  exact Iff.rfl
