-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.szf_aaP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:29:45.468729+00:00
-- url     : https://prove2.me/submissions/7fc34fd8-3dca-4c0d-a8f3-303c20736a8a

import Definitions.hex_9c.hex_11.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyExponentOfFormalDegree
import Definitions.hex_eb.hex_f6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CriticalLevelLowOfRefined
import Definitions.hex_3a.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaFactorisation
import Definitions.hex_6b.hex_41.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CmRingIdempotentUnitRatioIdentity
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_df.hex_9a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBoundOfNorms

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.FourierDecayAlt Finset
open scoped nonZeroDivisors NumberField
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (D : D7) (L : LatticeDataWithDual D) (hL : IsLatGLOB D L) (i s e : ℕ) (he : e + 2 * i + s = 2 * D.R.rS + 3) :
    L.aaP i s = ddE D ^ (-((e : ℕ) : ℤ)) * (FractionalIdeal.spanSingleton (𝓞 D.host.E)⁰ (gE D))⁻¹ := by
  rw [(hL i s).2.1]
  congr 2
  omega
end Formalism.MainNotions.BridgeLemma
