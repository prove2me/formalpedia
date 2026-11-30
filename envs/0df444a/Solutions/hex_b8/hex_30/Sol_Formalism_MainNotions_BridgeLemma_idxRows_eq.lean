-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.idxRows_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:31:50.395127+00:00
-- url     : https://prove2.me/submissions/5ba9ef16-8242-4e8b-b90d-e1301d841027

import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_1c.hex_96.Def_Formalism_HermitianCurvature_StatementSz
import Definitions.hex_c7.hex_e4.Def_Formalism_HermitianCurvature_PrimeToDifferent
import Definitions.hex_b0.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SplitsCompletelyIff
import Theorems.hex_28.hex_bf.Thm_Formalism_MainNotions_BridgeLemma_rank_eq
import Theorems.hex_0a.hex_24.Thm_Formalism_MainNotions_BridgeLemma_finprod_typedPl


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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S NumberField IsDedekindDomain
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (D : D7) (h0 : SplitsE D (D.host.g 0)) (h1 : SplitsE D (D.host.g 1)) :
    LocalBesselAndTopKernel.idxRows D = Formalism.FourierDecayAlt.Sz.rowIdx D.R.k D.R.rS (D.host.g 0 : ℝ) ^ D.R.f *
      Formalism.FourierDecayAlt.Sz.rowIdx D.R.k D.R.rS (D.host.g 1 : ℝ) ^ D.R.f := by
  unfold LocalBesselAndTopKernel.idxRows
  rw [finprod_typedPl D h0 h1
    (fun q => LocalBesselAndTopKernel.cardGL q D.R.r / (q ^ LocalBesselAndTopKernel.dimNS D * q ^ (D.R.k * (D.R.k - 1) / 2)))]
  unfold Formalism.FourierDecayAlt.Sz.rowIdx Formalism.FourierDecayAlt.Sz.glCard Formalism.FourierDecayAlt.Sz.dimN LocalBesselAndTopKernel.cardGL LocalBesselAndTopKernel.dimNS
  rw [rank_eq D]
end Formalism.MainNotions.BridgeLemma
