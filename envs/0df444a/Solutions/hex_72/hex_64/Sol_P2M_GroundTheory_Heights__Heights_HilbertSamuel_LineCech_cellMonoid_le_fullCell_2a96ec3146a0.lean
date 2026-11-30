-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_cellMonoid_le_fullCell_2a96ec3146a0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:10:41.154053+00:00
-- url     : https://prove2.me/submissions/7b29e261-afc8-443e-9d4b-5eb72a664b97

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_ed.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftModel
import Definitions.hex_3a.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_LiftModelLineInhabitant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.HilbertSamuel.LineCech
noncomputable section
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.LineCech
theorem _root_.solution (S : Type) [CommRing S] (i : Fin 2) :
    KH.cellMon S (face i).1 ≤ KH.cellMon S c01.1 := by
  refine Submonoid.closure_mono ?_
  rintro f ⟨k, j, -, rfl⟩
  exact ⟨k, j, Finset.mem_univ _, rfl⟩
end GroundTheory.Heights₂.Heights.HilbertSamuel.LineCech
