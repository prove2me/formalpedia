-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.N1.affineLine_localAcyclicity_of_strictHenselian_points
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T19:02:20.984504+00:00
-- url     : https://prove2.me/submissions/9bb71361-4765-490b-8996-dce615fc9731

import Definitions.hex_21.hex_5a.Def_Formalism_WachLatticeTwists_WachProductBases_Statement
import Definitions.hex_86.hex_5f.Def_Formalism_CoboundaryTransfers_GammaStableTransfers_MemCoboundariesOfIsOneCoboundary
import Definitions.hex_c1.hex_e2.Def_Formalism_CoboundaryTransfers_GammaStableTransfers_GammaStableOfGammaQUnitHolds
import Definitions.hex_c5.hex_1f.Def_Formalism_CoboundaryTransfers_GammaStableTransfers_DiffOneSmulOfTower
import Definitions.hex_9a.hex_89.Def_Formalism_WachLatticeTwists_WachProductBases_WachProductProofs_AffineLineLocalAcyclicityOfStrictHenselianPoints
import Theorems.hex_39.hex_df.Thm_Formalism_CoboundaryTransfers_gammaStableOfGammaQUnit_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N1
open Formalism.CoboundaryTransfers Finset
namespace Formalism.RepresentationBoundsCohomology.N1
theorem _root_.solution : C3 := by
  intro O A _ _ _ B M D _ _ _ _ W y hQ x hx
  exact gammaStableOfGammaQUnit_holds O A B y D W.N W.γ hQ W.Q_bij W.γ_smul W.γ_N x hx
end Formalism.RepresentationBoundsCohomology.N1
