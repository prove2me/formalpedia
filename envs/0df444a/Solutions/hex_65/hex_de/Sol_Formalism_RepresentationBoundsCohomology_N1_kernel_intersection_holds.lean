-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.N1.kernel_intersection_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T19:07:13.011049+00:00
-- url     : https://prove2.me/submissions/2171ebba-297e-4e4d-b170-231e32b0fb75

import Definitions.hex_21.hex_5a.Def_Formalism_WachLatticeTwists_WachProductBases_Statement
import Definitions.hex_86.hex_5f.Def_Formalism_CoboundaryTransfers_GammaStableTransfers_MemCoboundariesOfIsOneCoboundary
import Definitions.hex_c1.hex_e2.Def_Formalism_CoboundaryTransfers_GammaStableTransfers_GammaStableOfGammaQUnitHolds
import Definitions.hex_c5.hex_1f.Def_Formalism_CoboundaryTransfers_GammaStableTransfers_DiffOneSmulOfTower
import Definitions.hex_9a.hex_89.Def_Formalism_WachLatticeTwists_WachProductBases_WachProductProofs_AffineLineLocalAcyclicityOfStrictHenselianPoints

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
theorem _root_.solution : ComapLeOfSaturated := by
  intro A _ D₀ D₁ _ _ _ _ f N₀ N₁ l hrat hsat x hx
  obtain ⟨k, hk⟩ := hrat x hx
  induction k with
  | zero => simpa using hk
  | succ k ih =>
    apply ih
    apply hsat
    rwa [smul_smul, ← pow_succ']
end Formalism.RepresentationBoundsCohomology.N1
