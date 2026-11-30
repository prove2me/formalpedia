-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagImageGrass_toOnePipe_minor_c9dbfdf65261
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T20:42:06.91695+00:00
-- url     : https://prove2.me/submissions/d2fd9dc4-c6ee-42e4-8c4a-a508a7f18d93

import Mathlib
import Definitions.hex_58.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagGrassSteps
import Definitions.hex_53.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ImageCoord
import Definitions.hex_97.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagImageGrass
import Theorems.hex_33.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagImageGrass_toOnePipe_genTop_456cdbea18d9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 Matrix
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagImageGrass
variable (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ) (hN : j + (N - j) = N)
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.FlagImageGrass
theorem _root_.solution (p : Σ _ : Fin (Fintype.card Ψ), PlIdx j (N - j)) :
    toOnePipe Ψ N j hN (colsOf (genTop Ψ N j hN ((Fintype.equivFin Ψ).symm p.1)) p.2).det =
      GroundTheory.Heights₂.Heights.grassPolyCoord (Fintype.card Ψ) j (N - j) p := by
  rw [AlgHom.map_det, AlgHom.mapMatrix_apply]
  have : (colsOf (genTop Ψ N j hN ((Fintype.equivFin Ψ).symm p.1)) p.2).map (toOnePipe Ψ N j hN) =
      colsOf ((genTop Ψ N j hN ((Fintype.equivFin Ψ).symm p.1)).map (toOnePipe Ψ N j hN)) p.2 := rfl
  rw [this, toOnePipe_genTop, Equiv.apply_symm_apply]
  rfl
end GroundTheory.Heights₂.Heights.LowerBoundFree.FlagImageGrass
