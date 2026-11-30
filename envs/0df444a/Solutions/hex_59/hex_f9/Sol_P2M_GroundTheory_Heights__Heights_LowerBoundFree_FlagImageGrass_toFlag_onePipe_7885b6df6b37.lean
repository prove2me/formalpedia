-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagImageGrass_toFlag_onePipe_7885b6df6b37
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T20:19:52.046421+00:00
-- url     : https://prove2.me/submissions/f3695426-0a58-4cf4-bf2b-49be97fde573

import Mathlib
import Definitions.hex_58.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagGrassSteps
import Definitions.hex_53.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ImageCoord
import Definitions.hex_97.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagImageGrass
import Theorems.hex_9d.hex_78.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagImageGrass_genLead_det_ne_zero_52410e766557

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
theorem _root_.solution (t : Fin (Fintype.card Ψ)) :
    (onePipe (genZ Ψ N j t)).map (toFlag Ψ N j hN) =
      (genLead Ψ N j hN ((Fintype.equivFin Ψ).symm t))⁻¹ * genTopF Ψ N j hN ((Fintype.equivFin Ψ).symm t) := by
  have hAA := nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (genLead_det_ne_zero Ψ N j hN ((Fintype.equivFin Ψ).symm t)))
  ext a b
  refine Fin.addCases (fun c => ?_) (fun c => ?_) b
  · have : ((genLead Ψ N j hN ((Fintype.equivFin Ψ).symm t))⁻¹ * genTopF Ψ N j hN ((Fintype.equivFin Ψ).symm t))
        a (Fin.castAdd (N - j) c) = ((genLead Ψ N j hN ((Fintype.equivFin Ψ).symm t))⁻¹ *
          genLead Ψ N j hN ((Fintype.equivFin Ψ).symm t)) a c := rfl
    rw [this, hAA]
    simp [onePipe, Matrix.one_apply]
  · simp [onePipe, toFlag, genZ]
end GroundTheory.Heights₂.Heights.LowerBoundFree.FlagImageGrass
