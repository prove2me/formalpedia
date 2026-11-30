-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagImageGrass_mConeMap_apply_499d55f12483
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T18:27:59.204588+00:00
-- url     : https://prove2.me/submissions/4d307f7f-cb78-4804-9598-4759a58e6d12

import Mathlib
import Definitions.hex_58.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagGrassSteps
import Definitions.hex_53.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ImageCoord
import Definitions.hex_97.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagImageGrass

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
variable {K : Type} {ι : K → Type}
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.FlagImageGrass
theorem _root_.solution [Fintype K] [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] (y : (Σ k, ι k) → Ω)
    (F : MRing ι) :
    mConeMap y F = eval₂ (Int.castRingHom _) (fun p => C (y p) * X p.1 : (Σ k, ι k) → MvPolynomial K Ω) F := by
  rw [mConeMap, aeval_def, RingHom.ext_int (algebraMap ℤ (MvPolynomial K Ω)) (Int.castRingHom _)]
end GroundTheory.Heights₂.Heights.LowerBoundFree.FlagImageGrass
