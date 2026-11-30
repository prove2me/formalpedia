-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorSmooth_aeval_eq_eval_map_07ea7c46862b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:41:36.400777+00:00
-- url     : https://prove2.me/submissions/e1e4d036-7231-4ead-ad3f-27e92d641a2b

import Mathlib
import Definitions.hex_7a.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsVertFactorSmooth
import Definitions.hex_19.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorSmooth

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open GroundTheory.Heights₂.Heights.LowerBoundFree.VertFactorSmooth
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.VertFactorSmooth
theorem _root_.solution (z : (Σ k, ι k) → ℂ) (g : MRing ι) :
    aeval z g = eval z (map (Int.castRingHom ℂ) g) := by
  rw [eval_map, aeval_def, algebraMap_int_eq]
end GroundTheory.Heights₂.Heights.LowerBoundFree.VertFactorSmooth
