-- Prove2me | solution 1 for PositivityTheory.AutomorphicGaloisHodgeTate.G8.map_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:24:21.881769+00:00
-- url     : https://prove2.me/submissions/d40c46c8-7830-4ca8-a6e9-20846ec34433

import Mathlib
import Definitions.hex_cb.hex_17.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_MemRangeOfSol

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open PositivityTheory PositivityTheory.AutomorphicGaloisHodgeTate PositivityTheory.AutomorphicGaloisHodgeTate.G8
variable {k C : Type*} [Field k] [Field C] [Algebra k C]
namespace PositivityTheory.AutomorphicGaloisHodgeTate.G8
theorem _root_.solution {m d : Type*} [Fintype m] [Fintype d] (B : Matrix m d k) (h : Function.Injective B.mulVec) :
    Function.Injective (B.map (algebraMap k C)).mulVec := by
  classical
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.toLin' B) (LinearMap.ker_eq_bot.2 h)
  have h1 : LinearMap.toMatrix' g * B = 1 := by
    rw [← LinearMap.toMatrix'_toLin' B, ← LinearMap.toMatrix'_comp, hg, LinearMap.toMatrix'_id]
  intro x y hxy
  have := congrArg (((LinearMap.toMatrix' g).map (algebraMap k C)) *ᵥ ·) hxy
  simpa only [mulVec_mulVec, ← Matrix.map_mul, h1, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec] using this
end PositivityTheory.AutomorphicGaloisHodgeTate.G8
