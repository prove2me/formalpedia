-- Prove2me | solution 1 for PositivityTheory.Rg.Cz.J.inner_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T17:18:42.100486+00:00
-- url     : https://prove2.me/submissions/50a477f3-e6b5-4411-be11-4504469a8cf9

import Definitions.hex_e7.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_IsStarRep
import Definitions.hex_be.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneParameterSubgroupExists
import Definitions.hex_91.hex_8b.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_MatrixConjugateSums_Summand

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Cz PositivityTheory.Rg.Cz.J
variable {I G : Type} [Fintype I] [DecidableEq I] (T : G → Matrix I I ℂ)
namespace PositivityTheory.Rg.Cz.J
theorem _root_.solution (M : Matrix I I ℂ) (s x : EuclideanSpace ℂ I) :
    ⟪s, WithLp.toLp 2 (M *ᵥ x.ofLp)⟫_ℂ = ⟪WithLp.toLp 2 (Mᴴ *ᵥ s.ofLp), x⟫_ℂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct, star_mulVec,
    conjTranspose_conjTranspose, dotProduct_comm x.ofLp, ← dotProduct_mulVec, dotProduct_comm]
end PositivityTheory.Rg.Cz.J
