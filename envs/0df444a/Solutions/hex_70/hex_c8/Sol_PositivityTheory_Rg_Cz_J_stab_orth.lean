-- Prove2me | solution 1 for PositivityTheory.Rg.Cz.J.stab_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T18:04:57.850346+00:00
-- url     : https://prove2.me/submissions/4d483d97-560a-4c13-9231-7325adfe1966

import Definitions.hex_e7.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_IsStarRep
import Definitions.hex_be.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneParameterSubgroupExists
import Definitions.hex_91.hex_8b.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_MatrixConjugateSums_Summand
import Theorems.hex_69.hex_2e.Thm_PositivityTheory_Rg_Cz_J_inner_mulVec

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
variable {T}
namespace PositivityTheory.Rg.Cz.J
theorem _root_.solution (hadj : ∀ g, ∃ g', T g' = (T g)ᴴ) {S : Submodule ℂ (EuclideanSpace ℂ I)} (hS : Stab T S) :
    Stab T Sᗮ := by
  intro g v hv
  rw [Submodule.mem_orthogonal] at hv ⊢
  intro u hu
  obtain ⟨g', hg'⟩ := hadj g
  rw [inner_mulVec, ← hg']
  exact hv _ (hS g' u hu)
end PositivityTheory.Rg.Cz.J
