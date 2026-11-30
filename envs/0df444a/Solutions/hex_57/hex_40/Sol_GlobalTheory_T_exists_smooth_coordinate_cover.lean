-- Prove2me | solution 1 for GlobalTheory.T.exists_smooth_coordinate_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:56:03.988985+00:00
-- url     : https://prove2.me/submissions/d8b86d7f-6c03-4f60-b2f9-ef35125e6915

import Mathlib
import Definitions.hex_03.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSmoothCoordinateCover
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_67.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSmoothCoordinateCoverStatement
import Theorems.hex_97.hex_1a.Thm_GlobalTheory_CompanionTheory_CovEx_exists_cov


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {O : Type} [CommRing O] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of O)) [IsSeparated q] [QuasiCompact q],
    (Smooth q → Nonempty (Cov q)) ∧ ∀ d, SmoothOfRelativeDimension d q → ∃ U : Cov q, ∀ α, U.d α = d := by
  first | exact @GlobalTheory.CompanionTheory.CovEx.exists_cov | exact GlobalTheory.CompanionTheory.CovEx.exists_cov | (intros; apply GlobalTheory.CompanionTheory.CovEx.exists_cov <;> assumption)
end _root_.GlobalTheory.T
