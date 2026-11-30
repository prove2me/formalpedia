-- Prove2me | solution 1 for GlobalTheory.T.affine_open_finiteType
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:57:27.338836+00:00
-- url     : https://prove2.me/submissions/369c5a9d-0527-436a-8fd2-9d4fe0873cc1

import Mathlib
import Definitions.hex_4a.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AffineOpenFiniteType
import Definitions.hex_a3.hex_8e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_GeoDefs
import Definitions.hex_c9.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AffineOpenFiniteTypeStatement
import Theorems.hex_b9.hex_1e.Thm_GlobalTheory_CompanionTheory_GeoFT_finiteType_affine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor CrystallineSemistableComparison.Pb
attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {K : Type} [Field K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType q] {W : X.Opens}, IsAffineOpen W → letI := (strV q W).toAlgebra; Algebra.FiniteType K Γ(X, W) := by
  first | exact @GlobalTheory.CompanionTheory.GeoFT.finiteType_affine | exact GlobalTheory.CompanionTheory.GeoFT.finiteType_affine | (intros; apply GlobalTheory.CompanionTheory.GeoFT.finiteType_affine <;> assumption)
end _root_.GlobalTheory.T
