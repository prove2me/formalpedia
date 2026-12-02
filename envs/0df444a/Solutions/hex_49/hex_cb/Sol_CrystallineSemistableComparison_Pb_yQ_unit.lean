-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.yQ_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:06:24.434541+00:00
-- url     : https://prove2.me/submissions/c8a4c724-c5a2-443c-a614-de04c125cf55

import Mathlib
import Definitions.hex_90.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_ConeSite
import Definitions.hex_a3.hex_8e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_GeoDefs
import Definitions.hex_30.hex_f7.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_SeamDefs
import Definitions.hex_6b.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HomogeneousRatioIsUnitStatement
import Definitions.hex_cb.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HomogeneousRatioCocycleStatement
import Definitions.hex_e9.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalRestrictSectionStatement
import Definitions.hex_08.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictAppLECompatStatement
import Definitions.hex_77.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacobianSpanLeSubalgebraStatement
import Definitions.hex_61.hex_6c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_JacSpanLe
import Theorems.hex_cf.hex_2d.Thm_GlobalTheory_T_homogeneous_ratio_isUnit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris ReciprocityTheory.ChartRestriction.G.Geo.Tor
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
namespace CrystallineSemistableComparison.Pb
theorem _root_.solution : ∀ {K : Type} [Field K] {X : Scheme.{0}} {N m e : ℕ} (i : X ⟶ PSpace K N)
    (y : Fin m → MvPolynomial (Fin (N + 1)) K) (hy : ∀ k, (y k).IsHomogeneous e) (k k' : Fin m) (W : X.Opens)
    (h1 : W ≤ uy i y k) (h2 : W ≤ uy i y k'), IsUnit ((i.appLE _ W h2).hom (yQ y hy k k')) := GlobalTheory.T.homogeneous_ratio_isUnit
end CrystallineSemistableComparison.Pb
