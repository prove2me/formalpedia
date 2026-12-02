-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.lift_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T12:49:55.845906+00:00
-- url     : https://prove2.me/submissions/b7d0d442-7334-4d73-b6b0-99899a87424b

import Mathlib
import Definitions.hex_34.hex_12.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_Precomp
import Definitions.hex_cf.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TruncatedLogMultiplicativeStatement
import Definitions.hex_4b.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeLiftRatioMemIdealStatement
import Definitions.hex_8a.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeCocycleClosedStatement
import Definitions.hex_ea.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeCocycleClassIndependentStatement
import Definitions.hex_4f.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsConeLiftStatement
import Definitions.hex_d3.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SupremumTwistingOpensEqTopStatement
import Definitions.hex_89.hex_94.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_RSubOneMem
import Theorems.hex_1d.hex_e0.Thm_GlobalTheory_T_exists_cone_lift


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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
namespace CrystallineSemistableComparison.Pb
theorem _root_.solution {K : Type} [CommRing K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)) (D : E.LineData X)
    (s : ℕ) : Nonempty (CLiftK (KS q s (𝒱D D)).ι D) := GlobalTheory.T.exists_cone_lift q D s
end CrystallineSemistableComparison.Pb
