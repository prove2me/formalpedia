-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.smooth_model_finite_length_link
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T00:49:00.813356+00:00
-- url     : https://prove2.me/submissions/ae7b10b0-907e-4f37-b846-20350fee0bea

import Mathlib
import Definitions.hex_7f.hex_64.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_PhiTTmul
import Definitions.hex_14.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_TwistedRepresentations_Tens
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_c1.hex_a0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_IsProperOfProj
import Definitions.hex_36.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteLengthWittCohomologyStatement
import Definitions.hex_2a.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TruncatedWittIsNoetherianStatement
import Definitions.hex_f3.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SquarePullBijectiveOfAcyclicStatement
import Definitions.hex_e9.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FilteredModuleFiniteOfGradedStatement
import Definitions.hex_ec.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WittLevelOneVanishAboveDimStatement
import Definitions.hex_cd.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WittLevelOneGradedFiniteStatement
import Definitions.hex_05.hex_95.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_SmoothModelFiniteLengthLink
import Theorems.hex_5b.hex_f7.Thm_CrystallineSemistableComparison_Pb_wittCohomology_finite_length
import Theorems.hex_0c.hex_8d.Thm_CrystallineSemistableComparison_Pb_sm_proper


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
open CategoryTheory AlgebraicGeometry GroundTheory.PAdicHodge GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
namespace CrystallineSemistableComparison.Pb
theorem _root_.solution {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} (r : Res l K) (M : Model l K)
    (hM : M.Sm) (j : ℕ) : IsFiniteLength (WittVector l r.k) ((Wc.HS l (B.schFn M.p) r.ρ j).M 1) := by
  have : IsProper M.p := sm_proper hM
  have : Smooth M.p := hM.2
  exact wittCohomology_finite_length M.p r.ρ j
end CrystallineSemistableComparison.Pb
