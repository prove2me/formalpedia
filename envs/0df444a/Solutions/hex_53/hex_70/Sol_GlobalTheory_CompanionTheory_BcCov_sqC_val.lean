-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BcCov.sqC_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T08:38:54.746633+00:00
-- url     : https://prove2.me/submissions/98843b81-febb-4ddc-8539-0ca87dd576f7

import Mathlib
import Definitions.hex_c7.hex_0f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PeriodBaseChange_OB
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_9f.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StableCoverCechVanishingStatement
import Definitions.hex_e3.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StdSomeZero
import Definitions.hex_04.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NilpotentIdentityMorphismCompat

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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BcCov
variable {R R' : Type} [CommRing R] [CommRing R'] {C C' : Type 1} [Category.{0} C] [Category.{0} C']
  {Φ : PDF R C} {Φ' : PDF R' C'} {σ : R →+* R'}
namespace GlobalTheory.CompanionTheory.BcCov
theorem _root_.solution (f : SMor Φ Φ' σ) {a b : IdF Φ.A} {a' b' : IdF Φ'.A} (c : R') (ha : f.LeC c a a') (hb : f.LeC c b b') (T : C')
    (v : sqM a b (f.G.obj T)) : (show sqM a' b' T from (f.sqC c ha hb).τ T v).1 = f.qC c hb T v.1 := rfl
end GlobalTheory.CompanionTheory.BcCov
