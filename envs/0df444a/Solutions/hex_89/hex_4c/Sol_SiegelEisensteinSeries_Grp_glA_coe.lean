-- Prove2me | solution 1 for SiegelEisensteinSeries.Grp.glA_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:16:01.09666+00:00
-- url     : https://prove2.me/submissions/ae4a06fd-1432-46a8-82ca-94268d746fb9

import Definitions.hex_53.hex_b3.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HypothesesE
import Definitions.hex_52.hex_0b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_BlockTriangularFrames_SiegelParabolicEqStabiliserCols

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open SiegelEisensteinSeries SiegelEisensteinSeries.Grp
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {Y : Spc F E n}
namespace SiegelEisensteinSeries.Grp
theorem _root_.solution (t0 : GL (Fin n) E) : ((glA (F := F) t0 : GL (Fin n) (AE F E)) : Matrix _ _ _) = incM F t0.1 := rfl
end SiegelEisensteinSeries.Grp
