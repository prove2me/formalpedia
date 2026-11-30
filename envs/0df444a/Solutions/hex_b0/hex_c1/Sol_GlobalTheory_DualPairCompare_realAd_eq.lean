-- Prove2me | solution 1 for GlobalTheory.DualPairCompare.realAd_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T13:45:24.337203+00:00
-- url     : https://prove2.me/submissions/d7df3bc8-5eb8-4f96-822c-ea2a93a64761

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_ab.hex_13.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasSign
import Definitions.hex_29.hex_a1.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_WeilIdempotents
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_10.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EmbeddingXiZeroNeZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
open GlobalTheory GlobalTheory.DualPairCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.DualPairCompare
theorem _root_.solution (D : D7) (s : InfinitePlace D.host.F → ℝ) :
    GlobalTheory.IndefiniteRowSideFullHecke.HeisenbergWeilMatrices.realAd D s = pairA D.host.F
      (fun v => (InfinitePlace.Completion.isometryEquivRealOfIsReal (isReal D v)).symm (s v)) 0 := by
  unfold GlobalTheory.IndefiniteRowSideFullHecke.HeisenbergWeilMatrices.realAd
  congr 1
  refine (RingEquiv.symm_apply_eq _).2 ?_
  refine Prod.ext (funext fun v => ?_) (funext fun v => ?_)
  · exact ((InfinitePlace.Completion.isometryEquivRealOfIsReal (isReal D v)).apply_symm_apply (s v)).symm
  · exact absurd (isReal D v.1) (InfinitePlace.not_isReal_iff_isComplex.2 v.2)
end GlobalTheory.DualPairCompare
