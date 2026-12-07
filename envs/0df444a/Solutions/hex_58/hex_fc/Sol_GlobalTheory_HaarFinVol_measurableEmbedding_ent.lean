-- Prove2me | solution 1 for GlobalTheory.HaarFinVol.measurableEmbedding_ent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T21:22:42.530949+00:00
-- url     : https://prove2.me/submissions/bd6ebeff-6d6a-41e5-808e-cf6ae11c6ece

import Mathlib
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_8d.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteVolumeAdelicUnitaryQuotient
import Definitions.hex_cd.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMulRightInvariantOfFundamentalDomain
import Definitions.hex_84.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DefClassNum
import Definitions.hex_df.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingMulLeft
import Definitions.hex_5f.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MapInfiniteGLHaarMeasureMulLeft
import Definitions.hex_b9.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HaarInfiniteGLLtTopOfInfiniteGLHaarMeasureLtTop
import Theorems.hex_0b.hex_9f.Thm_GlobalTheory_HaarFinVol_isOpenEmbedding_entP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Topology
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
noncomputable section
open GlobalTheory GlobalTheory.HaarFinVol
open GlobalTheory.FlagMeas
variable (E : Type) [Field E] [NumberField E] (j : ℕ)
variable [MeasurableSpace (GL (Fin j) (Cinf E))] [BorelSpace (GL (Fin j) (Cinf E))]
namespace GlobalTheory.HaarFinVol
theorem _root_.solution : MeasurableEmbedding (ent E j) :=
  (isOpenEmbedding_entP E j).measurableEmbedding
end GlobalTheory.HaarFinVol
