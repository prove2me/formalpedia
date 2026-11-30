-- Prove2me | solution 1 for GlobalTheory.MatHaarDensity.continuous_expL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:48:33.289327+00:00
-- url     : https://prove2.me/submissions/73385454-506c-48d9-b3b0-82d467516105

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_f1.hex_29.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MatGroupHaarUniqueFiniteCompactOpenPos
import Definitions.hex_b4.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDensityOriginOfAlmostHomogeneous
import Definitions.hex_b4.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqExpLocalChart
import Definitions.hex_fb.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClosedMatrixSubgroupTheoremStatement
import Definitions.hex_ef.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniqueHaarDensityAtIdentity
import Theorems.hex_c1.hex_79.Thm_GlobalTheory_MatHaarDensity_continuous_unrealify
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_0d.hex_f4.Thm_GlobalTheory_UpqExpChart_continuous_matExp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.MatHaarDensity
open GlobalTheory.ExpBallSandwich
variable {m : ℕ}
namespace GlobalTheory.MatHaarDensity
theorem _root_.solution (S : Set (Matrix (Fin m) (Fin m) ℂ)) : Continuous (expL S) :=
  GlobalTheory.UpqExpChart.continuous_matExp.comp (continuous_unrealify.comp continuous_subtype_val)
end GlobalTheory.MatHaarDensity
