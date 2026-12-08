-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.ConeHaar.emb_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:37:33.034819+00:00
-- url     : https://prove2.me/submissions/600b2f7c-1af2-4caf-803e-4c7fcb7ec4fe

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_52.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeMeas
import Definitions.hex_b6.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceSingleMulSingle
import Definitions.hex_9d.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasDerivAtTwistHomotopyKernel
import Definitions.hex_78.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFunctionFactsHold
import Definitions.hex_45.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegralConjInnerMulInnerOfIsEmptyEquiv
import Definitions.hex_31.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PositiveConeIsOpenStatement
import Definitions.hex_87.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothCholeskyFactorStatement
import Definitions.hex_64.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CongruenceActionDeterminantStatement
import Definitions.hex_8a.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeMeasureCongruenceInvariantStatement
import Definitions.hex_c7.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeMeasureLocallyFiniteStatement
import Definitions.hex_25.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeMeasureDensityFormulaStatement
import Definitions.hex_c3.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactGroupDisintegrationStatement
import Definitions.hex_27.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PositiveConeStructure
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology Filter
open scoped ContDiff ENNReal ComplexOrder Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeHaar
open PositivityTheory.RgTw (Mat G hb)
open PositivityTheory.RgBcC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
attribute [local instance] msK
attribute [local instance] GlobalTheory.CompanionTheory.ConeHaar._p2m_local_instance_457e2674b7_134
attribute [local instance] GlobalTheory.CompanionTheory.ConeHaar._p2m_local_instance_457e2674b7_135
attribute [local instance] GlobalTheory.CompanionTheory.ConeHaar._p2m_local_instance_457e2674b7_136
attribute [local instance] GlobalTheory.CompanionTheory.ConeHaar._p2m_local_instance_457e2674b7_138
attribute [local instance] GlobalTheory.CompanionTheory.ConeHaar._p2m_local_instance_457e2674b7_140
attribute [local instance] GlobalTheory.CompanionTheory.ConeHaar._p2m_local_instance_457e2674b7_143
attribute [local instance] GlobalTheory.CompanionTheory.ConeHaar._p2m_local_instance_457e2674b7_144
attribute [local instance] GlobalTheory.CompanionTheory.ConeHaar._p2m_local_instance_457e2674b7_146
theorem solution (κ : UK n) : (emb κ).val = κ.1 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold emb; try unfold val; first | rfl | simp_all | ring | omega | grind | aesop)
