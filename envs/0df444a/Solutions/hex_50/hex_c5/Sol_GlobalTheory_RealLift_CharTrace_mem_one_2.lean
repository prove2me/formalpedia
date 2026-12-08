-- Prove2me | solution 2 for GlobalTheory.RealLift.CharTrace.mem_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:40:46.672009+00:00
-- url     : https://prove2.me/submissions/c79463c8-4f4c-4a32-8884-1533b86838ff

import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieElementsGenerateOneParamLines
import Definitions.hex_d7.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGrpDataMapHaar
import Definitions.hex_82.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolarDecompositionIndefiniteUnitaryStatement
import Definitions.hex_b3.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndefiniteUnitaryCharacterMaximalCompactDetPowStatement
import Definitions.hex_35.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndefiniteUnitaryCharacterEqOneCayleyRotationStatement
import Definitions.hex_02.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfCayleyTwoIZpowEqOneForallStatement
import Definitions.hex_84.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanFrameCharacterFactorization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
noncomputable section
open GlobalTheory GlobalTheory.RealLift GlobalTheory.RealLift.CharTrace
open scoped Matrix
open GlobalTheory.RealLift.OneParam
variable {R S : ℕ}
theorem solution : (1 : Mat R S)ᴴ * Jm R S * 1 = Jm R S := by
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
  | (try unfold Mat; first | rfl | simp_all | ring | omega | grind | aesop)
