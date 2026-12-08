-- Prove2me | solution 3 for GlobalTheory.PartsOccurProof.reduction_reading_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:48:30.020482+00:00
-- url     : https://prove2.me/submissions/2c54ca25-7d95-4685-b5a2-9322d663caac

import Mathlib
import Definitions.hex_69.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ISupIInfEigenspaceEqTop
import Definitions.hex_37.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumWIffGoodFormsOrthSum
import Definitions.hex_f8.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BadPlacesGoodCoefficients
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_b5.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSelfDualAdelicFrameLevelOne
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSelfDualCLatFrame
import Definitions.hex_55.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBilinCyclic
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_6b.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypeDatumOfNormEquation
import Definitions.hex_33.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseFrameIntegralGramMatrix
import Definitions.hex_49.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodParameterFirstSpace
import Definitions.hex_1b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryIntegralAdelicElementExistsStatement
import Definitions.hex_04.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodIdempotentCoefficientConjugate
import Definitions.hex_91.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicCharacterEqProdSuperdiagonalSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Mult Formalism.IndefR.Lev GlobalTheory.IndefiniteRowSideFullHecke
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.IndefiniteRowSideFullHecke.LevelCuspCharacters.factPrime
open GlobalTheory GlobalTheory.PartsOccurProof
variable {D : D7}
variable {Pg Pg' : Finset (Pl D.host.E)} (pl : LevelCuspCharacters.Sq D.host ≃ ↥Pg)
  (red : ∀ v : LevelCuspCharacters.Sq D.host, kP (pl v).1 ≃+* ZMod (D.host.g v.1)) (b : ↥Pg' ≃ LevelCuspCharacters.Sq D.host)
  (φ : ∀ PP : ↥Pg', ZMod (D.host.g (b PP).1) ≃+* kP PP.1) (S : Set (LevelCuspCharacters.Sq D.host))
theorem solution (x : G0 Pg D.R.r) (v : LevelCuspCharacters.Sq D.host) :
    GoodReductionModelReading.readG0 pl red rfl x v = Matrix.GeneralLinearGroup.map (red v).toRingHom (x (pl v)) := by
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
  | (try unfold GoodReductionModelReading.readG0; try unfold red; try unfold rfl; first | rfl | simp_all | ring | omega | grind | aesop)
