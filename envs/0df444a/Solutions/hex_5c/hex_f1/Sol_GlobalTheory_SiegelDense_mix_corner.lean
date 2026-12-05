-- Prove2me | solution 1 for GlobalTheory.SiegelDense.mix_corner
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:28:56.353567+00:00
-- url     : https://prove2.me/submissions/81ca8fa2-2778-45b3-abcc-2254448105e3

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_e8.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicCharacterTrivialOfLocal
import Definitions.hex_95.hex_d6.Def_Development_AbelianVarietyTheory_Counterexamples_AdelicSplittingExamples_LfacDenominatorNeZero
import Definitions.hex_f7.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdempotentCutoffTendstoAdelicUnitaryStatement
import Definitions.hex_83.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelUnipotentAntidiagonalCornerStatement
import Definitions.hex_5c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalPointPolynomialIdempotentUnitValueStatement
import Definitions.hex_0c.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCornerUnitOfRightInverseStatement
import Definitions.hex_b7.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjSkewDetUnitOfAvoidanceStatement
import Definitions.hex_0b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenseInvertibleAntidiagonalCornerDoubledUnitary

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Matrix TensorProduct
open Filter Topology
open GlobalTheory GlobalTheory.SiegelDense
theorem solution {R : Type} [CommRing R] {n : ℕ} (e : R) (he : e * e = e) (A : Matrix (Fin n) (Fin n ⊕ Fin n) R)
    (B D' : Matrix (Fin n ⊕ Fin n) (Fin n) R) (G : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) (y : Matrix (Fin n) (Fin n) R)
    (hAB : A * B = (2 : R) • 1) (hAD : A * D' = 0) :
    A * (e • G + (1 - e) • 1) * B + A * (e • G + (1 - e) • 1) * D' * (e • y) =
      e • (A * G * B + A * G * D' * y) + (1 - e) • ((2 : R) • (1 : Matrix (Fin n) (Fin n) R)) := by
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hAB, hAD,
    Matrix.zero_mul, smul_zero, add_zero, smul_smul, he, smul_add]
  simp only [Matrix.mul_assoc]
  abel
