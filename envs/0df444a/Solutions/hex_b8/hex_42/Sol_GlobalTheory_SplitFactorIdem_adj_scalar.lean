-- Prove2me | solution 1 for GlobalTheory.SplitFactorIdem.adj_scalar
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T23:14:37.706935+00:00
-- url     : https://prove2.me/submissions/7ba9dbd2-5a49-4c1b-b291-3fc1296aeb4a

import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_b6.hex_0a.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ParabolicLeviDecomposition
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_17.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EllipticTraceFromModelStatement
import Definitions.hex_02.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsotropicIdempotentOfSplitFactor
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.TruncKer GlobalTheory.IndefiniteRowSideFullHecke.NonFieldTypeVanishingAlt GlobalTheory.Chamber GlobalTheory.Cusp
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SplitFactorIdem
open GlobalTheory.IndefiniteRowSideFullHecke.CentralizerTensorForms
variable {F E : Type} [Field F] [Field E] [Algebra F E] {n : ℕ}
theorem solution (σ : E →+* E) (J : Matrix (Fin n) (Fin n) E) (a : E) :
    Formalism.UG.cT σ (algebraMap E (Matrix (Fin n) (Fin n) E) a) * J =
      J * algebraMap E (Matrix (Fin n) (Fin n) E) (σ a) := by
  ext i j
  simp [Formalism.UG.cT, Matrix.algebraMap_eq_diagonal, Matrix.mul_apply, Matrix.diagonal_apply,
    Pi.algebraMap_apply, Matrix.map_apply, Matrix.transpose_apply, mul_comm]
