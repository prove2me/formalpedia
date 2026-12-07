-- Prove2me | solution 1 for GlobalTheory.KFourier.rder_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:09:48.47574+00:00
-- url     : https://prove2.me/submissions/d15bccd6-f9df-4bae-9512-2ed719146eaa

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_1e.hex_b7.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_FinitePartTypes
import Definitions.hex_9d.hex_eb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqExistsIffDsExists_9f0bd1a8d54ec461
import Definitions.hex_40.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqUniqueOfClassification_2cc76c1c64bb9e36
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_8d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasTypeAllAddOfEquiv
import Definitions.hex_c0.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneAddHsConjLe
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_6f.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoefBoundOfCasselmanWallach
import Definitions.hex_7a.hex_31.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FiniteDimensionalPolyV
import Definitions.hex_15.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CompactUnitaryIntegralConjInvariantStatement
import Definitions.hex_d5.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CompactUnitaryCoordFunMulEqSumStatement
import Definitions.hex_37.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HasDerivAtMatrixExpEntryRealStatement
import Definitions.hex_b0.hex_23.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ContDiffMatrixRightInvariantDerivativeStatement
import Definitions.hex_72.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ToMKExpKEqMatrixExpRealStatement
import Definitions.hex_b5.hex_03.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CompactUnitaryRightDerivConjInvariantAverageEqStatement
import Definitions.hex_3a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_KFourierCoefficientRapidDecayStatement
import Definitions.hex_d8.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HasSumCompactUnitaryFourierValueOneStatement
import Definitions.hex_5d.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsRightKFourierSeriesUnitaryModerateGrowth
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_T_contDiff_matrixRightInvariantDerivative


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Matrix
open Formalism.REAL GlobalTheory.SmoothGlob GlobalTheory.TypeSum
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.KFourier
open MeasureTheory Matrix Formalism.REAL GlobalTheory.TypeSum
variable {n : ℕ}
namespace GlobalTheory.KFourier
theorem _root_.solution (ε : Fin n → Bool) (d : ℕ) (φ : KG ε → ℂ) (hφ : φ ∈ polyV ε d) (l : List (Mx n))
    (hl : ∀ X ∈ l, inK ε X) : rder ε l φ ∈ polyV ε d := by
  induction l with
  | nil => exact hφ
  | cons X l ih =>
    have h := (GlobalTheory.T.contDiff_matrixRightInvariantDerivative ε d _ (ih fun Y hY => hl Y (List.mem_cons_of_mem _ hY)) X (hl X List.mem_cons_self)).1
    exact h
end GlobalTheory.KFourier
