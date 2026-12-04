-- Prove2me | solution 1 for GlobalTheory.MatrixCoeffAgree.mul_exp_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:24:05.654542+00:00
-- url     : https://prove2.me/submissions/d4f0457c-2208-417e-bcdb-998f4dd575d9

import Mathlib
import Definitions.hex_59.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleCoefficientsAnalytic
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_13.hex_17.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_PolarJmConjTranspose
import Definitions.hex_fa.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmoothIntertwinerExtension

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.MatrixCoeffAgree
open scoped ContDiff
variable {n : ℕ} {ε : Fin n → Bool}
namespace GlobalTheory.MatrixCoeffAgree
theorem _root_.solution {k Y : Matrix (Fin n) (Fin n) ℂ} (hk : k ∈ Kset ε) :
    k * NormedSpace.exp Y = NormedSpace.exp ((1 : ℝ) • (k * Y * kᴴ)) * k := by
  have h1 : kᴴ * k = 1 := Matrix.mem_unitaryGroup_iff'.1 hk.1
  have hinv : k⁻¹ = kᴴ := Matrix.inv_eq_left_inv h1
  have hu : IsUnit k := IsUnit.of_mul_eq_one_right _ h1
  rw [one_smul, ← hinv, Matrix.exp_conj k Y hu, Matrix.mul_assoc _ k⁻¹ k,
    Matrix.nonsing_inv_mul k ((Matrix.isUnit_iff_isUnit_det k).1 hu), Matrix.mul_one]
end GlobalTheory.MatrixCoeffAgree
