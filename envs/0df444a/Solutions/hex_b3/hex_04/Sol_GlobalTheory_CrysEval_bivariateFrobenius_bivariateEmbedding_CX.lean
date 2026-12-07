-- Prove2me | solution 1 for GlobalTheory.CrysEval.bivariateFrobenius_bivariateEmbedding_CX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:10:54.715967+00:00
-- url     : https://prove2.me/submissions/07139443-75ad-4fbc-a53a-cbe6b841f0f1

import Mathlib
import Definitions.hex_b4.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RingHomExtDense
import Definitions.hex_36.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DividedTwoVariableSubringSubsetGeneratorSetStatement
import Definitions.hex_1d.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobMemPPSetCongrStatement
import Definitions.hex_04.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedWittPowerSeriesMemDividedPowerSeriesGeStatement
import Definitions.hex_a9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TaylorShiftFrobeniusMemDividedTwoVariableGeneratStatement
import Definitions.hex_d7.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FactorialMulCoeffMemDividedPowerSeriesSubringStatement
import Definitions.hex_0a.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvdPolyEvaluationOfMemDividedTwoVariableSetStatement
import Definitions.hex_05.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPolynomialApproxDividedTwoVariableSetStatement
import Definitions.hex_ca.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineEvalRingHomFrobeniusTaylor
import Theorems.hex_c1.hex_8e.Thm_GlobalTheory_CrysEval_iotaP_C
import Theorems.hex_a1.hex_20.Thm_GlobalTheory_CrysEval_rhoK_X
import Theorems.hex_b9.hex_eb.Thm_GlobalTheory_ExpImage_Lifts_frob


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Filter GlobalTheory.CrysPrism
open scoped Formalism.Per
open GlobalTheory GlobalTheory.CrysEval
variable {l : ℕ} [hl : Fact l.Prime] {a e : ℕ} [NeZero a] [NeZero e] {O K : Type} [CommRing O] [Algebra ℤ_[l] O]
  [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] [NormedAlgebra ℚ_[l] K] (t : Wq l a →ₐ[ℤ_[l]] O)
variable (ϖ : PiSys l e) (g : ↥(GK (ϖ.field a)))
variable (sh : K⟦X⟧ →+* K⟦X⟧⟦X⟧)
  (hsh : ∀ (f : K⟦X⟧) (i : ℕ), (i.factorial : K⟦X⟧) * coeff i (sh f) = (PowerSeries.derivative K)^[i] f)
  (φ₂ : K⟦X⟧⟦X⟧ →+* K⟦X⟧⟦X⟧) (hφC : ∀ f : K⟦X⟧, φ₂ (PowerSeries.C f) = PowerSeries.C (frob K l f))
  (hφsh : ∀ f : K⟦X⟧, φ₂ (sh f) = sh (frob K l f))
include hsh hφC hφsh
omit [NeZero e]
namespace GlobalTheory.CrysEval
theorem _root_.solution :
    frob2 φ₂ (iotaP K t (Polynomial.C Polynomial.X)) = iotaP K t (Polynomial.C (Polynomial.X ^ l)) := by
  funext τ
  change φ₂ (iotaP K t (Polynomial.C Polynomial.X) (τ - 1)) = _
  rw [iotaP_C, iotaP_C, rhoK_X, map_pow, rhoK_X, hφC, frob_X]
end GlobalTheory.CrysEval
