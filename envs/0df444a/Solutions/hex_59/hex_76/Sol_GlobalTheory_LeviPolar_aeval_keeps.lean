-- Prove2me | solution 1 for GlobalTheory.LeviPolar.aeval_keeps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:18:56.421272+00:00
-- url     : https://prove2.me/submissions/7bd7c5ca-0ad0-4b49-badd-15888ca99024

import Mathlib
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PseudoCoefficientUpqTrivial
import Definitions.hex_a2.hex_70.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacter
import Definitions.hex_59.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleCoefficientsAnalytic
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAdmOnOfFiniteDimensional
import Definitions.hex_45.hex_c2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_KoszulLowersPower
import Definitions.hex_df.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AbsDetOnStableSubspaceConjTransposeStatement
import Definitions.hex_de.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AbsDetOnStableSubspaceExpSmulStatement
import Definitions.hex_a1.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PosDefConjTransposeMulSelfEqExpPolynomialStatement
import Definitions.hex_a8.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryExistsSkewLogStatement
import Definitions.hex_86.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviModulusOneLinearReductiveExpMulExp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.LeviPolar
open Formalism.REAL Formalism.MainNotions.S GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.FlagLeviGroup
variable {n a : ℕ} {ε : Fin n → Bool}
namespace GlobalTheory.LeviPolar
theorem _root_.solution {A : Matrix (Fin n) (Fin n) ℂ} {V : Submodule ℂ (Fin n → ℂ)} (hA : ∀ y ∈ V, A *ᵥ y ∈ V)
    (p : Polynomial ℂ) : ∀ y ∈ V, Polynomial.aeval A p *ᵥ y ∈ V := by
  have e : Polynomial.aeval A p = ((Polynomial.aeval (⟨A, hA⟩ : keepAlg V) p : keepAlg V) : Matrix (Fin n) (Fin n) ℂ) :=
    Polynomial.aeval_algHom_apply (keepAlg V).val (⟨A, hA⟩ : keepAlg V) p
  rw [e]
  exact (Polynomial.aeval (⟨A, hA⟩ : keepAlg V) p).2
end GlobalTheory.LeviPolar
