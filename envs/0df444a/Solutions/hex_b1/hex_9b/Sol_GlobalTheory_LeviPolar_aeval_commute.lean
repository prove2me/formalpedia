-- Prove2me | solution 1 for GlobalTheory.LeviPolar.aeval_commute
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:22:47.300755+00:00
-- url     : https://prove2.me/submissions/a562f04b-176c-44b8-871a-8a014076d34b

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
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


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
theorem _root_.solution {A B : Matrix (Fin n) (Fin n) ℂ} (h : Commute A B) (p : Polynomial ℂ) :
    Commute (Polynomial.aeval A p) B := by
  have hA : A ∈ Subalgebra.centralizer ℂ {B} := by
    rw [Subalgebra.mem_centralizer_iff]; intro x hx; rw [Set.mem_singleton_iff.1 hx]; exact h.eq.symm
  have e : Polynomial.aeval A p = ((Polynomial.aeval (⟨A, hA⟩ : Subalgebra.centralizer ℂ {B}) p :
      Subalgebra.centralizer ℂ {B}) : Matrix (Fin n) (Fin n) ℂ) :=
    Polynomial.aeval_algHom_apply (Subalgebra.centralizer ℂ {B}).val (⟨A, hA⟩ : Subalgebra.centralizer ℂ {B}) p
  have hm := (Polynomial.aeval (⟨A, hA⟩ : Subalgebra.centralizer ℂ {B}) p).2
  rw [Subalgebra.mem_centralizer_iff] at hm
  rw [Commute, SemiconjBy, e]
  exact (hm B rfl).symm
end GlobalTheory.LeviPolar
