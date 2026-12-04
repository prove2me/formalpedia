-- Prove2me | solution 1 for GlobalTheory.LeviPolar.tsum_mem_keepAlg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:32:54.809101+00:00
-- url     : https://prove2.me/submissions/928126ee-93d7-4631-9b39-a23e159c80ca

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
import Theorems.hex_1c.hex_cf.Thm_GlobalTheory_LeviPolar_isClosed_keepAlg
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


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
theorem _root_.solution {V : Submodule ℂ (Fin n → ℂ)} (f : ℕ → Matrix (Fin n) (Fin n) ℂ)
    (hf : ∀ k, f k ∈ keepAlg V) : ∑' k, f k ∈ keepAlg V := by
  by_cases hs : Summable f
  · exact (isClosed_keepAlg V).mem_of_tendsto hs.hasSum
      (Filter.Eventually.of_forall fun s => Subalgebra.sum_mem _ fun k _ => hf k)
  · rw [tsum_eq_zero_of_not_summable hs]; exact Subalgebra.zero_mem _
end GlobalTheory.LeviPolar
