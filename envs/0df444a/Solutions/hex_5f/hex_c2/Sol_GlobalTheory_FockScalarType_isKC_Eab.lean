-- Prove2me | solution 1 for GlobalTheory.FockScalarType.isKC_Eab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:47:58.042919+00:00
-- url     : https://prove2.me/submissions/5b2e3a7c-e93b-4609-b5bf-be4af84b9efe

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_08.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AbsSubOfDisjoint
import Definitions.hex_3f.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LineMatrixKroneckerLeftFactorEqZeroOfIsPC
import Definitions.hex_be.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActDualPairCommutingLieActions
import Definitions.hex_b5.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HarmonicAllOfCompact
import Definitions.hex_73.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionHomogeneousEigenvector

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.JointHarm
open GlobalTheory GlobalTheory.FockScalarType
variable {p q r s : ℕ}
namespace GlobalTheory.FockScalarType
theorem _root_.solution {a b : Ix p q} (hab : sameBlock a b) : IsKC (Eab a b) := by
  intro c d hcd
  rw [Eab, Matrix.single_apply, if_neg]
  rintro ⟨rfl, rfl⟩
  exact hcd hab
end GlobalTheory.FockScalarType
