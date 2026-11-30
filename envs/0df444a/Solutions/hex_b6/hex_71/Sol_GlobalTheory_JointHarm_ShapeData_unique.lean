-- Prove2me | solution 1 for GlobalTheory.JointHarm.ShapeData.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:05:34.842274+00:00
-- url     : https://prove2.me/submissions/06520bd8-a5c7-4b3b-9115-9f8c8775026d

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_bb.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PderivEqZeroOfColOp
import Definitions.hex_87.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ColumnDegrees
import Definitions.hex_72.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerivationProdPow
import Definitions.hex_fd.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEqMulMinorPoly
import Definitions.hex_e5.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowColWeightsAgree
import Definitions.hex_20.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FnShapeOfJointShape
import Definitions.hex_13.hex_25.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LengthAddLeOfDisjoint
import Definitions.hex_08.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AbsSubOfDisjoint
import Theorems.hex_58.hex_14.Thm_GlobalTheory_JointHarm_pair_unique

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.FockAlg
open GlobalTheory GlobalTheory.JointHarm
variable {p q r s : ℕ}
namespace GlobalTheory.JointHarm
namespace ShapeData
theorem _root_.solution {μ : Ix p q → ℚ} {μ' : Ix r s → ℚ} {α β γ δ α' β' γ' δ' : ℕ → ℕ}
    (h : ShapeData μ μ' α β γ δ) (h' : ShapeData μ μ' α' β' γ' δ') :
    α = α' ∧ β = β' ∧ γ = γ' ∧ δ = δ' := by
  obtain ⟨-, -, -, -, a1, a2, a3, a4, a5, a6, -, -, a7, a8, -, -⟩ := h
  obtain ⟨-, -, -, -, b1, b2, b3, b4, b5, b6, -, -, b7, b8, -, -⟩ := h'
  have m : ∀ {a b : ℕ} {f : ℕ → ℕ}, (∀ i, min a b ≤ i → f i = 0) → ∀ i, a ≤ i → f i = 0 :=
    fun h i hi => h i ((min_le_left _ _).trans hi)
  obtain ⟨e1, e2⟩ := pair_unique (m a1) (m a2) (m b1) (m b2) a5 b5 fun i => (a7 i).symm.trans (b7 i)
  obtain ⟨e3, e4⟩ := pair_unique (m a3) (m a4) (m b3) (m b4) a6 b6 fun i => (a8 i).symm.trans (b8 i)
  exact ⟨e1, e2, e3, e4⟩
end ShapeData
end GlobalTheory.JointHarm
