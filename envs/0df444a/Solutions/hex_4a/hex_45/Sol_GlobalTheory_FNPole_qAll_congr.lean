-- Prove2me | solution 1 for GlobalTheory.FNPole.qAll_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:01:50.65664+00:00
-- url     : https://prove2.me/submissions/289910f9-118e-4e2a-a66a-95e170088da9

import Mathlib
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_72.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemRingOfInR
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_36.hex_9a.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModBasic
import Definitions.hex_63.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QAllQConjOfDvd
import Definitions.hex_b7.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QExpansionCoeffsInSubringRingClosedStatement
import Definitions.hex_cd.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularDiscriminantDivQIntegerQExpansionsStatement
import Definitions.hex_6a.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QExpansionAllCoeffsCompUpperTriangularStatement
import Definitions.hex_70.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QExpansionAllCoeffsDeltaPowAffineSubst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups ModularForm Manifold BigOperators
open GlobalTheory.QFam GlobalTheory.WpFam GlobalTheory.KZ GlobalTheory.FN
open ReciprocityTheory.ChartRestriction.L1 (DD jT IsMF)
open ModularForm (E₄ E₆)
open GlobalTheory GlobalTheory.FNPole
namespace GlobalTheory.FNPole
theorem _root_.solution {p : ℂ → Prop} {N : ℕ} {f g : ℍ → ℂ} (hf : QAll p N f) (h : ∀ τ, f τ = g τ) :
    QAll p N g := by
  have : f = g := funext h
  exact this ▸ hf
end GlobalTheory.FNPole
