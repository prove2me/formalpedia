-- Prove2me | solution 1 for GlobalTheory.ConjExtend.exists_extension_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T22:27:46.299491+00:00
-- url     : https://prove2.me/submissions/8c1d2d32-3ce9-4770-90f6-a292145f1a5d

import Mathlib
import Definitions.hex_94.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbLLMem
import Definitions.hex_8d.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairIntAt
import Definitions.hex_1c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightBelow
import Definitions.hex_fd.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TaylorCoeffConjugateSeriesStatement
import Definitions.hex_f4.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaNormBoundHypothesesSatisfiedStatement
import Definitions.hex_b2.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeUnitNormSqNonneg
import Definitions.hex_ac.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralJAndAlgebraicData
import Definitions.hex_1a.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjTorsionTranslateCombinationEntireGaussianGro
import Definitions.hex_d4.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaVacuaConjugatesCmPoints
import Definitions.hex_59.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockVacEqJets
import Definitions.hex_a7.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTwoTorsionCMPointAllConjugates
import Definitions.hex_27.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgebraicNumbersExtensionCurveFieldConjLat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim GlobalTheory.TestLat
open Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.SumSize GlobalTheory.KerConjMean
open GlobalTheory GlobalTheory.ConjExtend
namespace GlobalTheory.ConjExtend
theorem _root_.solution (M : IntermediateField ℚ ℂ) (hle : M ≤ Qbar) (ρ : M →ₐ[ℚ] ℂ) :
    ∃ ρ' : Qbar →ₐ[ℚ] ℂ, ∀ x ∈ M, ρ' (TaylorLogMetric.liftM Qbar x) = ρ (TaylorLogMetric.liftM M x) := by
  let _ : Algebra M Qbar := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower ℚ M Qbar := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have : Algebra.IsAlgebraic ℚ Qbar := algebraicClosure.isAlgebraic ℚ ℂ
  have : Algebra.IsAlgebraic M Qbar := Algebra.IsAlgebraic.tower_top (K := ℚ) M
  obtain ⟨φ, hφ⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (K := ℚ) (L := M) (M := ℂ)
    (E := Qbar) ρ
  refine ⟨φ, fun x hx => ?_⟩
  rw [← hφ]
  unfold TaylorLogMetric.liftM
  rw [dif_pos hx, dif_pos (hle hx)]
  rfl
end GlobalTheory.ConjExtend
