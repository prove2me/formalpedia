-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.InvStep.shift_cell
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:10:25.976611+00:00
-- url     : https://prove2.me/submissions/d55eadb6-491c-457b-bd23-3932e7e53a5b

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_14.hex_22.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShellMeasure
import Definitions.hex_3e.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemWeylCellUnitaryGroupLongSimpleReflectionIffStatement
import Definitions.hex_e9.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalVectorValueUnitaryRankOneGindikinKarpelStatement
import Definitions.hex_dd.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralEqRankOneFactorSL2OfGeometricOnShellsStatement
import Definitions.hex_97.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryBorelEqDiagonalMulUnipotentStatement
import Definitions.hex_c2.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChiDeltaUConjLongSimpleReflectionUnitaryStatement
import Definitions.hex_2e.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryRankOneSphericalIntegrandDiagonalTorusFacStatement
import Definitions.hex_da.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryWeylCellHaarRightTranslateInvariantStatement
import Definitions.hex_a3.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralDiagonalConjLastSimpleReflectionCellStatement
import Definitions.hex_b3.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryThreeRankOneSphericalVectorCellValueStatement
import Definitions.hex_dc.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralDepthPowerLastSimpleReflectionCellStatement
import Definitions.hex_ad.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryWeylSimpleReflectionRevCommSqEqOneStatement
import Definitions.hex_75.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwiningLastEven
import Definitions.hex_b9.hex_85.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_FIwasawa
import Definitions.hex_b7.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryInverseReduction
import Theorems.hex_87.hex_5f.Thm_GlobalTheory_CompanionTheory_InvStep_shiftEven
import Theorems.hex_fc.hex_39.Thm_GlobalTheory_CompanionTheory_InvStep_shiftOdd
import Theorems.hex_ac.hex_82.Thm_GlobalTheory_T_unitaryWeylCell_haar_rightTranslate_invariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell GlobalTheory.WeylCell.WeylUnipotentShell
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.InvStep
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] [CompleteSpace L] {ϖ : L} {σ : L →+* L} {q n : ℕ}
theorem solution (h : IsUnramInv ϖ σ q) (k : Fin (n / 2)) (hk : ¬ k.val + 1 < n / 2) (y : GU σ n)
    (hyK : y ∈ KU σ n) (hy : IsWeylRep (simpleU k) (y : GL (Fin n) L)) [MeasurableSpace (cellU y)]
    [BorelSpace (cellU y)] (μ : Measure (cellU y)) [μ.IsHaarMeasure] (hμ : μ ((KU σ n).subgroupOf (cellU y)) = 1)
    (α : Fin (n / 2) → ℂ) (ψ : GU σ n → ℂ) (hψ : ∀ b g : GU σ n, IsBorelU b → ψ (b * g) = chiDeltaU q α b * ψ g)
    (ν : GU σ n) (hν : IsUnipU ν) :
    ∫ u : cellU y, ψ (y⁻¹ * u * ν) ∂μ = ∫ u : cellU y, ψ (y⁻¹ * u) ∂μ := by
  by_cases hn : Even n
  · obtain ⟨u', hu', hsh⟩ := shiftEven L σ q n k hk hn α ψ hψ y hy ν hν
    have e : ∀ u : cellU y, ψ (y⁻¹ * u * ν) = ψ (y⁻¹ * (((⟨u', hu'⟩ : cellU y) * u : cellU y) : GU σ n)) := by
      intro u
      simpa using hsh u u.2 1
    simp_rw [e]
    exact integral_mul_left_eq_self (fun v : cellU y => ψ (y⁻¹ * (v : GU σ n))) (⟨u', hu'⟩ : cellU y)
  · obtain ⟨p, hp⟩ := shiftOdd L ϖ σ q h n k hk hn y hyK hy α ψ hψ ν hν
    have e : ∀ u : cellU y, ψ (y⁻¹ * u * ν) = ψ (y⁻¹ * ((u * p : cellU y) : GU σ n)) := by
      intro u
      simpa using hp u 1
    simp_rw [e]
    exact (GlobalTheory.T.unitaryWeylCell_haar_rightTranslate_invariant L ϖ σ q h n k hk hn y hyK hy μ hμ p).1 fun w => ψ (y⁻¹ * w)
